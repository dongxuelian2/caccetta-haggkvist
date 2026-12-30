module

public import CH.Products
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
A matrix with full-rank row restrictions and its local left inverses.
-/
@[expose] public section

namespace CH.Trace
open Matrix Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {D : V → V → Prop}
  {g r : ℕ}

variable {U : Type}

def points (r : ℕ) (V : Type) [Fintype V] : Matrix V (Fin r) ℝ :=
  Matrix.of fun i a => (((Fintype.equivFin V) i).val : ℝ)^a.val

def pick (p : U → V) : Matrix U V ℝ :=
  Matrix.of fun i j => if p i = j then 1 else 0

theorem pick_apply (p : U → V) {Z : Type} (M : Matrix V Z ℝ) (i : U) (j : Z) :
    (pick p * M) i j = M (p i) j := by
  simp [Matrix.mul_apply, pick, ite_mul]

theorem select_invertible (p : Fin r ↪ V) :
    IsUnit (pick p * points r V).det := by
  let t : Fin r → ℝ := fun a => ((Fintype.equivFin V) (p a)).val
  have ht : Function.Injective t := by
    intro a b h
    apply p.injective
    apply (Fintype.equivFin V).injective
    apply Fin.ext
    dsimp only [t] at h
    exact_mod_cast h
  have hp : pick p * points r V = vandermonde t := by
    ext a b
    rw [pick_apply]
    rfl
  rw [hp, isUnit_iff_ne_zero, det_vandermonde_ne_zero_iff]
  exact ht

def localInv (p : Fin r ↪ V) : Matrix (Fin r) V ℝ :=
  (pick p * points r V)⁻¹ * pick p

theorem local_left (p : Fin r ↪ V) : localInv p * points r V = 1 := by
  rw [localInv, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (select_invertible p)]

theorem local_right (p : Fin r ↪ V) :
    pick p * (points r V * localInv p) = pick p := by
  rw [localInv, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (select_invertible p), Matrix.one_mul]

theorem local_support (p : Fin r ↪ V) (x : V) (hx : x ∉ Set.range p) (i : Fin r) :
    localInv p i x = 0 := by
  rw [localInv, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro j _
  simp [pick, show p j ≠ x from fun he => hx ⟨j,he⟩]

/-- The complement has N - r coordinates, so the result has no
    extra dimension from the auxiliary choice of basis. -/
theorem split_exists (p : Fin r ↪ V) :
    Nonempty (Split (points r V) (Fin (Fintype.card V-r))) := by
  let S := {v : V // v ∉ Set.range p}
  have hS : Fintype.card S = Fintype.card V-r := by
    dsimp [S]
    rw [Fintype.card_subtype_compl, Fintype.card_range, Fintype.card_fin]
  let e : Fin (Fintype.card V-r) ≃ S :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hS])
  let t : Fin (Fintype.card V-r) → V := fun i => (e i).val
  let W := points r V
  let A := 1 - W * localInv p
  let Q := pick t * A
  refine ⟨⟨localInv p, (pick t)ᵀ, Q, local_left p, ?_, ?_⟩⟩
  · dsimp only [Q, A, W]
    rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
      local_left, Matrix.mul_one, sub_self, Matrix.mul_zero]
  change (pick t)ᵀ * (pick t * A) = A
  ext i j
  rw [Matrix.mul_apply]
  by_cases h : i ∈ Set.range p
  · obtain ⟨a,rfl⟩ := h
    have hz : pick p * A = 0 := by
      dsimp only [A, W]
      rw [Matrix.mul_sub, Matrix.mul_one, local_right, sub_self]
    have hh := congrArg (fun M => M a j) hz
    rw [pick_apply] at hh
    rw [show A (p a) j = 0 from hh]
    apply Finset.sum_eq_zero
    intro l _
    have hn : t l ≠ p a := fun he => (e l).property ⟨a,he.symm⟩
    simp [pick, hn]
  let u := e.symm ⟨i,h⟩
  have hu : t u = i := by simp [t,u]
  rw [Finset.sum_eq_single u]
  · rw [pick_apply, hu, transpose_apply]
    simp [pick, hu]
  · intro b _ hb
    have hn : t b ≠ i := by
      intro hc
      apply hb
      apply e.injective
      exact Subtype.ext (hc.trans hu.symm)
    simp [pick, hn]
  · simp

variable {V : Type} [Fintype V] {D : V → V → Prop}
  {g r : ℕ}

/-- Choose r distinct target rows per vertex. -/
theorem choose_targets (hd : ∀ i, r ≤ (univ.filter (D i)).card) :
    ∃ p : V → (Fin r ↪ V), ∀ i a, D i (p i a) := by
  have h (i : V) : ∃ f : Fin r ↪ V, ∀ a, D i (f a) := by
    obtain ⟨p,hp⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin r)
      (s := univ.filter (D i)) (by simpa using hd i)
    exact ⟨p, fun a => (Finset.mem_filter.mp (hp ⟨a,rfl⟩)).2⟩
  exact Classical.axiomOfChoice h

def extendRows (p : V → (Fin r ↪ V)) : Mat r →ₗ[ℝ] Matrix V V ℝ where
  toFun X := Matrix.of fun i j => (points r V * X * localInv (p i)) i j
  map_add' X Y := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
  map_smul' t X := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply]
    rfl

theorem extend_on_points (p : V → (Fin r ↪ V)) (X : Mat r) :
    extendRows p X * points r V = points r V * X := by
  ext i a
  change (points r V * X * localInv (p i) * points r V) i a = _
  rw [Matrix.mul_assoc, local_left, Matrix.mul_one]

theorem extend_support (p : V → (Fin r ↪ V)) (he : ∀ i a, D i (p i a)) (X : Mat r)
    (i j : V) (h : extendRows p X i j ≠ 0) : D i j := by
  by_contra hn
  have hj : j ∉ Set.range (p i) := by
    rintro ⟨a,rfl⟩
    exact hn (he i a)
  apply h
  change (points r V * X * localInv (p i)) i j = 0
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro a _
  rw [local_support _ _ hj, mul_zero]

theorem trace_map [Nonempty V] (hg : GirthAtLeast D g)
    (hd : ∀ i, r ≤ (univ.filter (D i)).card) :
    ∃ F : Mat r →ₗ[ℝ] Mat (Fintype.card V-r), Reverses g F := by
  obtain ⟨p,he⟩ := choose_targets hd
  obtain ⟨s⟩ := split_exists (p (Classical.arbitrary V))
  exact ⟨_,s.reverses (extendRows p) (extend_on_points p) (extend_support p he) hg⟩

end
end CH.Trace
