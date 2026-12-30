module

public import CH.Balls
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
Traces of ordered products supported on the arcs of a digraph.
Here traces of all positive short products vanish.
-/
@[expose] public section

namespace CH.Trace
open Matrix Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {D : V → V → Prop}
  {g r : ℕ}

abbrev Mat (r : ℕ) := Matrix (Fin r) (Fin r) ℝ

/-- A linear map reversing traces for every word of positive length below g. -/
def Reverses (g : ℕ) {U : Type} [Fintype U] [DecidableEq U]
    (F : Mat r →ₗ[ℝ] Matrix U U ℝ) : Prop :=
  ∀ xs : List (Mat r), 0 < xs.length → xs.length < g →
    trace (xs.map F).prod = -trace xs.prod

theorem product_walk (xs : List (Matrix V V ℝ))
    (h : ∀ A ∈ xs, ∀ i j, A i j ≠ 0 → D i j) {i j : V}
    (hn : xs.prod i j ≠ 0) : Walk D xs.length i j := by
  induction xs generalizing i with
  | nil =>
    have : i = j := by
      by_contra h
      simp [h] at hn
    subst j
    exact .nil i
  | cons A xs ih =>
    rw [List.prod_cons, Matrix.mul_apply] at hn
    obtain ⟨v,_,hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp hv
    exact .step (h A (by simp) i v hl) (ih (fun B hB => h B (by simp [hB])) hr)

theorem trace_zero_of_girth (hg : GirthAtLeast D g) (xs : List (Matrix V V ℝ))
    (h : ∀ A ∈ xs, ∀ i j, A i j ≠ 0 → D i j)
    (hpos : 0 < xs.length) (hlt : xs.length < g) :
    trace xs.prod = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  exact Classical.byContradiction fun hn => hg _ hpos hlt i (product_walk xs h hn)

variable {U : Type} [Fintype U]

/-- Explicit matrices splitting off the invariant subspace. -/
structure Split (W : Matrix V (Fin r) ℝ) (U : Type) [Fintype U] where
  L : Matrix (Fin r) V ℝ
  E : Matrix V U ℝ
  Q : Matrix U V ℝ
  left : L * W = 1
  orth : Q * W = 0
  whole : E * Q = 1 - W * L

variable {W : Matrix V (Fin r) ℝ} (s : Split W U)
  (P : Mat r →ₗ[ℝ] Matrix V V ℝ)

def Split.lower : Mat r →ₗ[ℝ] Matrix U U ℝ where
  toFun X := s.Q * P X * s.E
  map_add' X Y := by rw [map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' t X := by
    rw [map_smul, Matrix.mul_smul, Matrix.smul_mul]
    rfl

theorem top_prod (hp : ∀ X, P X * W = W * X) (xs : List (Mat r)) :
    (xs.map P).prod * W = W * xs.prod := by
  induction xs with
  | nil => simp
  | cons A xs ih =>
    rw [List.map_cons, List.prod_cons, List.prod_cons, Matrix.mul_assoc, ih,
      ← Matrix.mul_assoc, hp, Matrix.mul_assoc]

theorem Split.lower_prod [DecidableEq U] (hp : ∀ X, P X * W = W * X)
    (xs : List (Mat r)) (hne : 0 < xs.length) :
    (xs.map (s.lower P)).prod = s.Q * (xs.map P).prod * s.E := by
  induction xs with
  | nil => simp at hne
  | cons A xs ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    by_cases h : 0 < xs.length
    · rw [ih h]
      change s.Q * P A * s.E * (s.Q * (xs.map P).prod * s.E) = _
      have hh : s.Q * P A * (s.E * s.Q) = s.Q * P A := by
        rw [s.whole, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
          Matrix.mul_assoc s.Q (P A) W, hp, ← Matrix.mul_assoc s.Q W, s.orth,
          Matrix.zero_mul, Matrix.zero_mul, sub_zero]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ s.E s.Q, hh,
        Matrix.mul_assoc s.Q (P A)]
    · have hz : xs = [] := List.length_eq_zero_iff.mp (by omega)
      subst xs
      simp [Split.lower]

theorem Split.reverses [DecidableEq U] (hp : ∀ X, P X * W = W * X)
    (hs : ∀ X i j, P X i j ≠ 0 → D i j) (hg : GirthAtLeast D g) :
    Reverses g (s.lower P) := by
  intro xs hne hlt
  have h0 : trace (xs.map P).prod = 0 := by
    apply trace_zero_of_girth hg
    · intro A hA
      obtain ⟨X,_,rfl⟩ := List.mem_map.mp hA
      exact hs X
    · simpa using hne
    · simpa using hlt
  rw [s.lower_prod P hp xs hne, Matrix.trace_mul_cycle, s.whole,
    Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, h0, zero_sub,
    Matrix.trace_mul_cycle, top_prod P hp, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, s.left, Matrix.one_mul]

end
end CH.Trace
