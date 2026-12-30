module

public import CH.Interpolate
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
The non-strict dimension inequality for trace-reversing linear maps
would imply the strict order inequality for digraphs. The matrix
inequality appears explicitly as a hypothesis.
-/
@[expose] public section

namespace CH.Trace
open Matrix Finset
open scoped Classical
noncomputable section

variable {V : Type} {D : V → V → Prop} {g r k : ℕ}

def replace (D : V → V → Prop) (g : ℕ) (x y : V × ZMod g) : Prop :=
  D x.1 y.1 ∨ (x.1 = y.1 ∧ y.2 = x.2 + 1)

theorem project {x y : V × ZMod g} (w : Walk (replace D g) k x y) :
    (x.1 = y.1 ∧ y.2 = x.2 + (k : ZMod g)) ∨ Short D k x.1 y.1 := by
  induction w with
  | nil a => exact Or.inl ⟨rfl, by simp⟩
  | @step n a b c e _ ih =>
    rcases e with e|⟨h,h'⟩
    · right
      rcases ih with ⟨hi,_⟩|⟨l,hl,hle,w⟩
      · rw [← hi]
        exact ⟨1, by omega, by omega, .step e (.nil _)⟩
      exact ⟨l+1, by omega, by omega, .step e w⟩
    · rw [h]
      rcases ih with ⟨hi,hj⟩|⟨l,hl,hle,w⟩
      · exact Or.inl ⟨hi,by rw [hj,h',Nat.cast_add,Nat.cast_one]; ac_rfl⟩
      exact Or.inr ⟨l,hl,by omega,w⟩

theorem replace_girth (hg : GirthAtLeast D g) : GirthAtLeast (replace D g) g := by
  intro k hk hlt x hx
  rcases project hx with ⟨_,h⟩|⟨l,hl,hle,w⟩
  · have hz : (k : ZMod g) = 0 := add_left_cancel (h.symm.trans (add_zero x.2).symm)
    exact (Nat.not_dvd_of_pos_of_lt hk hlt) ((ZMod.natCast_eq_zero_iff k g).mp hz)
  exact hg _ hl (by omega) _ w

variable [Fintype V]

theorem replace_degree [NeZero g] (hg : GirthAtLeast D g) (h : 2 ≤ g)
    (hd : ∀ i, r ≤ (univ.filter (D i)).card) (x : V × ZMod g) :
    r*g+1 ≤ (univ.filter (replace D g x)).card := by
  let S := (univ.filter (D x.1)) ×ˢ (univ : Finset (ZMod g))
  let y : V × ZMod g := (x.1,x.2+1)
  have hn : ¬D x.1 x.1 := fun e => hg 1 (by omega) (by omega) x.1 (.step e (.nil _))
  have hu : y ∉ S := by simp [S, y, hn]
  have hs : insert y S ⊆ univ.filter (replace D g x) := by
    intro z hz
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hz with rfl|h'
    · exact Or.inr ⟨rfl,rfl⟩
    · exact Or.inl (mem_filter.mp (mem_product.mp h').1).2
  apply le_trans _ (Finset.card_le_card hs)
  rw [Finset.card_insert_of_notMem hu, show S.card = _ from card_product _ _,
    card_univ, ZMod.card]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (hd x.1)) _

/-- This bound is an open question here for g ≥ 4. -/
def DimensionBound (g : ℕ) : Prop :=
  ∀ {r m : ℕ}, 0 < r → ∀ F : Mat r →ₗ[ℝ] Mat m,
    Reverses g F → (g-2)*r ≤ m

theorem order_of_dimension [Nonempty V] (bound : DimensionBound g)
    (hg : GirthAtLeast D g) (h : 2 ≤ g) (hd : ∀ i, r ≤ (univ.filter (D i)).card) :
    (g-1)*r < Fintype.card V := by
  let _ : NeZero g := ⟨by omega⟩
  have d := replace_degree hg h hd
  obtain ⟨F,hF⟩ := trace_map (replace_girth hg) d
  have hw := bound (by omega) F hF
  have hs : r*g+1 ≤ Fintype.card (V × ZMod g) :=
    (d (Classical.arbitrary _)).trans (card_filter_le _ _ |>.trans (le_of_eq card_univ))
  rw [Fintype.card_prod,ZMod.card] at hw hs
  by_contra! hl
  have hb := Nat.mul_le_mul_right g hl
  have he : (g-2)*(r*g+1)+(r*g+1) = (g-1)*r*g+(g-1) := by
    rw [show g-1=g-2+1 by omega]
    ring
  omega

theorem Reverses.one {m : ℕ} {F : Mat r →ₗ[ℝ] Mat m}
    (h : Reverses g F) (hg : 2 ≤ g) (X : Mat r) :
    trace (F X) = -trace X := by
  simpa using h [X] (by simp) (by simp; omega)

theorem Reverses.two {m : ℕ} {F : Mat r →ₗ[ℝ] Mat m}
    (h : Reverses g F) (hg : 3 ≤ g) (X Y : Mat r) :
    trace (F X * F Y) = -trace (X * Y) := by
  simpa using h [X,Y] (by simp) (by simp; omega)

theorem Reverses.injective {m : ℕ} {F : Mat r →ₗ[ℝ] Mat m}
    (h : Reverses g F) (hg : 3 ≤ g) : Function.Injective F := by
  intro X Y he
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro A
  exact neg_injective ((h.two hg X A).symm.trans (by rw [he, h.two hg]))

theorem Reverses.larger {m : ℕ} {F : Mat r →ₗ[ℝ] Mat m}
    (h : Reverses g F) (hg : 3 ≤ g) (hr : 0 < r) : r < m := by
  have hi := h.injective hg
  have hc := LinearMap.finrank_le_finrank_of_injective hi
  have hh : r*r ≤ m*m := by simpa [Mat, Module.finrank_matrix] using hc
  have hl : r ≤ m := le_of_not_gt fun hm =>
    (not_lt_of_ge hh) (Nat.mul_self_lt_mul_self hm)
  rcases hl.eq_or_lt with eq|lt
  · subst m
    have hs := LinearMap.surjective_of_injective hi
    have he : F (1 : Mat r) = 1 := by
      apply Matrix.ext_iff_trace_mul_right.mpr
      intro X
      obtain ⟨Y,rfl⟩ := hs X
      rw [h.two hg, Matrix.one_mul, Matrix.one_mul, h.one (by omega)]
    have h1 := h.one (by omega) (1 : Mat r)
    rw [he, Matrix.trace_one, Fintype.card_fin] at h1
    have hr' : (0:ℝ) < r := by exact_mod_cast hr
    linarith
  exact lt

theorem dimension_three : DimensionBound 3 := by
  intro r m hr F h
  simpa using le_of_lt (h.larger (by decide) hr)

end
end CH.Trace
