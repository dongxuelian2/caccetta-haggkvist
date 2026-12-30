module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
Complementary distance layers for arbitrary real masses. Girth is expressed
as the absence of a positive closed walk shorter than a given threshold.
-/
@[expose] public section

namespace CH
open Finset
open scoped Classical
variable {V : Type*} {D : V → V → Prop}

/-- Walk of exactly the indicated length. -/
inductive Walk (D : V → V → Prop) : ℕ → V → V → Prop where
  | nil (v : V) : Walk D 0 v v
  | step {n : ℕ} {u v w : V} (edge : D u v) (tail : Walk D n v w) :
      Walk D (n+1) u w

theorem Walk.append {m n : ℕ} {u v w : V}
    (h : Walk D m u v) (h' : Walk D n v w) : Walk D (m+n) u w := by
  induction h with
  | nil => simpa only [Nat.zero_add] using h'
  | step e _ ih => simpa only [Nat.succ_add] using Walk.step e (ih h')

def Short (D : V → V → Prop) (i : ℕ) (u v : V) : Prop :=
  ∃ k, 0 < k ∧ k ≤ i ∧ Walk D k u v

def GirthAtLeast (D : V → V → Prop) (g : ℕ) : Prop :=
  ∀ k, 0 < k → k < g → ∀ v, ¬Walk D k v v

theorem complementary {i j g : ℕ} (hg : GirthAtLeast D g) (hij : i+j < g)
    {u v : V} (h : Short D i u v) (h' : Short D j v u) : False := by
  obtain ⟨k, hk, hki, h⟩ := h
  obtain ⟨l, hl, hlj, h'⟩ := h'
  exact hg (k+l) (by omega) (by omega) u (h.append h')

variable [Fintype V]

noncomputable def massOut (D : V → V → Prop) (w : V → ℝ) (i : ℕ) (v : V) : ℝ :=
  ∑ u, if Short D i v u then w u else 0

noncomputable def massIn (D : V → V → Prop) (w : V → ℝ) (i : ℕ) (v : V) : ℝ :=
  ∑ u, if Short D i u v then w u else 0

theorem exchange (D : V → V → Prop) (w : V → ℝ) (j : ℕ) :
    (∑ v, w v * massOut D w j v) = ∑ v, w v * massIn D w j v := by
  simp only [massOut, massIn, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  by_cases h : Short D j b a
  · simp [h, mul_comm]
  · simp [h]

theorem mass_disjoint {i j g : ℕ} (hg : GirthAtLeast D g) (hij : i+j < g)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (v : V) :
    massOut D w i v + massIn D w j v + w v ≤ ∑ u, w u := by
  have hd : (∑ u, if u = v then w u else 0) = w v := by simp
  unfold massOut massIn
  conv_lhs => rhs; rw [← hd]
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro u _
  by_cases huv : u = v
  · subst u
    have hno (l : ℕ) (hl : l < g) : ¬Short D l v v := by
      rintro ⟨k, hk, hkl, hh⟩
      exact hg k hk (by omega) v hh
    simp [hno i (by omega), hno j (by omega)]
  · by_cases h : Short D i v u
    · have h' : ¬Short D j u v := complementary hg hij h
      simp [huv, h, h']
    · by_cases h' : Short D j u v
      · simp [huv, h, h']
      · simpa [huv, h, h'] using hw u

/-- Include the diagonal correction, with no division by total mass. -/
theorem weighted_pair {i j g : ℕ} (hg : GirthAtLeast D g) (hij : i+j < g)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    (∑ v, w v * massOut D w i v) + (∑ v, w v * massOut D w j v) +
      (∑ v, w v * w v) ≤ (∑ v, w v) * (∑ v, w v) := by
  rw [exchange D w j, ← sum_add_distrib, ← sum_add_distrib, sum_mul]
  apply sum_le_sum
  intro v _
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (mass_disjoint hg hij w hw v) (hw v)

/-- Used to initialize the change of root. -/
theorem incoming_witness [Nonempty V] (D : V → V → Prop) (w : V → ℝ)
    (hw : ∀ v, 0 < w v) (s : ℕ) (c : ℝ)
    (hout : ∀ v, c ≤ massOut D w s v) : ∃ v, c ≤ massIn D w s v := by
  by_contra h
  have hp (v : V) : w v * massIn D w s v < w v * massOut D w s v :=
    mul_lt_mul_of_pos_left ((lt_of_not_ge (fun h' => h ⟨v, h'⟩)).trans_le (hout v)) (hw v)
  have hh := sum_lt_sum_of_nonempty (s := (univ : Finset V)) univ_nonempty
    (fun v _ => hp v)
  exact (ne_of_lt hh) (exchange D w s).symm

end CH
