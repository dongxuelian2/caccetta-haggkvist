module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
The missing masses in Section 4 of the draft. The first coordinate starts at
zero here, so `e i b` in this file denotes the paper's e_{i+1,b}. The error
`err i` may depend on the layer. All statements below are finite inequalities.
-/
@[expose] public section

namespace CH
open Finset

/-- Splitting the contribution of a single row between the next layer and
new vertices at the same level gives the two-coordinate inequality. -/
theorem grid_step {layer next old more forward loss : ℝ}
    (h : 1 - loss ≤ (more - old) + forward) :
    (layer - more) + (next - forward) ≤
      (layer - old) + max (next - 1) 0 + loss := by
  linarith [le_max_left (next - 1) (0 : ℝ)]

/-- Summation along one row of the grid, with one boundary term dropped. -/
theorem grid_row_bound (e : ℕ → ℕ → ℝ) (err : ℕ → ℝ) (i n : ℕ)
    (hpos : 0 ≤ e i (n+1))
    (h : ∀ j < n + 1, e (i+1) j + e i (j+1) ≤ e i j + err i) :
    (∑ j ∈ range n, e (i+1) (j+1)) ≤
      e i 0 - e (i+1) 0 + ((n:ℝ)+1) * err i := by
  have hh := sum_le_sum (s := range (n+1)) (fun j hj => h j (mem_range.mp hj))
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at hh
  rw [sum_range_succ' (fun j => e (i+1) j), sum_range_succ' (fun j => e i j),
      sum_range_succ (fun j => e i (j+1))] at hh
  linarith

/-- It suffices to sum on a rectangle. No estimate outside it is used. -/
theorem grid_sum (e : ℕ → ℕ → ℝ) (err : ℕ → ℝ) (m n : ℕ)
    (hpos : ∀ i j, 0 ≤ e i j)
    (h : ∀ i < m, ∀ j < n + 1, e (i+1) j + e i (j+1) ≤ e i j + err i) :
    (∑ i ∈ range m, ∑ j ∈ range n, e (i+1) (j+1)) ≤
      e 0 0 + ((n:ℝ)+1) * (∑ i ∈ range m, err i) := by
  have hh := sum_le_sum (s := range m)
    (fun i hi => grid_row_bound e err i n (hpos _ _) (h i (mem_range.mp hi)))
  rw [sum_add_distrib, ← mul_sum] at hh
  rw [sum_range_sub' (fun i => e i 0)] at hh
  linarith [hpos m 0]

/-- The pointwise estimate for the upper right corner, without dividing by
the two side lengths. This version also covers empty rectangles. -/
theorem grid_corner (e : ℕ → ℕ → ℝ) (err : ℕ → ℝ) (m n : ℕ) (E : ℝ)
    (hpos : ∀ i j, 0 ≤ e i j)
    (h : ∀ i < m, ∀ j < n + 1, e (i+1) j + e i (j+1) ≤ e i j + err i)
    (hprop : ∀ i < m, ∀ j < n, e m n - E ≤ e (i+1) (j+1)) :
    (m:ℝ) * n * (e m n - E) ≤ e 0 0 + ((n:ℝ)+1) * (∑ i ∈ range m, err i) := by
  have hh := sum_le_sum (s := range m) (fun i hi => sum_le_sum (s := range n)
    (fun j hj => hprop i (mem_range.mp hi) j (mem_range.mp hj)))
  simp only [sum_const, card_range, nsmul_eq_mul] at hh
  rw [mul_assoc]
  exact hh.trans (grid_sum e err m n hpos h)

/-- The pointwise estimate with propagation derived from the grid inequality
itself. The last assumption says that more steps cannot increase the mass missed
in a given layer. For an application to finite lists use any nonnegative
extension outside the listed indices. -/
theorem grid_corner_of_steps (e : ℕ → ℕ → ℝ) (err : ℕ → ℝ) (m n : ℕ)
    (hpos : ∀ i j, 0 ≤ e i j)
    (herr : ∀ i < m, 0 ≤ err i)
    (h : ∀ i < m, ∀ j < n + 1, e (i+1) j + e i (j+1) ≤ e i j + err i)
    (hmono : ∀ i ≤ m, ∀ j ≤ n, e i n ≤ e i j) :
    (m:ℝ) * n * (e m n - ∑ i ∈ range m, err i) ≤
       e 0 0 + ((n:ℝ)+1) * (∑ i ∈ range m, err i) := by
  apply grid_corner e err m n _ hpos h
  intro i hi j hj
  let u : ℕ → ℝ := fun k => e k n - ∑ v ∈ range k, err v
  have hstep (k : ℕ) (hk : k < m) : u (k+1) ≤ u k := by
    dsimp [u]
    rw [sum_range_succ]
    linarith [h k hk n (by omega), hpos k (n+1)]
  have hprop (k : ℕ) (hki : i+1 ≤ k) (hkm : k ≤ m) : u k ≤ u (i+1) := by
    induction k, hki using Nat.le_induction with
    | base => exact le_refl _
    | succ k _ ih => exact (hstep k hkm).trans (ih (by omega))
  have hp := hprop m hi le_rfl
  have hnon : 0 ≤ ∑ v ∈ range (i+1), err v := by
    apply sum_nonneg
    intro v hv
    exact herr v (lt_of_lt_of_le (mem_range.mp hv) hi)
  dsimp [u] at hp
  linarith [hmono (i+1) hi (j+1) hj]

end CH
