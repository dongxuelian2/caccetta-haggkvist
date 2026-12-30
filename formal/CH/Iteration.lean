module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Tactic.Linarith

/-!
The finite numerical part of the iteration in Section 5. The small errors are
bounded explicitly here. Establishing those estimates for the graph is a
separate part of the paper, outside this file.
-/
@[expose] public section

namespace CH

/-- The two endpoint sets are disjoint, so the sum of their lower bounds
cannot exceed the total. Here `x` includes the retained interior contribution. -/
theorem forced_deficit {W g L s x y a D γ : ℝ}
    (hW : W ≤ g - 1 - γ) (hs : L + s = g - 1)
    (hdisjoint : x + y ≤ W) (hin : s - γ/16 ≤ y)
    (hout : L + a - D - γ/32 ≤ x) :
    a + 29*γ/32 ≤ D := by
  linarith

/-- Quantitative pigeonhole calculation. The two ends together cost at most
`3γ/32`, which allows for rounding in the choice of interior indices. -/
theorem many_candidates {a D γ density : ℝ} (hγ : 0 < γ)
    (hlower : a + 29*γ/32 ≤ D)
    (hupper : D ≤ a + γ/2 + density + 3*γ/32) :
    γ/4 < density := by
  linarith

/-- If a vertex returns early, the full outgoing unit from the old prefix
pays for the loss in the exterior estimate. -/
theorem early_gain {a γ τ e : ℝ}
    (hγ : 0 < γ) (ha : a + γ/2 ≤ 1)
    (hτ : τ ≤ γ/100) (he : e ≤ γ/32) :
    a + γ/4 ≤ 1 - τ - γ/16 - γ/128 - e := by
  linarith

/-- The late-return case, with the radius and growth errors pooled in `e`. -/
theorem late_gain {a γ τ e : ℝ} (hγ : 0 < γ)
    (hτ : τ ≤ γ/100) (he : e ≤ γ/32) :
    a + γ/4 ≤ a + γ/2 - γ/32 - τ/2 - e := by
  linarith

/-- No nonempty collection of attained values obeys both the upper budget
and the uniform improvement rule at a fixed positive parameter. -/
theorem iteration (A : Set ℝ) (γ : ℝ) (hγ : 0 < γ) (hzero : 0 ∈ A)
    (hbudget : ∀ a ∈ A, a + 29*γ/32 ≤ 1)
    (hgain : ∀ a ∈ A, a + γ/2 ≤ 1 → a + γ/4 ∈ A) : False := by
  have hbd : BddAbove A := ⟨1, fun a ha => by linarith [hbudget a ha]⟩
  have hnear : sSup A - γ/4 < sSup A := by linarith
  obtain ⟨a, ha, hclose⟩ := exists_lt_of_lt_csSup ⟨0, hzero⟩ hnear
  have hnext := hgain a ha (by linarith [hbudget a ha])
  linarith [le_csSup hbd hnext]

end CH
