module

public import CH.Compression

/-!
The marked level estimate. Mark the top level as well, incorporating it
into the potential. The numerical row bounds can vary from mark to mark.
-/
@[expose] public section

namespace CH
open Finset
open scoped Classical

noncomputable def height (mark : ℕ → Prop) : ℕ → ℕ
  | 0 => 0
  | i+1 => height mark i + if mark (i+1) then 1 else 0

theorem height_mono (mark : ℕ → Prop) : Monotone (height mark) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [height]
  omega

theorem strict_height {mark : ℕ → Prop} {j i : ℕ} (hm : mark i) (h : j < i) :
    height mark j < height mark i := by
  cases i with
  | zero => omega
  | succ i =>
    have h₁ := height_mono mark (show j ≤ i by omega)
    rw [height, ite_eq_left hm]
    omega

theorem height_step {mark : ℕ → Prop} {i j : ℕ} (h : j ≤ i+1) :
    height mark j ≤ height mark i + 1 := by
  have h₁ := height_mono mark h
  rw [height] at h₁
  split at h₁ <;> omega

theorem height_flat {mark : ℕ → Prop} {i j : ℕ}
    (h : j ≤ i+1) (hn : ¬ mark j) : height mark j ≤ height mark i := by
  by_cases h' : j ≤ i
  · exact height_mono mark h'
  have he : j = i+1 := by omega
  subst j
  rw [height, ite_eq_right hn, Nat.add_zero]

variable {V : Type} [Fintype V]

theorem direct_rescale {D : V → V → Prop} {w m : V → ℝ} {c : ℝ} {x : V}
    (hc : 0 < c) (hr : c ≤ mass w (D x))
    (h : ∀ y, D x y → w y ≤ c * m y) : 1 ≤ mass m (D x) := by
  have h' : mass w (D x) ≤ c * mass m (D x) := by
    unfold mass
    rw [mul_sum]
    apply sum_le_sum
    intro y _
    by_cases hy : D x y
    · simpa [hy] using h y hy
    · simp [hy]
  apply le_of_mul_le_mul_left _ hc
  simpa using hr.trans h'

/-- The hypotheses on m only impose lower bounds. Hence overlapping
rules for the multipliers can be combined by taking their maximum. -/
theorem marked_layers [Nonempty V] {g : ℕ} {K H : ℝ} {D : V → V → Prop}
    (hg : GirthAtLeast D g) (hk : 1 ≤ K) (hh : 0 ≤ H)
    (vld : Valid g K) (vhalf : Valid ((g+1)/2) H)
    (w m : V → ℝ) (hw : ∀ v, 0 < w v) (hm : ∀ v, 0 < m v)
    (level : V → ℕ) (mark : ℕ → Prop) (c : ℕ → ℝ)
    (hadv : ∀ x y, D x y → level y ≤ level x + 1)
    (hplain : ∀ x, ¬ mark (level x) → 1 ≤ mass w (D x))
    (hmark : ∀ x, mark (level x) → 0 < c (level x) ∧ c (level x) ≤ mass w (D x))
    (hbase : ∀ y, K * w y ≤ (2*K-1) * m y)
    (hnear : ∀ y, mark (level y) ∨ mark (level y+1) → w y ≤ m y)
    (hscale : ∀ i, mark i → ∀ y, i ≤ level y → level y ≤ i+1 → w y ≤ c i * m y) :
    H ≤ ∑ v, m v := by
  let p := fun v => height mark (level v)
  let light := fun v => ¬ (mark (level v) ∨ mark (level v+1))
  apply compression hg hk hh vld vhalf w m hw hm p light hbase
  · intro v h
    exact hnear v (not_not.mp h)
  · exact fun x y e => height_step (hadv x y e)
  · intro x y z e f h
    have h₁ := height_flat (hadv x y e) (show ¬ mark (level y) from fun t => h (.inl t))
    have h₂ := height_mono mark (hadv y z f)
    rw [height, ite_eq_right (show ¬ mark (level y+1) from fun t => h (.inr t)), Nat.add_zero] at h₂
    exact h₂.trans h₁
  · exact fun y h => hplain y (fun t => h (.inl t))
  · intro x hx
    by_cases h : mark (level x)
    · obtain ⟨hc, hr⟩ := hmark x h
      right
      apply direct_rescale hc hr
      intro y e
      have hle : level x ≤ level y := le_of_not_gt fun hgt =>
        (not_lt_of_ge (hx y e)) (strict_height h hgt)
      exact hscale _ h y hle (hadv _ _ e)
    · exact .inl (hplain _ h)

end CH
