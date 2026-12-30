module

public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
Four indices for two one-sided comparisons. A colour records which interval
of length at most δ contains the value of an ordered pair. Only the closeness
of identically coloured values is needed. There is no monotonicity hypothesis.
-/
@[expose] public section

namespace CH
open Finset

private theorem ordered_collision {s : Finset ℕ} {B : ℕ} (f : ℕ → ℕ)
    (hcol : ∀ x ∈ s, f x < B) (hs : B < s.card) :
    ∃ i ∈ s, ∃ j ∈ s, i < j ∧ f i = f j := by
  have hm : Set.MapsTo f (s : Set ℕ) (range B : Set ℕ) :=
    fun x hx => mem_range.mpr (hcol x hx)
  obtain ⟨i, hi, j, hj, hne, he⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to (by simpa using hs : (range B).card < s.card) hm
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨i, hi, j, hj, h, he⟩
  · exact ⟨j, hj, i, hi, h, he.symm⟩

/-- The choice used in (N) of the incoming-ball note. -/
theorem four_indices (s : Finset ℕ) (B : ℕ) (δ : ℝ)
    (A : ℕ → ℕ → ℝ) (colour : ℕ → ℕ → ℕ)
    (hs : B * (B + 1) + 1 < s.card)
    (hcol : ∀ x ∈ s, ∀ y ∈ s, x < y → colour x y < B)
    (hclose : ∀ x ∈ s, ∀ y ∈ s, ∀ u ∈ s, ∀ v ∈ s,
      x < y → u < v → colour x y = colour u v → A x y ≤ A u v + δ) :
    ∃ t ∈ s, ∃ i ∈ s, ∃ j ∈ s, ∃ l ∈ s,
      t < i ∧ i < j ∧ j < l ∧ A i l - δ ≤ A t i ∧ A i l - δ ≤ A j l := by
  classical
  have hn : s.Nonempty := card_pos.mp (by omega)
  let s₁ := s.erase (s.min' hn)
  have hs₁ : B * (B + 1) < s₁.card := by
    dsimp [s₁]
    rw [card_erase_of_mem (s.min'_mem hn)]
    omega
  have hmax : ∀ v : ℕ, ∃ u : ℕ, v ∈ s₁ →
      u ∈ s ∧ u < v ∧ ∀ h ∈ s, h < v → A h v ≤ A u v := by
    intro v
    by_cases hv : v ∈ s₁
    · obtain ⟨hne, hmem⟩ := mem_erase.mp hv
      have hl : s.min' hn < v := lt_of_le_of_ne (s.min'_le _ hmem) (Ne.symm hne)
      have hn' : (s.filter (· < v)).Nonempty :=
        ⟨_, mem_filter.mpr ⟨s.min'_mem hn, hl⟩⟩
      obtain ⟨u, hu, hbest⟩ := exists_max_image _ (fun x => A x v) hn'
      obtain ⟨hum, hul⟩ := mem_filter.mp hu
      exact ⟨u, fun _ => ⟨hum, hul, fun h hh hhv => hbest h (mem_filter.mpr ⟨hh, hhv⟩)⟩⟩
    · exact ⟨0, fun h => False.elim (hv h)⟩
  choose u hu using hmax
  let f : ℕ → ℕ := fun v => colour (u v) v
  have hf : ∀ v ∈ s₁, f v ∈ range B := by
    intro v hv
    exact mem_range.mpr (hcol _ (hu v hv).1 _ (mem_of_mem_erase hv) (hu v hv).2.1)
  obtain ⟨b, _, hb⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hf
    (by simpa using hs₁ : (range B).card * (B+1) < s₁.card)
  let s₂ := s₁.filter (fun v => f v = b)
  have hs₂ : B + 1 < s₂.card := hb
  have hn₂ : s₂.Nonempty := card_pos.mp (by omega)
  let l := s₂.max' hn₂
  have hl : l ∈ s₂ := s₂.max'_mem hn₂
  have hl₁ : l ∈ s₁ := (mem_filter.mp hl).1
  have hls : l ∈ s := mem_of_mem_erase hl₁
  let s₃ := s₂.erase l
  have hs₃ : B < s₃.card := by
    dsimp [s₃]
    rw [card_erase_of_mem hl]
    omega
  have inside : ∀ v ∈ s₃, v ∈ s ∧ v ∈ s₁ ∧ v < l ∧ f v = b := by
    intro v hv
    obtain ⟨hne, hmem⟩ := mem_erase.mp hv
    obtain ⟨hm, he⟩ := mem_filter.mp hmem
    exact ⟨mem_of_mem_erase hm, hm, lt_of_le_of_ne (s₂.le_max' _ hmem) hne, he⟩
  obtain ⟨i, hi, j, hj, hij, he⟩ := ordered_collision (s := s₃) (fun x => colour x l)
    (fun v hv => hcol _ (inside v hv).1 _ hls (inside v hv).2.2.1) hs₃
  obtain ⟨his, hi₁, hil, hfi⟩ := inside i hi
  obtain ⟨hjs, _, hjl, _⟩ := inside j hj
  obtain ⟨hts, hti, _⟩ := hu i hi₁
  obtain ⟨huls, hull, hmaxl⟩ := hu l hl₁
  have eqc : colour (u l) l = colour (u i) i := (mem_filter.mp hl).2.trans hfi.symm
  have h₁ := hclose _ huls _ hls _ hts _ his hull hti eqc
  have h₂ := hclose _ his _ hls _ hjs _ hls hil hjl he
  refine ⟨u i, hts, i, his, j, hjs, l, hls, hti, hij, hjl, ?_, ?_⟩
  · linarith [hmaxl i his hil]
  · linarith

end CH
