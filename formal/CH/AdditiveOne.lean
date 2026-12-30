module

public import CH.Adaptive

/-!
An explicit additive-one result for all g ≥ 10^7, with a positive margin.
This file combines the two disjoint sources of growth and specializes the
weighted proof to a statement about cardinalities. The strict conjectured
coefficient g−1 is not obtained.
-/

@[expose] public section

namespace CH
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [Nonempty V] {D : V → V → Prop} {g : ℕ} {w : V → ℝ}

omit [Nonempty V] in
theorem mean_lower (w : V → ℝ) (hw : ∀ v, 0 < w v) (f : V → ℝ)
    {a : ℝ} (h : ∀ v, a ≤ f v) :
    (∑ v, w v)*a ≤ ∑ v, w v * f v := by
  rw [sum_mul]
  exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v) (hw v).le

omit [Nonempty V] in
theorem mean_gain (hg : GirthAtLeast D g) (hsize : 10000000 ≤ g)
    (hw : ∀ v, 0 < w v) (hdeg : ∀ v, 1 ≤ mass w (D v))
    (hW : (∑ v, w v) ≤ (g:ℝ)) :
    (∑ v, w v) * (((g/2:ℕ):ℝ)*(1-loss g)+1/12800) ≤
      ∑ v, w v * massOut D w (g/2) v := by
  let X := High D w g
  let a := ((g/2:ℕ):ℝ)*(1-loss g)
  by_cases h : mass w X ≤ (g:ℝ)/1600
  · exact mean_lower w hw _ (gain_if_few hg hsize hw hdeg h)
  have hrow (v : V) :
      w v * a + (if X v then w v else 0)*(1/8) ≤ w v * massOut D w (g/2) v := by
    by_cases hv : X v
    · rw [ite_eq_left hv, ← mul_add]
      exact mul_le_mul_of_nonneg_left hv (hw v).le
    · rw [ite_eq_right hv, zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_left (sharp_growth hg (by omega) hw hdeg v (g/2) le_rfl)
        (hw v).le
  have hh := sum_le_sum (s := (univ : Finset V)) fun v _ => hrow v
  rw [sum_add_distrib, ← sum_mul, ← sum_mul] at hh
  change (∑ v, w v)*a + mass w X*(1/8) ≤ _ at hh
  apply le_trans _ hh
  change (∑ v, w v)*(a+1/12800) ≤ _
  linarith only [hW, lt_of_not_ge h]

/-- Explicit constant, with weights normalized to outgoing mass at least one. -/
theorem additive_one_unit (hg : GirthAtLeast D g) (hsize : 10000000 ≤ g)
    (hw : ∀ v, 0 < w v) (hdeg : ∀ v, 1 ≤ mass w (D v)) :
    (g:ℝ)-2+1/32000 < ∑ v, w v := by
  let W := ∑ v, w v
  let m := (g-1)/2
  let n := g/2
  have hmn : m+n+1 = g := by dsimp [m,n]; omega
  have hm : m ≤ g/2 := by dsimp [m]; omega
  have hm' : (m:ℝ)+(n:ℝ)+1 = (g:ℝ) := by exact_mod_cast hmn
  by_cases hW : W ≤ (g:ℝ)
  · have hpos : 0 < W := sum_pos (fun v _ => hw v) univ_nonempty
    have hdiag : 0 < ∑ v, w v * w v :=
      sum_pos (fun v _ => mul_pos (hw v) (hw v)) univ_nonempty
    have h₁ := mean_lower w hw (massOut D w m)
      (fun v => sharp_growth hg (by omega) hw hdeg v m hm)
    have h₂ := mean_gain hg hsize hw hdeg hW
    have h₃ := weighted_pair hg (show m+n < g by omega) w (fun v => (hw v).le)
    have ha : ((m:ℝ)+(n:ℝ))*(1-loss g) + 1/12800 < W := by
      apply lt_of_mul_lt_mul_left _ hpos.le
      dsimp only [W,n] at *
      linarith only [h₁,h₂,h₃,hdiag]
    have ht : (g:ℝ)-1 = (m:ℝ)+(n:ℝ) := by linarith only [hm']
    rw [← ht] at ha
    have hG : 10000000 ≤ (g:ℝ) := by exact_mod_cast hsize
    have hsmall : 400/(g:ℝ) ≤ 1/25000 := by
      rw [div_le_iff₀ (by linarith : 0 < (g:ℝ))]
      linarith only [hG]
    change _ < W
    linarith only [ha, hsmall, loss_bound (show 480 ≤ g by omega)]
  · change _ < W
    linarith only [lt_of_not_ge hW]

/-- Weighted statement without normalization. -/
theorem additive_one_weighted (hg : GirthAtLeast D g) (hsize : 10000000 ≤ g)
    (hw : ∀ v, 0 < w v) {r : ℝ} (hr : 0 < r) (hdeg : ∀ v, r ≤ mass w (D v)) :
    ((g:ℝ)-2+1/32000)*r < ∑ v, w v := by
  let a := fun v => w v * r⁻¹
  have ha (v : V) : 0 < a v := mul_pos (hw v) (inv_pos.mpr hr)
  have hn (x : V) : 1 ≤ mass a (D x) := by
    rw [mass_scale w, ← div_eq_mul_inv, le_div_iff₀ hr, one_mul]
    exact hdeg _
  have h := additive_one_unit hg hsize ha hn
  simp only [a, ← sum_mul] at h
  rw [← div_eq_mul_inv] at h
  exact (lt_div_iff₀ hr).mp h

/-- The main finite statement expressed using only natural numbers. -/
theorem additive_one_margin (hg : GirthAtLeast D g) (hsize : 10000000 ≤ g)
    {r : ℕ} (hr : 0 < r) (hdeg : ∀ v, r ≤ (univ.filter (D v)).card) :
    (32000*(g-2)+1)*r < 32000*Fintype.card V := by
  have hrow (v : V) : (r:ℝ) ≤ mass (fun _ => 1) (D v) := by
    unfold mass
    rw [← sum_filter]
    simpa using (show (r:ℝ) ≤ ((univ.filter (D v)).card:ℝ) by exact_mod_cast hdeg v)
  have h := additive_one_weighted hg hsize (fun _ => zero_lt_one)
    (show 0 < (r:ℝ) by exact_mod_cast hr) hrow
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  have hsub : (g:ℝ)-2 = ((g-2:ℕ):ℝ) := by
    rw [Nat.cast_sub (show 2 ≤ g by omega)]
    norm_num
  rw [hsub] at h
  have hh : (32000*((g-2:ℕ):ℝ)+1)*(r:ℝ) < 32000*(Fintype.card V:ℝ) := by
    linarith only [h]
  exact_mod_cast hh

/-- The project's additive-one threshold in the stated girth range. -/
theorem additive_one (hg : GirthAtLeast D g) (hsize : 10000000 ≤ g)
    {r : ℕ} (hr : 0 < r) (hdeg : ∀ v, r ≤ (univ.filter (D v)).card) :
    (g-2)*r < Fintype.card V := by
  have h := additive_one_margin hg hsize hr hdeg
  rw [add_mul, mul_assoc, one_mul] at h
  omega

end CH
