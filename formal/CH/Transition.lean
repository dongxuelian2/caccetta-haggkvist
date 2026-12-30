module

public import CH.SharpOrder

/-!
One transition with an arbitrary starting surplus. Both the ordinary and
exterior arguments can use this version without assuming that the trial
bounds increase at a constant rate.
-/

@[expose] public section

namespace CH

theorem trial_transition {H L K θ ε t q c a b x y z : ℝ}
    (hl : 3 ≤ L) (hk : 2 ≤ K) (ht : 0 < t) (htK : t = 1/K + ε)
    (hθ : 0 < θ) (hθL : θ * L = 3) (he : 0 < ε) (heL : ε * L = θ)
    (ha : z - 2 ≤ a) (hb : z - 1 ≤ b) (hx : z ≤ x) (hy : x ≤ y)
    (hroom : x < z + 1 → c*x + q + 2*L < H)
    (hcut : ∀ ρ : ℝ, 0 < ρ → ρ + (x-b)/K ≤ 1 - (y-x) →
      H ≤ c*x + q + (x-a)/θ + max 0 (x-b-1+θ)/ρ) :
    z + 1 - t ≤ y := by
  by_contra! hbad
  let v := x-z
  have hv : 0 ≤ v := sub_nonneg.mpr hx
  have hδ : v+t < 1-(y-x) := by dsimp [v]; linarith only [hbad]
  have hb' : x-b ≤ 1+v := by dsimp [v]; linarith only [hb]
  have ha' : x-a ≤ 3 := by linarith only [ha, hbad, ht, hy]
  have hk0 : 0 < K := by linarith
  have hdiv : (x-b)/K ≤ 1/K + v/2 := by
    rw [div_le_iff₀ hk0]
    linarith only [div_mul_cancel₀ (1:ℝ) hk0.ne', mul_nonneg (sub_nonneg.mpr hk) hv, hb']
  have hcut' := hcut (v/2+ε) (by linarith only [hv,he]) (by linarith only [hdiv,htK,hδ])
  have htop := charge_top (by linarith : 2 ≤ L) he heL hv hb'
  have hpen : (x-a)/θ ≤ L := by rw [div_le_iff₀ hθ]; linarith only [ha', hθL]
  linarith only [hroom (by linarith only [hbad,hy,ht]), hcut', hpen, htop]

theorem linear_cost {G : ℝ} (hg : 480 ≤ G) :
    G-25 ≤ (2*(G-25)-1)*(1/2+1/G) := by
  have hg0 : 0 < G := by linarith
  have h : 1/G ≤ 1/102 := by rw [div_le_iff₀ hg0]; linarith
  linarith only [div_mul_cancel₀ (1:ℝ) hg0.ne', h]

theorem theta_id {L : ℝ} (hl : 3 ≤ L) :
    0 < 3/L ∧ 3/L ≤ 1 ∧ 3/L * L = 3 ∧ 0 < 3/L^2 ∧ 3/L^2 * L = 3/L := by
  have hl0 : 0 < L := by linarith
  refine ⟨by positivity, ?_, div_mul_cancel₀ _ hl0.ne', by positivity, ?_⟩
  · rw [div_le_iff₀ hl0]
    linarith
  · apply mul_right_cancel₀ hl0.ne'
    rw [sq, mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hl0.ne' hl0.ne'), div_mul_cancel₀ _ hl0.ne']

theorem half_lower (g : ℕ) : (g:ℝ)/2-25 ≤ ((((g+1)/2 : ℕ)):ℝ)-25 := by
  have h : (g:ℝ) ≤ 2*((((g+1)/2 : ℕ)):ℝ) := by
    exact_mod_cast (show g ≤ 2*((g+1)/2) by omega)
  linarith

theorem half_radius {g i : ℕ} (h : i ≤ g/2) : (i:ℝ) ≤ (g:ℝ)/2 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact_mod_cast (show i*2 ≤ g by omega)

theorem radius_lower (g : ℕ) : ((g:ℝ)-1)/2 ≤ ((g/2:ℕ):ℝ) := by
  have h : (g:ℝ) ≤ 2*((g/2:ℕ):ℝ)+1 := by
    exact_mod_cast (show g ≤ 2*(g/2)+1 by omega)
  linarith

/-- A convenient estimate for charging the compressed ordinary levels. -/
theorem half_charge {G x : ℝ} (hG : 480 ≤ G) (hx : x ≤ G/2+1) :
    (1/2+1/G)*x < G/4+2 := by
  have hG0 : 0 < G := by linarith
  have hi : 1/G < 1 := by rw [div_lt_iff₀ hG0]; linarith
  have h := mul_le_mul_of_nonneg_left hx (div_pos (by norm_num : (0:ℝ) < 1) hG0).le
  linarith only [div_mul_cancel₀ (1:ℝ) hG0.ne', hx, h, hi]

end CH
