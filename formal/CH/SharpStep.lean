module

public import CH.TrimmedPrefix
public import CH.Order

/-!
A quantitative version of the trial bound after trimming. The available
margin at half girth pays twice for L, once for each exceptional level.
The proof works over the reals and has no rounding or search step.
-/

@[expose] public section

namespace CH

theorem charge_top {a L θ ε v : ℝ} (hl : 2 ≤ L)
    (he : 0 < ε) (heq : ε * L = θ) (hv : 0 ≤ v) (ha : a ≤ 1+v) :
    max 0 (a-1+θ) / (v/2+ε) ≤ L := by
  rw [div_le_iff₀ (by linarith : 0 < v/2+ε)]
  apply max_le
  · exact mul_nonneg (by linarith) (by linarith)
  · linarith only [mul_nonneg (sub_nonneg.mpr hl) hv, heq, ha]

theorem sharp_step {G H L K θ ε t j a b d x y : ℝ}
    (hG : 480 ≤ G) (hL : L = (G-132)/8) (hK : 2 ≤ K)
    (ht : 0 < t) (htK : t = 1/K + ε)
    (hθ : 0 < θ) (hθL : θ * L = 3)
    (he : 0 < ε) (heL : ε * L = θ)
    (hH : G/2-25 ≤ H) (hj : j ≤ G/2) (hj0 : 0 ≤ j)
    (ha : (j-3)*(1-t) ≤ a) (hb : (j-2)*(1-t) ≤ b)
    (hd : (j-1)*(1-t) ≤ d) (hx : j*(1-t) ≤ x) (hy : x ≤ y)
    (hcut : ∀ ρ : ℝ, 0 < ρ → ρ + (x-d)/K ≤ 1 - (y-x) →
      H ≤ (1/2+1/G) * x + (x-a) + (x-b)/θ + max 0 (x-d-1+θ)/ρ) :
    (j+1)*(1-t) ≤ y := by
  by_contra! hbad
  let v := x - j*(1-t)
  have hv : 0 ≤ v := sub_nonneg.mpr hx
  have hδ : v+t < 1-(y-x) := by dsimp only [v]; linarith only [hbad]
  have hv1 : v < 1 := by linarith only [hδ, ht, hy]
  have hd' : x-d ≤ 1+v := by dsimp only [v]; linarith only [hd, ht]
  have hb' : x-b ≤ 3 := by dsimp only [v] at hv1; linarith only [hb, hv1, ht]
  have ha' : x-a ≤ 4 := by dsimp only [v] at hv1; linarith only [ha, hv1, ht]
  have hK0 : 0 < K := by linarith
  have hdiv : (x-d)/K ≤ 1/K + v/2 := by
    rw [div_le_iff₀ hK0]
    linarith only [div_mul_cancel₀ (1:ℝ) hK0.ne', mul_nonneg (sub_nonneg.mpr hK) hv, hd']
  have hcut' := hcut (v/2+ε) (by linarith only [hv,he]) (by linarith only [hdiv,htK,hδ])
  have htop := charge_top (by linarith : 2 ≤ L) he heL hv hd'
  have hpen : (x-b)/θ ≤ L := by rw [div_le_iff₀ hθ]; linarith only [hb', hθL]
  have hx' : x ≤ G/2 + 1 := by
    dsimp only [v] at hv1
    linarith only [hv1, hj, mul_nonneg hj0 ht.le]
  have hbase : (1/2+1/G) * x < G/4 + 2 := by
    have hG0 : 0 < G := by linarith
    have hi : 1/G < 1 := by rw [div_lt_iff₀ hG0]; linarith
    have h1 := mul_le_mul_of_nonneg_left hx' (div_pos (by norm_num : (0:ℝ) < 1) hG0).le
    linarith only [div_mul_cancel₀ (1:ℝ) hG0.ne', hx', h1, hi]
  linarith only [hL, hH, hcut', hbase, ha', hpen, htop]

/-- Explicit loss per layer, valid for g ≥ 480. -/
noncomputable def loss (g : ℕ) : ℝ :=
  1/((g:ℝ)-25) + 3 / (((g:ℝ)-132)/8)^2

theorem small_loss {g : ℕ} (hsize : 480 ≤ g) :
    0 < loss g ∧ loss g ≤ 1 := by
  have hg : 480 ≤ (g:ℝ) := by exact_mod_cast hsize
  have hk : 2 ≤ (g:ℝ)-25 := by linarith
  have hl : 3 ≤ ((g:ℝ)-132)/8 := by linarith
  have hk0 : 0 < (g:ℝ)-25 := by linarith
  have hl0 : 0 < ((g:ℝ)-132)/8 := by linarith
  have h1 : 1/((g:ℝ)-25) ≤ 1/2 := by rw [div_le_iff₀ hk0]; linarith only [hk]
  have h2 : 3/(((g:ℝ)-132)/8)^2 ≤ 1/2 := by
    rw [div_le_iff₀ (pow_pos hl0 2)]
    nlinarith only [hl]
  unfold loss
  exact ⟨by positivity, by linarith only [h1,h2]⟩

end CH
