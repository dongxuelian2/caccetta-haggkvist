module

public import CH.Prefix

/-!
A linear lower bound for every positive ball through radius floor(g/2).
The constants here have slack, in order to obtain an explicit threshold.
-/

@[expose] public section

namespace CH

private theorem trial_step {G H t j a b x y : ℝ}
    (hG : 240 ≤ G) (ht : 0 < t) (ht' : t ≤ 1) (htG : t * G = 24)
    (hH : 5*G/16 ≤ H) (hj : j ≤ G/2) (hj0 : 0 ≤ j)
    (ha : (j-2)*(1-t) ≤ a) (hb : (j-1)*(1-t) ≤ b)
    (hx : j*(1-t) ≤ x) (hy : x ≤ y)
    (hcut : y-x < 1 → H ≤ (1/2+t/24) * x + (x-a) + (x-b) / (1-(y-x))) :
    (j+1)*(1-t) ≤ y := by
  by_contra! hbad
  let r := x - j*(1-t)
  have hr : 0 ≤ r := sub_nonneg.mpr hx
  have hδ : r+t < 1-(y-x) := by dsimp only [r]; linarith only [hbad]
  have hδ0 : 0 < 1-(y-x) := by linarith only [ht, hr, hδ]
  have hr1 : r < 1 := by linarith only [hδ, ht, hy]
  have hb' : x-b ≤ r+1 := by dsimp only [r]; linarith only [hb, ht]
  have ha' : x-a ≤ 3 := by dsimp only [r] at hr1; linarith only [ha, hr1, ht]
  have hq : (x-b) / (1-(y-x)) ≤ G/24 := by
    rw [div_le_iff₀ hδ0]
    have h1 := mul_le_mul_of_nonneg_left hδ.le (show 0 ≤ G by linarith)
    have h2 := mul_nonneg (show 0 ≤ G-24 by linarith) hr
    linarith only [htG, h1, h2, hb']
  have hx' : x ≤ G/2 + 1 := by
    dsimp only [r] at hr1
    linarith only [hr1, hj, mul_nonneg hj0 ht.le]
  have he : (1/2+t/24) * x < G/4 + 2 := by
    have h1 := mul_le_mul_of_nonneg_left hx' ht.le
    linarith only [h1, htG, ht', hx']
  have hc := hcut (by linarith only [hδ0])
  linarith only [hG, hc, hH, hq, he, ha']

variable {V : Type} [Fintype V] {D : V → V → Prop} {g : ℕ} {w : V → ℝ}

/-- Quantified substitute for the preliminary growth argument. -/
theorem linear_growth (hg : GirthAtLeast D g) (hsize : 240 ≤ g)
    (hw : ∀ v, 0 < w v) (hdeg : ∀ y, 1 ≤ mass w (D y)) (x : V)
    (i : ℕ) (hi : i ≤ g/2) :
    (i:ℝ)*(1-24/(g:ℝ)) ≤ massOut D w i x := by
  let G : ℝ := g
  let t := 24 / G
  let H := 5*((((g+1)/2 : ℕ)):ℝ)/8
  have hG : 240 ≤ G := by dsimp [G]; exact_mod_cast hsize
  have hG0 : 0 < G := by linarith
  have ht : 0 < t := by dsimp only [t]; positivity
  have ht' : t ≤ 1 := by dsimp [t]; rw [div_le_iff₀ hG0]; linarith
  have htG : t * G = 24 := div_mul_cancel₀ _ hG0.ne'
  have hH : 5*G/16 ≤ H := by
    have h : G ≤ 2 * ((((g+1)/2 : ℕ)):ℝ) := by
      dsimp [G]
      exact_mod_cast (show g ≤ 2*((g+1)/2) by omega)
    dsimp only [H]
    linarith
  have hk : 1 ≤ 5*G/8 := by linarith
  have hcost : 5*G/8 ≤ (2*(5*G/8)-1)*(1/2+t/24) := by linarith only [htG, ht']
  have h1 := @preliminary g (by omega)
  have h2 := @preliminary ((g+1)/2) (by omega)
  change (i:ℝ)*(1-t) ≤ _
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => simp [massOut_zero]
    | succ j =>
      cases Nat.eq_zero_or_pos j with
      | inl he =>
        subst j
        rw [mass_out_one]
        push_cast
        linarith only [hdeg x, ht]
      | inr hj =>
        rw [Nat.cast_add, Nat.cast_one]
        have hprev (k : ℕ) :
            ((j:ℝ)-(k:ℝ)) * (1-t) ≤ massOut D w (j-k) x := by
          have h : (j:ℝ) ≤ ((j-k:ℕ):ℝ) + (k:ℝ) := by
            exact_mod_cast (show j ≤ j-k+k by omega)
          exact (mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr h)
            (sub_nonneg.mpr ht')).trans (ih _ (by omega) (by omega))
        have ha := hprev 2
        have hb := hprev 1
        push_cast at ha hb
        have hj' : (j:ℝ) ≤ G/2 := by
          rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
          dsimp [G]
          exact_mod_cast (show j*2 ≤ g by omega)
        apply trial_step hG ht ht' htG hH hj' (Nat.cast_nonneg _) ha hb
          (ih j (by omega) (by omega)) (massOut_mono (fun v => (hw v).le) D x (Nat.le_succ j))
        intro hbad
        exact prefix_cut hg hw hdeg x hj h1 h2 hk (by linarith)
          (by linarith : 0 < 1/2+t/24) hcost hbad

end CH
