module

public import CH.SharpStep

/-!
Sharper explicit growth at every root, obtained without numerical tables
or a fixed point theorem. Iteration at half girth uses valid_25.
-/

@[expose] public section

namespace CH
open Finset
open scoped Classical

variable {V : Type} [Fintype V] {D : V → V → Prop} {g : ℕ} {w : V → ℝ}

theorem sharp_growth (hg : GirthAtLeast D g) (hsize : 480 ≤ g)
    (hw : ∀ v, 0 < w v) (hdeg : ∀ y, 1 ≤ mass w (D y)) (x : V)
    (i : ℕ) (hi : i ≤ g/2) :
    (i:ℝ)*(1-loss g) ≤ massOut D w i x := by
  let G : ℝ := g
  let K := G-25
  let H := ((((g+1)/2 : ℕ)):ℝ)-25
  let L := (G-132)/8
  let θ := 3/L
  let ε := 3/L^2
  have hG : 480 ≤ G := by dsimp [G]; exact_mod_cast hsize
  have hG0 : 0 < G := by linarith
  have hk : 2 ≤ K := by dsimp [K]; linarith
  have hk' : 1 ≤ K := by linarith
  have hL : 3 ≤ L := by dsimp [L]; linarith
  have hl : 0 < L := by linarith
  have ht : 0 < θ := div_pos (by norm_num) hl
  have ht1 : θ ≤ 1 := by dsimp only [θ]; rw [div_le_iff₀ hl]; linarith
  have htL : θ * L = 3 := div_mul_cancel₀ _ hl.ne'
  have he : 0 < ε := div_pos (by norm_num) (pow_pos hl _)
  have heL : ε * L = θ := by
    dsimp only [ε, θ]
    apply mul_right_cancel₀ hl.ne'
    rw [sq, mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hl.ne' hl.ne'), div_mul_cancel₀ _ hl.ne']
  have hH : G/2-25 ≤ H := by
    have h : G ≤ 2*((((g+1)/2 : ℕ)):ℝ) := by
      dsimp only [G]
      exact_mod_cast (show g ≤ 2*((g+1)/2) by omega)
    dsimp only [H]
    linarith
  have hc : 0 < 1/2 + 1/G := by positivity
  have hcost : K ≤ (2*K-1)*(1/2+1/G) := by
    have h : 1/G ≤ 1/102 := by rw [div_le_iff₀ hG0]; linarith
    dsimp only [K]
    linarith only [div_mul_cancel₀ (1:ℝ) hG0.ne', h]
  have h1 := @valid_25 g (by omega)
  have h2 := @valid_25 ((g+1)/2) (by omega)
  obtain ⟨ht₀, ht₁⟩ := small_loss hsize
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => simp [massOut_zero]
    | succ j =>
      by_cases hz : j = 0
      · subst j
        rw [mass_out_one]
        push_cast
        linarith only [ht₀, hdeg x]
      by_cases ho : j = 1
      · subst j
        have hb := second_ball hg hw hdeg x hk' h1
        have ht' : loss g = 1/K+ε := rfl
        have hkp : 0 < 1/K := div_pos (by norm_num) (by linarith)
        change ((2:ℕ):ℝ)*(1-loss g) ≤ massOut D w 2 x
        push_cast
        linarith only [hb, hkp, ht', he]
      have hj : 2 ≤ j := by omega
      rw [Nat.cast_add, Nat.cast_one]
      have hprev (k : ℕ) :
          ((j:ℝ)-(k:ℝ))*(1-loss g) ≤ massOut D w (j-k) x := by
        have h : (j:ℝ) ≤ ((j-k:ℕ):ℝ) + (k:ℝ) := by
          exact_mod_cast (show j ≤ j-k+k by omega)
        exact (mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr h)
          (sub_nonneg.mpr ht₁)).trans (ih _ (by omega) (by omega))
      have ha := hprev 3
      have hb := hprev 2
      have hd := hprev 1
      push_cast at ha hb hd
      have hj' : (j:ℝ) ≤ G/2 := by
        dsimp only [G]
        rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
        exact_mod_cast (show j*2 ≤ g by omega)
      apply sharp_step hG (show L = (G-132)/8 from rfl) hk ht₀ rfl ht htL he heL
        hH hj' (Nat.cast_nonneg _) ha hb hd (ih j (by omega) (by omega))
        (massOut_mono (fun v => (hw v).le) D x (Nat.le_succ j))
      intro ρ hr hδ
      exact trimmed_prefix hg hw hdeg x hj h1 h2 hk' (by linarith) hc ht ht1 hr hcost hδ

end CH
