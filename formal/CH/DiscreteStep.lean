module

public import CH.Acyclic

/-!
Discrete transition when r < g. Either a final layer has fewer than g
vertices (hence loses nothing on trimming) or the surplus already pays
for the trimming cost. The small spare term 1/g is less than a vertex.
-/

@[expose] public section

namespace CH
open Finset
open scoped Classical

theorem cost_small {G : ℝ} (h : 480 ≤ G) :
    3/((G-132)/8)^2 ≤ (4/5)/G := by
  have hg : 0 < G := by linarith
  have hl : 9*G/100 ≤ (G-132)/8 := by linarith
  have hl0 : 0 < (G-132)/8 := by linarith
  rw [div_le_div_iff₀ (pow_pos hl0 _) hg]
  have h₁ := mul_self_le_mul_self (show 0 ≤ 9*G/100 by positivity) hl
  have h₂ := mul_le_mul_of_nonneg_left h hg.le
  linarith only [h₁,h₂,hg]

theorem cost_from_surplus {G v : ℝ} (h : 480 ≤ G) (hv : 1/G ≤ v) :
    (1+v)/(G-25) ≤ v+1/G-(v/8+3/((G-132)/8)^2) := by
  have hg : 0 < G := by linarith
  have hk : 0 < G-25 := by linarith
  have h1 : 1/(G-25) ≤ (17/16)/G := by
    rw [div_le_div_iff₀ hk hg]
    linarith only [h]
  have hv0 : 0 ≤ v := (div_nonneg (by norm_num) hg.le).trans hv
  have h2 : v/(G-25) ≤ v/100 := by
    rw [div_le_div_iff₀ hk (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left h hv0,hv0]
  rw [add_div]
  have h3 := cost_small h
  rw [div_eq_mul_inv (17/16:ℝ)] at h1
  rw [div_eq_mul_inv (4/5:ℝ)] at h3
  rw [div_eq_mul_inv (1:ℝ) G] at hv ⊢
  linarith only [h1,h2,h3,hv,hv0]

variable {V : Type} [Fintype V] {D : V → V → Prop} {g r : ℕ}

/-- The loss allowance for the whole final layer is smaller when the
excess above j full steps is small. -/
theorem discrete_peel (hg : GirthAtLeast D g) (hsize : 480 ≤ g)
    (hr : 0 < r) (hrg : r < g) (B : V → Prop) {v : ℝ} (hv : 0 ≤ v)
    (hb : mass (unitWeight r) B ≤ 1+v) :
    Peelable D (unitWeight r) B
      (v+1/(g:ℝ)-(v/8+3/(((g:ℝ)-132)/8)^2)) := by
  have hG : 480 ≤ (g:ℝ) := by exact_mod_cast hsize
  have hg0 : 0 < (g:ℝ) := by linarith
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast hr
  have hw (x : V) : 0 < unitWeight r x := div_pos zero_lt_one hr0
  by_cases h : (univ.filter B).card < g
  · have h' : 3/(((g:ℝ)-132)/8)^2 ≤ 1/(g:ℝ) :=
      (cost_small hG).trans (div_le_div_of_nonneg_right (by norm_num) hg0.le)
    intro Q hq hne
    obtain ⟨x,hx,hl⟩ := peelable_small hg (unitWeight r) B h Q hq hne
    exact ⟨x,hx,by linarith only [h', hv, hl]⟩
  · have hmul : (r:ℝ)+1 ≤ ((univ.filter B).card:ℝ) := by
      exact_mod_cast (show r+1 ≤ (univ.filter B).card by omega)
    have hsv : 1/(g:ℝ) ≤ v := by
      rw [unit_mass, div_le_iff₀ hr0] at hb
      rw [div_le_iff₀ hg0]
      have hr' : (r:ℝ) ≤ (g:ℝ) := by exact_mod_cast hrg.le
      linarith only [hmul, hb, mul_le_mul_of_nonneg_left hr' hv]
    have hk : 0 < (g:ℝ)-25 := by linarith
    intro Q hq hne
    obtain ⟨x,hx,hl⟩ := peelable_of_valid hg (@valid_25 g (by omega)) hk
      (unitWeight r) hw B Q hq hne
    exact ⟨x,hx,hl.trans ((div_le_div_of_nonneg_right hb hk.le).trans
      (cost_from_surplus hG hsv))⟩

theorem discrete_charge {L θ ε v a : ℝ} (hl : 8 ≤ L)
    (he : 0 < ε) (heq : ε * L = θ) (hv : 0 ≤ v) (ha : a ≤ 1+v) :
    max 0 (a-1+θ) / (v/8+ε) ≤ L := by
  rw [div_le_iff₀ (by linarith : 0 < v/8+ε)]
  apply max_le
  · exact mul_nonneg (by linarith) (by linarith)
  · linarith only [mul_nonneg (sub_nonneg.mpr hl) hv, heq, ha]

end CH
