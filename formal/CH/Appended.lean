module

public import CH.Chain
public import CH.Transition

/-!
A uniform estimate for an old set of mass at most g/32 followed by
fresh layers. No condition beyond the nested-set hypotheses is used.
-/
@[expose] public section

namespace CH
open Finset
open scoped Classical
variable {V : Type} [Fintype V] {D : V → V → Prop} {g : ℕ} {w : V → ℝ}
  {S : ℕ → V → Prop}

noncomputable def outerLoss (g : ℕ) : ℝ :=
  1/((g:ℝ)-25) + 3/((g:ℝ)/16)^2

theorem outerLoss_small (hsize : 480 ≤ g) : 0 < outerLoss g ∧ outerLoss g ≤ 1 := by
  have h : 480 ≤ (g:ℝ) := by exact_mod_cast hsize
  have hk : 0 < (g:ℝ)-25 := by linarith
  have hl : 0 < (g:ℝ)/16 := by linarith
  have h1 : 1/((g:ℝ)-25) ≤ 1/2 := by rw [div_le_iff₀ hk]; linarith only [h]
  have h2 : 3/((g:ℝ)/16)^2 ≤ 1/2 := by
    rw [div_le_iff₀ (pow_pos hl 2)]
    nlinarith only [h]
  unfold outerLoss
  exact ⟨by positivity, by linarith only [h1,h2]⟩

theorem Chain.second (h : Chain D w S) (hg : GirthAtLeast D g) (hsize : 480 ≤ g)
    (hw : ∀ v, 0 < w v) (hp : mass w (S 0) ≤ (g:ℝ)/32)
    (hfirst : mass w (S 0)+1 ≤ mass w (S 1)) :
    mass w (S 0) + 2 - 8/(g:ℝ) ≤ mass w (S 2) := by
  by_contra! hbad
  let G : ℝ := g
  have hG : 480 ≤ G := by dsimp [G]; exact_mod_cast hsize
  have hG0 : 0 < G := by linarith
  have hc : 0 < 1/2+1/G := by positivity
  have hc' : 1/2+1/G ≤ 1 := by
    have hh : 1/G ≤ 1/2 := by rw [div_le_iff₀ hG0]; linarith
    linarith
  have hd : 0 < 8/G := by positivity
  have hd1 : 8/G ≤ 1 := by rw [div_le_iff₀ hG0]; linarith
  have hdef : 8/G ≤ 1 - (mass w (S 2) - mass w (S 1)) := by
    dsimp [G]
    linarith only [hbad,hfirst]
  have hH := half_lower g
  have hcut := h.first_cut hg hw (@valid_25 g (by omega)) (@valid_25 ((g+1)/2) (by omega))
    (by change 1 ≤ G-25; linarith) (by dsimp only [G] at hG; linarith)
    hc hd hd1 (linear_cost hG) hdef
  have hz : mass w (S 1) < mass w (S 0)+2 := by
    dsimp only [G] at hd
    linarith only [hbad, hd, h.mass_le hw (show 1 ≤ 2 by decide)]
  have htop : (mass w (S 1)-mass w (S 0))/(8/G) ≤ G/4 := by
    rw [div_le_iff₀ hd]
    linarith only [div_mul_cancel₀ (8:ℝ) hG0.ne',hz]
  have hbase := mul_le_mul_of_nonneg_right hc' (mass_nonneg (fun v => (hw v).le) (S 1))
  dsimp only [G] at *
  linarith only [hG, hp, hH, hz, htop, hbase, hcut]

theorem Chain.growth (h : Chain D w S) (hg : GirthAtLeast D g) (hsize : 480 ≤ g)
    (hw : ∀ v, 0 < w v) (hp : mass w (S 0) ≤ (g:ℝ)/32)
    (hfirst : mass w (S 0)+1 ≤ mass w (S 1)) (i : ℕ) (hi : i ≤ g/2) :
    mass w (S 0) + (i:ℝ)*(1-outerLoss g) - 8/(g:ℝ) ≤ mass w (S i) := by
  let G : ℝ := g
  let H := ((((g+1)/2 : ℕ)):ℝ)-25
  let c := 1/2+1/G
  let p := mass w (S 0)
  let t := outerLoss g
  let b := fun j => mass w (S j)
  let β := fun j : ℕ => p + (j:ℝ)*(1-t)-8/G
  change β i ≤ b i
  change p ≤ G/32 at hp
  have hG : 480 ≤ G := by dsimp [G]; exact_mod_cast hsize
  have hG0 : 0 < G := by linarith
  have hH : G/2-25 ≤ H := half_lower g
  have hc : 0 < c := by dsimp [c]; positivity
  have hc' : c ≤ 33/64 := by
    have hh : 1/G ≤ 1/64 := by rw [div_le_iff₀ hG0]; linarith
    dsimp [c]
    linarith
  have hd : 0 < 8/G := by positivity
  have ht : 0 < t := (outerLoss_small hsize).1
  have ht' : t ≤ 1 := (outerLoss_small hsize).2
  have hl : 3 ≤ G/16 := by linarith
  obtain ⟨hθ, hθ', hθl, he, hel⟩ := theta_id hl
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero =>
      change p + ((0:ℕ):ℝ)*(1-t) - 8/G ≤ p
      push_cast
      linarith
    | succ j =>
      by_cases hz : j = 0
      · subst j
        change p + ((1:ℕ):ℝ)*(1-t) - 8/G ≤ mass w (S 1)
        push_cast
        change p+1 ≤ _ at hfirst
        linarith only [ht, hd, hfirst]
      by_cases ho : j = 1
      · subst j
        change p + ((2:ℕ):ℝ)*(1-t) - 8/G ≤ mass w (S 2)
        push_cast
        have h2 : p+2-8/G ≤ mass w (S 2) := h.second hg hsize hw hp hfirst
        linarith only [ht, h2]
      have hj : 2 ≤ j := by omega
      have hprev (k : ℕ) : β j - (k:ℝ) ≤ b (j-k) := by
        apply le_trans _ (ih (j-k) (by omega) (by omega))
        have h' : (j:ℝ) ≤ ((j-k:ℕ):ℝ) + (k:ℝ) := by
          exact_mod_cast (show j ≤ j-k+k by omega)
        dsimp only [β]
        linarith only [mul_le_mul_of_nonneg_right h' (sub_nonneg.mpr ht'),
          mul_nonneg (Nat.cast_nonneg (α := ℝ) k) ht.le]
      have ha := hprev 2
      have hb := hprev 1
      have hq := hprev 3
      push_cast at ha hb hq
      have hroom (hv : b j < β j + 1) : c*b j + (b j-b (j-3)+p) + 2*(G/16) < H := by
        have hj' : (j:ℝ) ≤ G/2 := half_radius (by omega : j ≤ g/2)
        have hβ : β j ≤ p+G/2 := by
          dsimp only [β]
          linarith only [hj',hd,mul_nonneg (Nat.cast_nonneg (α := ℝ) j) ht.le]
        have hb0 : 0 ≤ b j := mass_nonneg (fun v => (hw v).le) _
        have hbase := mul_le_mul_of_nonneg_right hc' hb0
        linarith only [hbase, hG, hp, hH, hv, hq, hβ]
      have hh : β (j+1) = β j + 1 - t := by
        dsimp only [β]
        push_cast
        ring
      rw [hh]
      apply trial_transition hl (show 2 ≤ G-25 by linarith) ht rfl hθ hθl he hel
        ha hb (ih j (by omega) (by omega)) (h.mass_le hw (Nat.le_succ j)) hroom
      intro ρ hr hδ
      exact h.later_cut hg hw hj (@valid_25 g (by omega)) (@valid_25 ((g+1)/2) (by omega))
        (by change 1 ≤ G-25; linarith) (by linarith) hc hθ hθ' hr
        (linear_cost hG) hδ

end CH
