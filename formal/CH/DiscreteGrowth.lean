module

public import CH.DiscreteStep

/-!
For r < g and g ≥ 480 all positive balls have at least ir vertices
through radius floor(g/2). The proof works without regularity.
-/
@[expose] public section

namespace CH
open Finset
open scoped Classical
variable {V : Type} [Fintype V] {D : V → V → Prop} {g r : ℕ}

theorem discrete_growth (hg : GirthAtLeast D g) (hsize : 480 ≤ g)
    (hr : 0 < r) (hrg : r < g) (hdeg : ∀ v, r ≤ (univ.filter (D v)).card)
    (x : V) (i : ℕ) (hi : i ≤ g/2) :
    (i:ℝ) ≤ massOut D (unitWeight r) i x := by
  let w : V → ℝ := unitWeight r
  let b := fun j => massOut D w j x
  let G : ℝ := g
  let H := ((((g+1)/2 : ℕ)):ℝ)-25
  let L := (G-132)/8
  let θ := 3/L
  let ε := 3/L^2
  have hG : 480 ≤ G := by dsimp only [G]; exact_mod_cast hsize
  have hG0 : 0 < G := by linarith
  have hH : G/2-25 ≤ H := half_lower g
  have hc : 0 < 1/2+1/G := by positivity
  have hl : 8 ≤ L := by dsimp [L]; linarith
  obtain ⟨hθ, hθ', hθl, he, hel⟩ := theta_id (show 3 ≤ L by linarith)
  have hw (y : V) : 0 < w y := div_pos zero_lt_one (by exact_mod_cast hr)
  have hw0 := fun v => (hw v).le
  have hd := unit_degree hr hdeg
  change (i:ℝ) ≤ b i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => simp [b,massOut_zero]
    | succ j =>
      by_cases hz : j = 0
      · subst j
        change ((1:ℕ):ℝ) ≤ massOut D w 1 x
        rw [mass_out_one, Nat.cast_one]
        exact hd x
      have hj : 1 ≤ j := by omega
      have hx := ih j (by omega) (by omega)
      let v := b j - (j:ℝ)
      have hv : 0 ≤ v := sub_nonneg.mpr hx
      have hprev (k : ℕ) : (j:ℝ)-(k:ℝ) ≤ b (j-k) := by
        have hh : (j:ℝ) ≤ ((j-k:ℕ):ℝ)+(k:ℝ) := by
          exact_mod_cast (show j ≤ j-k+k by omega)
        exact (sub_le_iff_le_add.mpr hh).trans (ih _ (by omega) (by omega))
      have ha := hprev 2
      have hb := hprev 1
      have hq := hprev 3
      push_cast at ha hb hq
      let B := fun z => Short D j x z ∧ ¬ Short D (j-1) x z
      have hmass : mass w B = b j - b (j-1) :=
        mass_diff w _ _ fun _ h => h.mono (Nat.sub_le _ _)
      have hb' : b j-b (j-1) ≤ 1+v := by dsimp [v]; linarith only [hb]
      have hpq := discrete_peel hg hsize hr hrg B hv (hmass.trans_le hb')
      apply exact_rounding hr hrg
      by_contra! hbad
      change b (j+1) < ((j+1:ℕ):ℝ)-1/G at hbad
      push_cast at hbad
      have hδ : v+1/G < 1-(b (j+1)-b j) := by dsimp [v]; linarith only [hbad]
      have hv1 : v < 1 := by
        have hmono : b j ≤ b (j+1) := massOut_mono hw0 D x (Nat.le_succ j)
        linarith only [hmono,hδ,show 0 < 1/G by positivity]
      have hrho : 0 < v/8+ε := add_pos_of_nonneg_of_pos (by linarith) he
      by_cases hj1 : j = 1
      · have hB : ∀ z, Short D j x z → B z := by
          intro z h
          refine ⟨h,?_⟩
          rintro ⟨k,hk,hkj,_⟩
          omega
        have hne := positive_ball_exists w (hd x) hj
        obtain ⟨y,hy,hsmall⟩ := hpq (Short D j x) hB hne
        have hrow := short_row hy hw0
        change mass w (D y)+b j ≤ b (j+1)+mass w (fun z => Short D j x z ∧ D y z) at hrow
        change mass w (fun z => Short D j x z ∧ D y z) ≤ v+1/G-(v/8+ε) at hsmall
        have hdy : 1 ≤ mass w (D y) := hd y
        linarith only [hrow,hsmall,hdy,hδ,hrho]
      have hj2 : 2 ≤ j := by omega
      have hcut := trimmed_prefix_local hg hw hd x hj2 (@valid_25 g (by omega))
        (@valid_25 ((g+1)/2) (by omega)) (by change 1 ≤ G-25; linarith)
        (by linarith) hc hθ hθ' hrho (linear_cost hG) hpq
        (by change v/8+ε + (v+1/G-(v/8+ε)) ≤ 1-(b (j+1)-b j); linarith only [hδ])
      change H ≤ (1/2+1/G)*b j + (b j-b (j-3)) + (b j-b (j-2))/θ +
        max 0 (b j-b (j-1)-1+θ)/(v/8+ε) at hcut
      have htop := discrete_charge hl he hel hv hb'
      have hpen : (b j-b (j-2))/θ ≤ L := by
        rw [div_le_iff₀ hθ]
        dsimp only [v] at hv1
        exact show b j-b (j-2) ≤ L*θ from by
          have hθl' : θ*L=3 := hθl
          linarith only [ha,hv1,hθl']
      have hx' : b j ≤ G/2+1 := by
        have hj' : (j:ℝ) ≤ G/2 := half_radius (by omega : j ≤ g/2)
        dsimp [v] at hv1
        linarith only [hv1,hj']
      have hbase := half_charge hG hx'
      have ht : max 0 (b j-b (j-1)-1+θ)/(v/8+ε) ≤ L := htop
      have hl' : L = (G-132)/8 := rfl
      dsimp only [v] at hv1
      linarith only [hcut,hbase,hq,hv1,hpen,ht,hl',hH]

theorem exact_ball_count (hg : GirthAtLeast D g) (hsize : 480 ≤ g)
    (hr : 0 < r) (hrg : r < g) (hdeg : ∀ v, r ≤ (univ.filter (D v)).card)
    (x : V) (i : ℕ) (hi : i ≤ g/2) :
    i*r ≤ (univ.filter (Short D i x)).card := by
  have h := discrete_growth hg hsize hr hrg hdeg x i hi
  rw [unit_ball, le_div_iff₀ (by exact_mod_cast hr : 0 < (r:ℝ))] at h
  exact_mod_cast h

end CH
