module

public import CH.Count

/-!
Propagate the cumulative lower bound and specialize it when the total
mass of high-growth vertices is small.
-/
@[expose] public section

namespace CH
open Finset
open scoped Classical
variable {V : Type} [Fintype V] {D : V → V → Prop} {g : ℕ} {w : V → ℝ}

theorem adaptive_growth (hg : GirthAtLeast D g) (hsize : 10000000 ≤ g)
    (hw : ∀ v, 0 < w v) (hdeg : ∀ v, 1 ≤ mass w (D v)) (x : V)
    (i : ℕ) (hi : i ≤ g/2) :
    trial D w g x i ≤ massOut D w i x := by
  have hsize' : 480 ≤ g := by omega
  let G : ℝ := g
  let H := ((((g+1)/2 : ℕ)):ℝ)-25
  let L := (G-132)/8
  let b := fun j => massOut D w j x
  let β := trial D w g x
  have hG : 480 ≤ G := by dsimp [G]; exact_mod_cast hsize'
  have hG0 : 0 < G := by linarith
  have hH : G/2-25 ≤ H := half_lower g
  have hc : 0 < 1/2+1/G := by positivity
  have hl : 3 ≤ L := by dsimp [L]; linarith
  obtain ⟨hθ, hθ', hθl, he, hel⟩ := theta_id hl
  change β i ≤ b i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hi' : i ≤ 2
    · exact (add_le_of_nonpos_right (credit_initial D hw g x hi')).trans
        (sharp_growth hg hsize' hw hdeg x i hi)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have hj : 2 ≤ j := by omega
    have hprev (k : ℕ) : β j - (k:ℝ) ≤ b (j-k) :=
      (trial_prev D hw hsize' x j k).trans (ih (j-k) (by omega) (by omega))
    have hjprev := ih j (by omega) (by omega)
    by_cases hgain : β j + 1-loss g < β (j+1)
    · exact large_increment hg hsize hw hdeg x hj hjprev hgain
    apply (le_of_not_gt hgain).trans
    have ha := hprev 2
    have hb := hprev 1
    have hq := hprev 3
    push_cast at ha hb hq
    have hroom (hv : b j < β j + 1) :
        (1/2+1/G)*b j + (b j-b (j-3)) + 2*L < H := by
      have hβ : β j ≤ G/2 :=
        (trial_le D hw hsize' x j).trans (half_radius (by omega : j ≤ g/2))
      have hbase := half_charge hG (by linarith only [hv,hβ] : b j ≤ G/2+1)
      dsimp only [L]
      linarith only [hbase, hH, hv, hq]
    apply trial_transition hl (show 2 ≤ G-25 by linarith) (small_loss hsize').1 rfl
      hθ hθl he hel ha hb hjprev (massOut_mono (fun v => (hw v).le) D x (Nat.le_succ j)) hroom
    intro ρ hr hδ
    exact trimmed_prefix hg hw hdeg x hj (@valid_25 g (by omega))
      (@valid_25 ((g+1)/2) (by omega)) (by change 1 ≤ G-25; linarith)
      (by linarith) hc hθ hθ' hr (linear_cost hG) hδ

theorem gain_if_few (hg : GirthAtLeast D g) (hsize : 10000000 ≤ g)
    (hw : ∀ v, 0 < w v) (hdeg : ∀ v, 1 ≤ mass w (D v))
    (hfew : mass w (High D w g) ≤ (g:ℝ)/1600) (x : V) :
    ((g/2:ℕ):ℝ)*(1-loss g)+1/12800 ≤ massOut D w (g/2) x := by
  apply le_trans _ (adaptive_growth hg hsize hw hdeg x (g/2) le_rfl)
  unfold trial
  apply add_le_add le_rfl
  have hG : 10000000 ≤ (g:ℝ) := by exact_mod_cast hsize
  have hquota : (g:ℝ) ≤ 40 * quota g (g/2) + 40 := by
    unfold quota
    exact_mod_cast (show g ≤ 40*min (g/2-2) (g/40) + 40 by omega)
  have hseen := (seenHigh_bounds D hw g x (g/2-1)).2.trans hfew
  unfold credit
  rw [le_div_iff₀ (by linarith : 0 < 2*(g:ℝ))]
  linarith only [hG, hquota, hseen]

end CH
