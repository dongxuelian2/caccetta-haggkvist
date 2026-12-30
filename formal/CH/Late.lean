module

public import CH.Event

/-!
Averaging over all roots forces a late event. An early charge
is offset by the internal growth at vertices that received it.
-/
@[expose] public section

namespace CH.Reverse
open Finset
open scoped Classical

open Front
variable {V : Type} [Fintype V] {D : V → V → Prop} {F : ℕ → V → Prop}
  {g r j i : ℕ} {x : V}

theorem Hyp.ball (h : Hyp D g r) (x : V) : Front D 2 (fun i => Short D i x) :=
  ball_front D (fun y => le_trans (by have := h.large; have := h.lower; omega) (h.deg y)) x

theorem Hyp.first (h : Hyp D g r) (x : V) : r ≤ cnt (Short D 1 x) := by
  rw [show Short D 1 x = D x from funext fun y => propext (short_one _ _ _)]
  exact h.deg x

theorem Hyp.bonus (h : Hyp D g r) (hn : NoLate D g r)
    (hi : (g-1)/2 ≤ i) (hi' : i ≤ g/2) (hx : Good D g r x) :
    i*r + (i-late g) ≤ cnt (Short D i x) := by
  obtain ⟨S,Z,t,hx,hs,hd⟩ := hx
  let U := fun z => D x z ∧ ¬ S z
  have hu (z) (hz : U z) : Z z := (t.stay x hx z hz.1).resolve_left hz.2
  have hr : r ≤ rowCnt D S x + cnt U :=
    (h.deg x).trans (row_cover (fun z e => or_iff_not_imp_left.mpr (fun hn' => ⟨e,hn'⟩)))
  have hl := h.large
  have hlo := h.lower
  have hhi := h.upper
  have hp : 0 < cnt U := by omega
  have he := h.early (seed_front D hp) hn (rowCnt D S x)
    (by rw [seed_one]; omega) (show i ≤ g/2+1 by omega)
  have hh := internal_gain h.girth (t.inside h) hx (i := i) (by omega) (by omega)
  have hc : cnt (fun y => S y ∧ Short D i x y) + cnt (seed D U i) ≤ cnt (Short D i x) := by
    apply cnt_disjoint_le (fun _ hy => hy.2) (fun _ hy => seed_sub (fun _ hv => hv.1) hy)
    intro y hy
    exact (t.hit h (by omega) hy.1).avoid h.girth (by unfold back; omega)
      (fun _ ha z hz => t.send h ha (hu z hz))
  unfold late at *
  omega

theorem Hyp.incoming (h : Hyp D g r) (hN : Fintype.card V ≤ (g-1)*r)
    (hi : (g-1)/2 ≤ i) (x : V) :
    cnt (fun y => Short D (late g) y x) ≤ (i-late g)*g := by
  have hl := h.large
  have hlo := h.lower
  have hhi := h.upper
  let j := g-1-late g
  have hj : j + late g = g-1 := by unfold j late; omega
  have h1 := count_pair h.girth (show j + late g < g by omega) x
  have h2 := h.grow (h.ball x) ((Nat.sub_le _ _).trans (h.first x))
    (show j ≤ span g by unfold j late span back; omega)
  change j*(r-1) ≤ cnt (Short D j x) at h2
  have he : j*(r-1) + j + late g*r = (g-1)*r := by
    rw [show j*(r-1) + j = j*r by
      conv_lhs => rhs; rw [← Nat.mul_one j]
      rw [← Nat.mul_add,Nat.sub_add_cancel (by omega : 1 ≤ r)]]
    rw [← Nat.add_mul,hj]
  have hm := Nat.mul_le_mul_left (late g) hhi
  have ht := Nat.mul_le_mul_right g (show 6*late g + 5 ≤ 5*(i-late g) by unfold late; omega)
  have hu : 5*(late g*r) ≤ 6*(late g*g) := by
    rw [Nat.mul_left_comm,Nat.mul_left_comm 6]
    exact hm
  rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc] at ht
  omega

theorem Hyp.mean (h : Hyp D g r) (hN : Fintype.card V ≤ (g-1)*r)
    (hn : NoLate D g r) (hi : (g-1)/2 ≤ i) (hi' : i ≤ g/2) :
    Fintype.card V * (i*r) ≤ ∑ x, cnt (Short D i x) := by
  let P := fun (x y : V) => Short D (late g) x y ∧ Good D g r y
  let a := fun x : V => if Good D g r x then i-late g else 0
  have hl := h.large
  have hrow (x : V) : i*r*g + a x*g ≤ cnt (Short D i x)*g + cnt (P x) := by
    have hh : i*r + a x ≤ cnt (Short D i x) + cnt (P x) / g := by
      by_cases hx : Good D g r x
      · rw [show a x = i-late g by simp [a,hx]]
        exact (h.bonus hn hi hi' hx).trans (Nat.le_add_right _ _)
      rw [show a x = 0 by simp [a,hx],Nat.add_zero]
      exact h.charge (h.ball x) hn (h.first x) (by omega)
    have hm := Nat.mul_le_mul_right g hh
    rw [Nat.add_mul,Nat.add_mul] at hm
    exact hm.trans (Nat.add_le_add_left (Nat.div_mul_le_self _ _) _)
  have hcol (y : V) : cnt (fun x => P x y) ≤ a y*g := by
    by_cases hy : Good D g r y
    · simp only [a,ite_eq_left hy]
      exact (cnt_mono (fun _ hx => hx.1)).trans (h.incoming hN hi y)
    · rw [cnt_empty (P := fun x => P x y) (fun _ hx => hy hx.2)]
      exact Nat.zero_le _
  have hr := sum_le_sum (s := univ) fun x _ => hrow x
  have hc := sum_le_sum (s := univ) fun y _ => hcol y
  rw [sum_add_distrib,sum_add_distrib,count_pairs P,sum_const,card_univ,smul_eq_mul,
    ← sum_mul, ← sum_mul, ← Nat.mul_assoc] at hr
  rw [← sum_mul] at hc
  apply le_of_mul_le_mul_right _ (show 0 < g by omega)
  omega

theorem Hyp.late_event [Nonempty V] (h : Hyp D g r) (hN : Fintype.card V ≤ (g-1)*r) :
    ∃ F j, Front D 2 F ∧ late g ≤ j ∧ j ≤ g/2 ∧ Event F r j := by
  by_contra! hbad
  have hn : NoLate D g r := by
    intro F f j _ hj he
    by_contra! hh
    exact hbad F j f hh hj he
  have hl := h.large
  have hm := h.mean hN hn (i := (g-1)/2) le_rfl (by omega)
  have ht := h.mean hN hn (i := g/2) (by omega) le_rfl
  exact (not_lt_of_ge hN) (combined_mean h.girth (by omega) (by omega) hm ht)

end CH.Reverse
