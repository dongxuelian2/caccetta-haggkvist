module

public import CH.Reward

/-!
A general allowance argument for an untrimmed list. Before the
interior region, a failure pays for itself by producing a full layer's
worth of marked points measured in units of g.
-/
@[expose] public section

namespace CH.Wide
open Finset
open scoped Classical
open Front Reverse

variable {V : Type} [Fintype V] {D R : V → V → Prop} {F : ℕ → V → Prop}
  {m g r d i j k a u b t p : ℕ} {S P Q X : V → Prop}
variable {n v l h e s : ℕ} {Y Z A B : V → Prop} {x y : V}

theorem simple_trial (f : Front D 2 F) (E : ℕ → ℕ)
    (hm : Monotone E) (h1 : r ≤ cnt (F 1))
    (hs : ∀ j v, 1 ≤ j → j < i → cnt (F j) ≤ (j+1)*r →
      (∀ k, cnt (tailSet F j k) ≤ k*r+v) →
      cnt (layer F (j+1))+v+E (j+1) < r + E j → False) :
    i*r ≤ cnt (F i)+E i := by
  suffices ∀ j ≤ i, j*r ≤ cnt (F j)+E j from this i le_rfl
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hi
    by_cases h : j ≤ 1
    · rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> simp only [zero_mul,one_mul] <;> omega
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    change j = k+1 at hk
    subst j
    by_contra! hbad
    have h0 := ih k (by omega) (by omega)
    let v := cnt (F k)+E k-k*r
    have he : v + k*r = cnt (F k)+E k := Nat.sub_add_cancel h0
    have hh := hm (show k ≤ k+1 by omega)
    have hn := size_next f k
    rw [Nat.succ_mul k r] at hbad
    apply hs k v (by omega) (by omega) (by rw [Nat.succ_mul k r]; omega) _ (by omega)
    intro a
    have hp := ih (k-a) (by omega) (by omega)
    have ht := f.size_tail k a
    have := hm (Nat.sub_le k a)
    rw [Nat.sub_mul] at hp
    omega

theorem front_charge (c : Setting D m g r) (f : Front D 2 F)
    (safe : Safe D m g r r) (hj : 1 ≤ j) (hj' : j < g/2)
    (hs : cnt (F j) ≤ (j+1)*r) (ht : ∀ k, cnt (tailSet F j k) ≤ k*r+v)
    (hb : cnt (layer F (j+1))+v < r) (h1 : r ≤ cnt (F 1)) :
    j ≤ initLen m ∧ r ≤ cnt (layer F (j+1)) + cost m ∧
      g ≤ cnt (fun z => layer F j z ∧ flagged D m r z) := by
  have q := c.ordinary f
  have hg := c.toScale.large
  have htime := c.toScale.times
  have hl : j ≤ initLen m := by
    by_contra! hh
    exact q.no_fail c safe (by unfold initLen at hh; omega) (place hs (by omega))
      (fun k _ => ht k) le_rfl hb
  have w := c.toScale.early
  have hp := place hs (show j+1 + g/4 ≤ g by omega)
  have h2 := q.step_cost c w hj (Or.inr rfl) hp (by have := ht 2; omega)
  refine ⟨hl,h2,pay_layer c q (Or.inr rfl) ?_ (by omega)⟩
  have hroom : RoomAt F j g r (g/4) :=
    ⟨hj,hp,by have := ht 3; omega,by
      have := ht 1
      have := w.spare
      unfold layer
      omega⟩
  apply q.block c w hroom (Or.inr rfl)
  by_cases hh : j = 1
  · subst j
    have hf := size_next f 0
    have he := cnt_empty f.zero
    norm_num at hf
    omega
  have ht' : cnt (tailSet F (j-1) 2) ≤ 4*r := by
    have hsub (x) (hx : tailSet F (j-1) 2 x) : tailSet F j 3 x :=
      ⟨f.incl (by omega) hx.1, fun h => hx.2 (f.incl (by omega) h)⟩
    have := ht 3
    exact (cnt_mono hsub).trans (by omega)
  have := q.step_cost c w (show 1 ≤ j-1 by omega) (Or.inr rfl)
    ((Nat.add_le_add_right (f.cnt_le (Nat.sub_le j 1)) _).trans hp) ht'
  rwa [Nat.sub_add_cancel hj] at this

noncomputable def charge (D : V → V → Prop) (F : ℕ → V → Prop) (m r j : ℕ) :=
  cnt (fun z => F j z ∧ flagged D m r z)

theorem charged (c : Setting D m g r) (f : Front D 2 F)
    (safe : Safe D m g r r) (h1 : r ≤ cnt (F 1)) (hi : i ≤ g/2) :
    i*r ≤ cnt (F i)+charge D F m r (initLen m)*cost m/g := by
  let E := fun j => charge D F m r (min (j-1) (initLen m))*cost m/g
  have hc : Monotone (charge D F m r) := by
    intro a b h
    exact cnt_mono fun _ e => ⟨f.incl h e.1,e.2⟩
  have hm : Monotone E := fun i j h => Nat.div_le_div_right
    (Nat.mul_le_mul_right _ (hc (by omega : min (i-1) (initLen m) ≤ min (j-1) (initLen m))))
  apply le_trans _ (Nat.add_le_add_left (Nat.div_le_div_right
    (Nat.mul_le_mul_right (cost m) (hc (min_le_right (i-1) (initLen m))))) _)
  apply simple_trial f E hm h1
  intro j v hj hj' hs ht hb
  have := hm (show j ≤ j+1 by omega)
  obtain ⟨hl,hu,hy⟩ := front_charge c f safe hj (by omega) hs ht (by omega) h1
  have hadd : charge D F m r (j-1) + cnt (fun z => layer F j z ∧ flagged D m r z)
      ≤ charge D F m r j :=
    cnt_disjoint_le (fun _ h => ⟨f.incl (Nat.sub_le _ _) h.1,h.2⟩)
      (fun _ h => ⟨h.1.1,h.2⟩) (fun _ h e => e.1.2 h.1)
  have hhh := Nat.mul_le_mul_right (cost m)
    (show charge D F m r (j-1) + g ≤ charge D F m r j by omega)
  rw [add_mul] at hhh
  have hle := Nat.div_le_div_right (c := g) hhh
  rw [Nat.add_mul_div_left _ _ (show 0 < g by have := c.toScale.large; omega)] at hle
  unfold E at hb
  rw [Nat.add_sub_cancel,min_eq_left hl,min_eq_left (show j-1 ≤ initLen m by omega)] at hb
  omega

end CH.Wide
