module

public import CH.Seed

/-!
Every unit lost in a trial lower bound is associated with
a preceding layer containing at least g useful vertices.
-/
@[expose] public section

namespace CH.Reverse
open Finset
open scoped Classical

open Front
variable {V : Type} [Fintype V] {D : V → V → Prop} {F : ℕ → V → Prop}
  {g r j a i : ℕ}

/-- A prefix with all suffixes small and one missing vertex at the next step. -/
structure Event (F : ℕ → V → Prop) (r j : ℕ) : Prop where
  tail : ∀ k, cnt (tailSet F j k) ≤ k*r
  next : cnt (layer F (j+1)) + 1 = r

def Good (D : V → V → Prop) (g r : ℕ) (x : V) :=
  ∃ S Z : V → Prop, Trap D r S Z ∧ S x ∧ cnt S ≤ r ∧ rowCnt D S x + g ≤ cnt S + 1

def NoLate (D : V → V → Prop) (g r : ℕ) :=
  ∀ F, Front D 2 F → ∀ j, 1 ≤ j → j ≤ g/2 → Event F r j → j < late g

theorem Event.size (ev : Event F r j) (f : Front D 2 F) :
    cnt (F j) ≤ j*r := by
  have ht := f.size_tail j j
  rw [Nat.sub_self,cnt_empty f.zero] at ht
  have := ev.tail j
  omega

theorem Event.good (ev : Event F r j) (h : Hyp D g r) (f : Front D 2 F)
    (hj : 1 ≤ j) (hi : j ≤ g/2) :
    g ≤ cnt (fun y => layer F j y ∧ Good D g r y) := by
  have hT : cnt (layer F j) ≤ r := by simpa using ev.tail 1
  have ht := ev.size f
  have hl := h.large
  obtain ⟨S,hs⟩ := h.piece f (j := j) ⟨hj,by omega,by rw [Nat.add_mul]; omega,
    by omega,by have := ev.tail 3; omega⟩
  have t := hs.trap f ev.next
  apply (many_short_rows h.girth (by omega) hs.ne (t.inside h)).trans
  exact cnt_mono fun x hx => ⟨hs.sub x hx.1,S,_,t,hx.1,(cnt_mono hs.sub).trans hT,hx.2⟩

theorem Hyp.forced (h : Hyp D g r) (f : Front D 2 F)
    (hj : 1 ≤ j) (hi : j ≤ g/2) (ha : a ≤ j*r) (hb : a ≤ cnt (F j))
    (hp : ∀ k, a ≤ cnt (F (j-k)) + k*r) (hbad : cnt (F (j+1)) < a+r) :
    cnt (F (j+1))+1 = a+r ∧ Event F r j := by
  let v := cnt (F j) - a
  have he : cnt (F j) = a + v := by unfold v; omega
  have hs := size_next f j
  have hl := h.large
  have hr := h.lower
  have hu := h.upper
  have ht (k) : cnt (tailSet F j k) ≤ k*r + v := by
    have := f.size_tail j k
    have := hp k
    omega
  have hh (b e : ℕ) (he1 : e ≤ 1) (hbe : b+e=v) :
      r ≤ cnt (layer F (j+1)) + b + 1 := by
    apply h.forward (e := e) f hj (by unfold Room; omega)
    · rw [Nat.add_mul]; omega
    · have := ht 3; omega
    · have := ht 2; omega
    · have := ht 1; unfold layer; omega
  have hm := hh v 0 (by decide) (by omega)
  have hv : v = 0 := by
    by_contra! hn
    have := hh (v-1) 1 le_rfl (by omega)
    omega
  exact ⟨by omega,fun k => by have := ht k; omega,by omega⟩

theorem Hyp.allowance (h : Hyp D g r) (f : Front D 2 F)
    (e : ℕ → ℕ) (he : Monotone e) (hfirst : r ≤ cnt (F 1) + e 1)
    (hpay : ∀ j, 1 ≤ j → j ≤ g/2 → Event F r j → e j + 1 ≤ e (j+1))
    (hi : i ≤ g/2+1) : i*r ≤ cnt (F i) + e i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => simp
    | succ j =>
      by_cases hz : j = 0
      · simpa [hz] using hfirst
      have hj : 1 ≤ j := by omega
      have hm : e j ≤ e (j+1) := he (by omega)
      have hh := ih j (by omega) (by omega)
      rw [Nat.succ_mul]
      by_contra! hbad
      let a := j*r - e j
      have ha : a ≤ j*r := Nat.sub_le _ _
      have hb : a ≤ cnt (F j) := by unfold a; omega
      have hp (k) : a ≤ cnt (F (j-k)) + k*r := by
        have := ih (j-k) (by omega) (by omega)
        have := he (Nat.sub_le j k)
        have := mul_tail j k r
        unfold a
        omega
      obtain ⟨h1,ev⟩ := h.forced f hj (by omega) ha hb hp (by unfold a; omega)
      have := hpay j hj (by omega) ev
      unfold a at h1
      omega

theorem Hyp.early (h : Hyp D g r) (f : Front D 2 F) (hn : NoLate D g r)
    (b : ℕ) (hfirst : r ≤ cnt (F 1) + b) (hi : i ≤ g/2+1) :
    i*r ≤ cnt (F i) + b + (late g - 1) := by
  let e := fun j => b + min (j-1) (late g-1)
  have he : Monotone e := by intro a c ha; dsimp [e]; omega
  have hh := h.allowance f e he (by dsimp [e]; omega) (by
    intro j hj hi' ev
    have := hn _ f j hj hi' ev
    dsimp [e]
    omega) hi
  dsimp [e] at hh
  omega

theorem Hyp.charge (h : Hyp D g r) (f : Front D 2 F) (hn : NoLate D g r)
    (hfirst : r ≤ cnt (F 1)) (hi : i ≤ g/2+1) :
    i*r ≤ cnt (F i) + cnt (fun y => F (late g) y ∧ Good D g r y) / g := by
  let c := fun j => cnt (fun y => F j y ∧ Good D g r y)
  let e := fun j => c (min (j-1) (late g)) / g
  have hc : Monotone c := by
    intro j k hj
    exact cnt_mono fun _ hx => ⟨f.incl hj hx.1,hx.2⟩
  have he : Monotone e := by
    intro j k hj
    exact Nat.div_le_div_right (hc (by omega : min (j-1) (late g) ≤ min (k-1) (late g)))
  have hu : e i ≤ c (late g) / g :=
    Nat.div_le_div_right (hc (min_le_right _ _))
  refine le_trans (h.allowance f e he (by omega) ?_ hi) (Nat.add_le_add_left hu _)
  intro j hj hj' ev
  have hs := hn _ f j hj hj' ev
  have hh : c (j-1) + cnt (fun y => layer F j y ∧ Good D g r y) ≤ c j := by
    apply cnt_disjoint_le
    · exact fun _ hy => ⟨f.incl (Nat.sub_le _ _) hy.1,hy.2⟩
    · exact fun _ hy => ⟨hy.1.1,hy.2⟩
    · exact fun _ hy h' => h'.1.2 hy.1
  have hle := Nat.div_le_div_right (c := g)
    ((Nat.add_le_add_left (ev.good h f hj hj') _).trans hh)
  rw [Nat.add_div_right _ (show 0 < g by have := h.large; omega)] at hle
  unfold e
  rw [min_eq_left (by omega : j-1 ≤ late g),Nat.add_sub_cancel,min_eq_left hs.le]
  exact hle

end CH.Reverse
