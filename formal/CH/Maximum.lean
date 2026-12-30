module

public import CH.Charges

/-!
Choose the smallest next-layer size at eligible positions across all
lists. The complementary-ball sum ensures that it is strictly below r.
-/
@[expose] public section

namespace CH.Wide
open Finset
open scoped Classical
open Front Reverse

variable {V : Type} [Fintype V] {D R : V → V → Prop} {F : ℕ → V → Prop}
  {m g r d i j k a u b t p : ℕ} {S P Q X : V → Prop}
variable {n v l h e s : ℕ} {Y Z A B : V → Prop} {x y : V}
theorem Setting.first (c : Setting D m g r) (x : V) : r ≤ cnt (Short D 1 x) := by
  rw [show Short D 1 x = D x from funext fun y => propext (short_one _ _ _)]
  exact c.deg x

theorem Setting.ball (c : Setting D m g r) (x : V) : Front D 2 (fun i => Short D i x) :=
  ball_front D (fun y => le_trans (by have := c.toScale.large; have := c.lower; omega) (c.deg y)) x

theorem Setting.small_in (c : Setting D m g r) (hN : Fintype.card V ≤ (g-1)*r) (x : V) :
    cnt (fun y => Short D (initLen m) y x)*cost m ≤ g/3*g := by
  let i := g-buffer m
  have hg := c.toScale.large
  have ht := c.toScale.times
  have he : i+buffer m = g := Nat.sub_add_cancel (by omega)
  have h1 : i*r ≤ cnt (Short D i x)+i*fee m := by
    apply simple_trial (c.ball x) (fun j => j*fee m) (fun _ _ h => Nat.mul_le_mul_right _ h)
      (c.first x)
    intro j v hj hj' hs htail hh
    rw [Nat.succ_mul j (fee m)] at hh
    have hh' := (c.ordinary (c.ball x)).step_cost c c.toScale.middle hj (Or.inr rfl)
      (place hs (by omega)) (by have := htail 2; omega)
    omega
  have h2 := count_pair c.girth (show i+initLen m < g by unfold initLen at *; omega) x
  have hn := Nat.mul_le_mul_right r (show g-1 ≤ g by omega)
  have hx := congrArg (· * r) he
  rw [add_mul] at hx
  have hi := Nat.mul_le_mul_right (fee m) (show i ≤ g by omega)
  have hle : cnt (fun y => Short D (initLen m) y x) ≤ buffer m*r + g*fee m := by omega
  have hbound : (buffer m*r+g*fee m)*cost m ≤ 50000*m^63 + 200000000*m^37 :=
    calc
      _ ≤ (buffer m*(4*m^33)+2*m^32*fee m)*cost m :=
        Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_left _ c.upper)
          (Nat.mul_le_mul_right _ c.hi))
      _ = 40000*m^63+200000000*m^37 := by unfold buffer fee cost; ring
      _ ≤ _ := by omega
  have hs : m^64 ≤ 4*(g/3*g) := by
    calc
      _ = m^32*m^32 := by ring
      _ ≤ (4*(g/3))*g := Nat.mul_le_mul (by have := c.lo; omega) c.lo
      _ = _ := by ring
  have := c.toScale.gap 37 63 (by decide)
  have := c.toScale.gap 63 64 (by decide)
  exact (Nat.mul_le_mul_right _ hle).trans (hbound.trans (by omega))

theorem Setting.mean (c : Setting D m g r) (hN : Fintype.card V ≤ (g-1)*r)
    (safe : Safe D m g r r) (hi : g/2-1 ≤ i) (hi' : i ≤ g/2) :
    Fintype.card V * (i*r) ≤ ∑ x, cnt (Short D i x) := by
  let P := fun (x y : V) => Short D (initLen m) x y ∧ flagged D m r y
  let a := fun x => if flagged D m r x then g/3 else 0
  have hrow (x : V) : i*r*g + a x*g ≤ cnt (Short D i x)*g + cnt (P x)*cost m := by
    have hh : i*r + a x ≤ cnt (Short D i x) + cnt (P x)*cost m/g := by
      by_cases hx : flagged D m r x
      · rw [show a x = g/3 by simp [a,hx]]
        exact (reward c safe hx hi hi').trans (Nat.le_add_right _ _)
      rw [show a x = 0 by simp [a,hx],Nat.add_zero]
      exact charged c (c.ball x) safe (c.first x) hi'
    have hm := Nat.mul_le_mul_right g hh
    rw [Nat.add_mul,Nat.add_mul] at hm
    exact hm.trans (Nat.add_le_add_left (Nat.div_mul_le_self _ _) _)
  have hcol (y : V) : cnt (fun x => P x y)*cost m ≤ a y*g := by
    by_cases hy : flagged D m r y
    · simp only [a,ite_eq_left hy]
      exact (Nat.mul_le_mul_right _ (cnt_mono fun _ hx => hx.1)).trans (c.small_in hN y)
    rw [cnt_empty (P := fun x => P x y) (fun _ hx => hy hx.2),zero_mul]
    exact Nat.zero_le _
  have hr := sum_le_sum (s := univ) fun x _ => hrow x
  have hc := sum_le_sum (s := univ) fun y _ => hcol y
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,smul_eq_mul,
    ← sum_mul,← sum_mul,← sum_mul,count_pairs P,← Nat.mul_assoc] at hr
  rw [← sum_mul,← sum_mul] at hc
  apply le_of_mul_le_mul_right _ (show 0 < g by have := c.toScale.large; omega)
  omega

structure Opt (D : V → V → Prop) (m g r a d : ℕ) : Prop extends Setting D m g r where
  size : Fintype.card V ≤ (g-1)*r
  safe : Safe D m g r a
  split : a+d = r
  dp : 0 < d
  du : d ≤ 10*m

def Achieves (_D : V → V → Prop) (F : ℕ → V → Prop) (m g r a j : ℕ) :=
  Eligible F m g r j ∧ cnt (layer F (j+1)) = a

theorem optimum [Nonempty V] (c : Setting D m g r) (hN : Fintype.card V ≤ (g-1)*r) :
    ∃ a d R F j, Opt D m g r a d ∧ Book D R F m r ∧ Achieves D F m g r a j := by
  have hbad : ¬ Safe D m g r r := by
    intro h
    have hi := c.mean hN h (i := (g-1)/2) (by omega) (by omega)
    have hj := c.mean hN h (i := g/2) (by omega) le_rfl
    have := c.toScale.large
    exact (not_lt_of_ge hN) (combined_mean c.girth (by omega) (by omega) hi hj)
  unfold Safe at hbad
  push Not at hbad
  obtain ⟨R,F,j,hq,hj,hb⟩ := hbad
  let P := fun a => ∃ R F j, Book D R F m r ∧ Achieves D F m g r a j
  have hp : ∃ a, P a := ⟨_,R,F,j,hq,hj,rfl⟩
  let a := Nat.find hp
  have ha : a < r := (Nat.find_min' hp ⟨R,F,j,hq,hj,rfl⟩).trans_lt hb
  obtain ⟨R',F',j',hq',hj',he⟩ := (show P a from Nat.find_spec hp)
  have hs : Safe D m g r a :=
    fun R F j hq hj => Nat.find_min' hp ⟨R,F,j,hq,hj,rfl⟩
  have hh := hj'.loss c hq'
  exact ⟨a,r-a,R',F',j',⟨c,hN,hs,by omega,by omega,by omega⟩,hq',hj',he⟩

end CH.Wide
