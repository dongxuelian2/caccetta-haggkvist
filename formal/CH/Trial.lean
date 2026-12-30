module

public import CH.EndCost

/-!
First-failure argument with one possible upward change in the trial
value. The initial allowance is charged twice, once at the start and
once just after that change.
-/
@[expose] public section

namespace CH.Wide
open Finset
open scoped Classical
open Front Reverse

variable {V : Type} [Fintype V] {D R : V → V → Prop} {F : ℕ → V → Prop}
  {m g r d i j k a u b t p : ℕ} {S P Q X : V → Prop}
variable {n v l h e s : ℕ} {Y Z A B : V → Prop} {x y : V}

def bill (m g p i : ℕ) :=
  buffer m + min i (initLen m)*cost m + min (i-p) (initLen m)*cost m +
    (i+2+buffer m-g)*(10*m)

theorem bill_le (c : Scale m g r) (hi : i ≤ g) (p : ℕ) :
    bill m g p i ≤ 20*m^30 := by
  have h1 : initLen m*cost m ≤ buffer m := by
    unfold initLen cost window buffer
    have ht := c.gap 25 29 (by decide)
    have := c.jump 25 (by decide)
    have hh : (m^24+10)*(10000*m) = 10000*m^25+100000*m := by ring
    omega
  have h2 : (2+buffer m)*(10*m) ≤ 11*m^30 := by
    have he : (2+buffer m)*(10*m) = 20*m+10*m^30 := by unfold buffer; ring
    have := c.jump 30 (by decide)
    omega
  have := (Nat.mul_le_mul_right (cost m) (min_le_right i (initLen m))).trans h1
  have := (Nat.mul_le_mul_right (cost m) (min_le_right (i-p) (initLen m))).trans h1
  have := (Nat.mul_le_mul_right (10*m) (show i+2+buffer m-g ≤ 2+buffer m by omega)).trans h2
  have hh : 10*buffer m ≤ m^30 := by unfold buffer; have := c.gap 29 30 (by decide); omega
  unfold bill
  omega

theorem bill_mono (m g p : ℕ) : Monotone (bill m g p) := by
  intro i j hij
  unfold bill
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
    (Nat.mul_le_mul_right _ (by omega))) (Nat.mul_le_mul_right _ (by omega))

theorem bill_init (m g p : ℕ)
    (h : j < initLen m ∨ (p ≤ j ∧ j < p + initLen m)) :
    bill m g p j + cost m ≤ bill m g p (j+1) := by
  have he := Nat.mul_le_mul_right (10*m)
    (show j+2+buffer m-g ≤ j+1+2+buffer m-g by omega)
  unfold bill
  rcases h with h|h
  · have h1 := Nat.mul_le_mul_right (cost m)
      (show min (j-p) (initLen m) ≤ min (j+1-p) (initLen m) by omega)
    rw [min_eq_left h.le,min_eq_left (show j+1 ≤ initLen m by omega),Nat.succ_mul j (cost m)]
    omega
  have h1 := Nat.mul_le_mul_right (cost m)
    (show min j (initLen m) ≤ min (j+1) (initLen m) by omega)
  rw [min_eq_left (show j-p ≤ initLen m by omega),
    min_eq_left (show j+1-p ≤ initLen m by omega),show j+1-p = (j-p)+1 by omega,
    Nat.succ_mul (j-p) (cost m)]
  omega

theorem bill_last (m g p : ℕ) (h : g < j+2+buffer m) :
    bill m g p j + 10*m ≤ bill m g p (j+1) := by
  have h1 := Nat.mul_le_mul_right (cost m)
    (show min (j-p) (initLen m) ≤ min (j+1-p) (initLen m) by omega)
  have h2 := Nat.mul_le_mul_right (cost m)
    (show min j (initLen m) ≤ min (j+1) (initLen m) by omega)
  unfold bill
  rw [show j+1+2+buffer m-g = (j+2+buffer m-g)+1 by omega,Nat.succ_mul (j+2+buffer m-g) (10*m)]
  omega

def bonus (p e i : ℕ) := if p ≤ i then e else 0

theorem Book.trial_step (q : Book D R F m r) (c : Setting D m g r)
    (safe : Safe D m g r a) (ha : a ≤ r) (hp : p ≤ g/2+1)
    (he : e ≤ r) (hj : 2 ≤ j) (hend : j+1+window m ≤ g)
    (hsize : cnt (F j) ≤ (j+2)*r)
    (hs : ∀ k, k ≤ window m+3 →
      cnt (tailSet F j k) + bonus p e (j-k) ≤ k*r+v+bonus p e j)
    (hv : cnt (layer F (j+1))+v+bill m g p (j+1) < a+bill m g p j) : False := by
  have hm := bill_mono m g p (show j ≤ j+1 by omega)
  have hbad : cnt (layer F (j+1))+v < a := by omega
  have h0 := c.toScale.times
  by_cases h : j < initLen m ∨ (p ≤ j ∧ j < p + initLen m)
  · have h1 := bill_init m g p h
    have hplace : j+2+g/4 ≤ g := by omega
    have ht : cnt (tailSet F j 2) ≤ 4*r := by
      have hh := hs 2 (by omega)
      unfold bonus at hh
      split_ifs at hh <;> omega
    have := q.step_cost c c.toScale.early (by omega) (Or.inl hj)
      (place hsize hplace) ht
    omega
  have hshort (k) (hk : k ≤ window m+3) : cnt (tailSet F j k) ≤ k*r+v := by
    have h1 := hs k hk
    have : p ≤ j-k ↔ p ≤ j := by unfold initLen at h; omega
    unfold bonus at h1
    rw [if_congr this rfl rfl] at h1
    omega
  by_cases he' : j+2+buffer m ≤ g
  · exact q.no_fail c safe (by unfold initLen at h; omega) (place hsize he') hshort ha hbad
  have hh := bill_last m g p (lt_of_not_ge he')
  have := q.at_end c (by omega) hsize hend (by have := hshort 3 (by omega); omega)
    (by simpa only [one_mul] using hshort 1 (by omega)) (by omega)
  omega

theorem Book.trial (q : Book D R F m r) (c : Setting D m g r)
    (safe : Safe D m g r a) (ha : a ≤ r) (hp : 2 ≤ p) (hp' : p ≤ g/2+1)
    (he : e ≤ r) (hboost : p*a+e ≤ cnt (F p)+buffer m)
    (h1 : a ≤ cnt (F 1)+buffer m) (h2 : 2*a ≤ cnt (F 2)+buffer m)
    (hend : i+window m ≤ g) :
    i*a+bonus p e i ≤ cnt (F i)+bill m g p i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hb : buffer m ≤ bill m g p i := by unfold bill; omega
    by_cases hip : i = p
    · subst i
      rw [bonus,ite_eq_left le_rfl]
      omega
    by_cases hi : i ≤ 2
    · have hlt : i < p := by omega
      rw [bonus,ite_eq_right (by omega)]
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
        simp only [zero_mul,one_mul,add_zero] <;> omega
    obtain ⟨j,hj'⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    change i = j+1 at hj'
    subst i
    have hj : 2 ≤ j := by omega
    have hcur := ih j (by omega) (by omega)
    let v := cnt (F j)+bill m g p j-(j*a+bonus p e j)
    have heq : v + (j*a+bonus p e j) = cnt (F j)+bill m g p j :=
      Nat.sub_add_cancel hcur
    by_contra! hbad
    have hbonus : bonus p e (j+1) = bonus p e j := by
      unfold bonus
      split_ifs <;> omega
    rw [Nat.succ_mul j a,hbonus] at hbad
    have hn := size_next q.front j
    have hv : cnt (layer F (j+1))+v+bill m g p (j+1) < a+bill m g p j := by omega
    have hsize : cnt (F j) ≤ (j+2)*r := by
      have := bill_mono m g p (show j ≤ j+1 by omega)
      have := Nat.mul_le_mul_left j ha
      have hle : bonus p e j ≤ r := by unfold bonus; split <;> omega
      rw [add_mul]
      omega
    apply q.trial_step c safe ha hp' he hj hend hsize _ hv
    intro k _
    have hpast := ih (j-k) (by omega) (by omega)
    have hh := bill_mono m g p (Nat.sub_le j k)
    have ht := q.front.size_tail j k
    have hka : j*a ≤ (j-k)*a+k*r :=
      calc
        _ ≤ (j-k+k)*a := Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := by rw [add_mul]; exact Nat.add_le_add_left (Nat.mul_le_mul_left k ha) _
    omega

theorem Book.boost (q : Book D R F m r) (c : Setting D m g r)
    (safe : Safe D m g r a) (ha : a ≤ r) (hp : 2 ≤ p) (hp' : p ≤ g/2+1)
    (he : e ≤ r) (hboost : p*a+e ≤ cnt (F p)+buffer m)
    (h1 : a ≤ cnt (F 1)+buffer m) (h2 : 2*a ≤ cnt (F 2)+buffer m)
    (hi : p ≤ i) (hend : i+window m ≤ g) :
    i*a+e ≤ cnt (F i)+20*m^30 := by
  have hh := q.trial c safe ha hp hp' he hboost h1 h2 hend
  rw [bonus,ite_eq_left hi] at hh
  exact hh.trans (Nat.add_le_add_left (bill_le c.toScale (by omega : i ≤ g) p) _)

end CH.Wide
