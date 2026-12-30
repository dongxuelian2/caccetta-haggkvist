module

public import CH.History

/-!
Step bounds used at the first failure of a linear trial function.
At the end of a long list use the return estimate to get a much
smaller cost than the one-mark estimate alone.
-/
@[expose] public section

namespace CH.Wide
open Finset
open scoped Classical
open Front Reverse

variable {V : Type} [Fintype V] {D R : V → V → Prop} {F : ℕ → V → Prop}
  {m g r d i j k a u b t p : ℕ} {S P Q X : V → Prop}
variable {n v l h e s : ℕ} {Y Z A B : V → Prop} {x y : V}

def initLen (m : ℕ) := window m+10

theorem Scale.times (c : Scale m g r) :
    10^9*initLen m ≤ buffer m ∧ 10^10*buffer m ≤ g ∧
    10^10*fee m ≤ buffer m ∧ 10^9*cost m ≤ fee m ∧
    100*(width m + endFee m + cost m) ≤ buffer m ∧ 1000 ≤ window m := by
  have := c.lo
  have := c.gap 29 32 (by decide)
  have := c.gap 24 29 (by decide)
  have := c.gap 23 24 (by decide)
  have := c.gap 9 23 (by decide)
  have := c.gap 4 9 (by decide)
  have := c.jump 4 (by decide)
  have := c.big
  unfold initLen buffer window fee cost width endFee
  omega

theorem Scale.lastGap (c : Scale m g r) :
    Gap m g r (window m-1) (endFee m) := by
  have := c.lo
  have := c.mp
  have := c.gap 24 32 (by decide)
  have := c.gap 23 24 (by decide)
  have := c.gap 9 23 (by decide)
  have := c.jump 9 (by decide)
  have := c.upper
  have := c.gap 9 33 (by decide)
  constructor <;> simp only [window,endFee,width] <;> try omega
  rw [Nat.sub_mul,one_mul,mul_left_comm,← pow_add]
  norm_num
  omega

theorem place (h : cnt P ≤ k*r) (hi : k+u ≤ g) : cnt P+u*r ≤ g*r :=
  (Nat.add_le_add_right h (u*r)).trans (by rw [← add_mul]; exact Nat.mul_le_mul_right _ hi)

theorem Book.at_end (q : Book D R F m r) (c : Setting D m g r)
    (hj : 3 ≤ j) (hs : cnt (F j) ≤ (j+2)*r) (hl : j+1+window m ≤ g)
    (ht : cnt (tailSet F j 3) ≤ 4*r)
    (hv : cnt (layer F j) ≤ r+v)
    (hb : cnt (layer F (j+1)) + v < r) :
    r ≤ cnt (layer F (j+1)) + 10*m := by
  have w := c.toScale.lastGap
  have hp := place hs (show j+2+(window m-1) ≤ g by have := c.toScale.times; omega)
  have he := q.step_cost c w (show 1 ≤ j by omega) (Or.inl (by omega)) hp
    ((cnt_mono (q.front.incl_tail (k := 2))).trans ht)
  have ht' : cnt (tailSet F (j-1) 2) ≤ 4*r := by
    apply le_trans _ ht
    exact cnt_mono fun _ h =>
      ⟨q.front.incl (by omega) h.1, fun h' => h.2 (q.front.incl (by omega) h')⟩
  have hp' := q.step_cost c w (show 1 ≤ j-1 by omega) (Or.inl (by omega))
    ((Nat.add_le_add_right (q.front.cnt_le (Nat.sub_le j 1)) _).trans hp) ht'
  rw [show j-1+1 = j by omega] at hp'
  have h1 : RoomAt F j g r (window m-1) :=
    ⟨by omega,hp,by omega,by have := w.spare; omega⟩
  exact (q.block c w h1 (Or.inl hj) hp').loss q c (Or.inl (by omega))

def Safe (D : V → V → Prop) (m g r a : ℕ) :=
  ∀ (R : V → V → Prop) (F : ℕ → V → Prop) (j : ℕ),
    Book D R F m r → Eligible F m g r j → a ≤ cnt (layer F (j+1))

theorem Book.no_fail (q : Book D R F m r) (c : Setting D m g r)
    (safe : Safe D m g r a)
    (hj : window m+6 ≤ j) (hp : cnt (F j) + buffer m*r ≤ g*r)
    (ht : ∀ k, k ≤ window m+3 → cnt (tailSet F j k) ≤ k*r+v)
    (hr : a ≤ r) (hv : cnt (layer F (j+1))+v < a) : False := by
  have hh := q.step_cost c c.toScale.middle (show 1 ≤ j by omega)
    (Or.inl (by omega)) hp (by have := ht 2 (by omega); omega)
  have hz := eligible_of_suffix (F := F) (j := j) c.toScale hj hp
    (fun k hk => (ht k hk).trans (by omega))
  have := safe R F j q hz
  omega

end CH.Wide
