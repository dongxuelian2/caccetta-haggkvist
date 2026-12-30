module

public import CH.Barrier

/-!
A numerical check of the room available for the cut in each case.
The leading contribution of the last level cancels in every tail.
-/
@[expose] public section

namespace CH.Reverse
open Finset
open scoped Classical

open Front
variable {V : Type} [Fintype V] {D : V → V → Prop} {F : ℕ → V → Prop}
  {g r i j μ ε v : ℕ} {A : V → Prop}

local notation "U" => up D F j A
local notation "B" => layer F (j-1)
local notation "T" => layer F j
local notation "C" => clash D F j A i
local notation "R" => fun y => layer F j y ∧ ¬A y

def Fits (F : ℕ → V → Prop) (g r j μ i ε : ℕ) :=
  ε ≤ slack g r ∧ cnt (tailSet F j (i+2)) ≤ (i+2)*r+ε ∧
  100*(j+μ+ε) ≤ 98*g ∧ 100*(μ+ε) ≤ 45*g

theorem Site.up_size (s : Site F g r j) (f : Front D 2 F)
    (ha : ∀ x, A x → T x) {k : ℕ} :
    cnt (U k) + (r-1) ≤ cnt (tailSet F j (k+1)) := by
  have ht : cnt (U k) ≤ cnt (tailSet F (j-1) k) :=
    cnt_mono (fun _ hx => up_tail f ha hx)
  rw [← prev_sum f]
  exact Nat.add_le_add ht s.lower

theorem Site.no_small (s : Site F g r j) (h : Hyp D g r) (f : Front D 2 F)
    (ha : ∀ x, A x → T x) (hd : cnt R ≤ 2*(r-g)+250)
    (hi : 2 ≤ i) (hb : i ≤ back g) (fit : Fits F g r j μ i ε)
    (hc : cnt C ≤ 200)
    (ht : cnt (shell D F j A (i-1)) + cnt C + v+2 ≤ r)
    (hf : 10*cnt (clash D F j A (i+1)) ≤ v)
    (hk : i*r ≤ cnt (U i)+i+μ+2201+v) : False := by
  obtain ⟨he,hx,h1,h2⟩ := fit
  have hl := h.large
  have hr := h.lower
  have hu := h.upper
  have hi' := s.hi
  have hj : i+3 ≤ j := by
    have := s.lo
    unfold late at this
    unfold back at hb
    omega
  let b := j-i+2
  let e := i+μ+ε+2202
  let u := if cnt (clash D F j A (i+1)) = 0 then cnt C else cnt C + cnt R
  have room : Room g b e u v := by
    unfold back at hb
    dsimp only [b,e,u,Room]
    split <;> omega
  have hp : cnt (F (j-1)) ≤ b*r + cnt (U i) := by
    have hh : b*r + i*r = j*r+2*r := by
      rw [← Nat.add_mul,show b+i = j+2 by dsimp [b]; omega,Nat.add_mul]
    have hs := s.size
    have := f.size_tail j 1
    have ht' := s.lower
    unfold layer at ht'
    unfold slack at hs
    omega
  have hX : cnt (U (i+1)) ≤ cnt (U i) + r+v+e := by
    have hh := s.up_size (k := i+1) f ha
    rw [show i+1+1 = i+2 by omega] at hh
    rw [Nat.add_mul] at hx
    dsimp only [e]
    omega
  have hM : cnt (U (i+2)) ≤ cnt (U i) + 6*r := by
    have hh := s.up_size (k := i+2) f ha
    have hs := s.tail (i+2+1)
    rw [Nat.succ_mul,Nat.add_mul] at hs
    unfold slack at hs
    omega
  have hQ : cnt (U (i+3)) ≤ cnt (U i) + 10*r := by
    have hh := s.up_size (k := i+3) f ha
    have hs := s.tail (i+3+1)
    rw [Nat.succ_mul,Nat.add_mul] at hs
    unfold slack at hs
    omega
  apply s.barrier h f ha hi hj room hp hX hM hQ _ _ _ ht
  · dsimp [u]; split <;> omega
  · omega
  · dsimp [u]; split <;> omega

theorem Site.up_advance (s : Site F g r j) (h : Hyp D g r) (f : Front D 2 F)
    (ha : ∀ x, A x → T x) (hd : cnt R ≤ 2*(r-g)+250)
    (hi : 2 ≤ i) (hb : i ≤ back g) (fit : Fits F g r j μ i ε)
    (hfirst : r ≤ cnt (U 1)+μ)
    (hk : cnt (U 1)+(i-1-1)*(r-1) ≤ cnt (U (i-1)) + feeAt D F j A (i-1)) :
    cnt (U 1)+(i-1)*(r-1) ≤ cnt (U i) + feeAt D F j A i := by
  have hl := h.large
  have hr := h.lower
  have hh := fee_step (D := D) (F := F) (j := j) (A := A) hi
  have hc := fee_bound (D := D) (F := F) (j := j) (A := A) i
  have ht := s.missed h f ha hd
  have hs := up_diff D F j A (i-1)
  rw [Nat.sub_add_cancel (show 1 ≤ i by omega)] at hs
  have he : (i-1)*(r-1) = (i-1-1)*(r-1)+(r-1) := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ i-1)]
  have hm : i*r = (i-1)*(r-1)+(r-1)+i := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ i)]
    conv_rhs => rhs; rw [← Nat.mul_one i]
    rw [← Nat.mul_add,Nat.sub_add_cancel (by omega : 1 ≤ r)]
  by_contra! hn
  let v := r-(cnt (shell D F j A (i-1))+cnt C+2)
  have hv : cnt (shell D F j A (i-1))+cnt C+v+2 = r := by unfold v; omega
  exact s.no_small h f ha hd hi hb fit (by
    have := bill_step (D := D) (F := F) (j := j) (A := A) hi
    have := billed_bound (D := D) (F := F) (j := j) (A := A) (i+1)
    omega) hv.le (by omega) (by omega)

theorem Site.up_count (s : Site F g r j) (h : Hyp D g r) (f : Front D 2 F)
    (ha : ∀ x, A x → T x) (hd : cnt R ≤ 2*(r-g)+250)
    (hfirst : r ≤ cnt (U 1)+μ)
    (fit : ∀ i, 2 ≤ i → i ≤ back g → ∃ ε, Fits F g r j μ i ε) :
    cnt (U 1)+(back g-1)*(r-1) ≤ cnt (U (back g)) + 11*Reverse.missed D F j A := by
  suffices ∀ i, 1 ≤ i → i ≤ back g →
      cnt (U 1)+(i-1)*(r-1) ≤ cnt (U i) + feeAt D F j A i from
    (this (back g) (by unfold back; have := h.large; omega) le_rfl).trans
      (Nat.add_le_add_left (fee_bound _) _)
  intro i hi hi'
  induction i,hi using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    obtain ⟨ε,he⟩ := fit (i+1) (by omega) hi'
    exact s.up_advance h f ha hd (by omega) hi' he hfirst (ih (by omega))

end CH.Reverse
