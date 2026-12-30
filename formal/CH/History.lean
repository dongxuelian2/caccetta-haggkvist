module

public import CH.Seal

/-!
A short collection of suffix inequalities is enough. Read the layers
backwards: each new two-layer cost is controlled by the lower bounds
on the layers already visited.
-/
@[expose] public section

namespace CH.Wide
open Finset
open scoped Classical
open Front Reverse

variable {V : Type} [Fintype V] {D R : V → V → Prop} {F : ℕ → V → Prop}
  {m g r d i j k a u b t p : ℕ} {S P Q X : V → Prop}
variable {n v l h e s : ℕ} {Y Z A B : V → Prop} {x y : V}

structure History (F : ℕ → V → Prop) (g r j l u b e : ℕ) : Prop where
  pos : l+6 ≤ j
  size : cnt (F j)+u*r ≤ g*r
  small : 100*(e+l*b) ≤ u
  tail : ∀ k, k ≤ l+3 → cnt (tailSet F j k) ≤ k*r+e

variable {c : Setting D m g r}

theorem tail_after (f : Front R 2 F)
    (h : History F g r j l u b e) (hs : s ≤ l)
    (hl : cnt (F (j-s)) + s*r ≤ cnt (F j)+s*b) (hk : k ≤ 3) :
    cnt (tailSet F (j-s) k) ≤ k*r+e+s*b := by
  have h1 := h.tail (s+k) (by omega)
  have h2 := f.size_tail j (s+k)
  have h3 := f.size_tail (j-s) k
  rw [Nat.sub_sub] at h3
  rw [add_mul] at h1
  omega

theorem History.step (h : History F g r j l u b e) (c : Setting D m g r)
    (q : Book D R F m r) (w : Gap m g r u b) (hs : s ≤ l)
    (hl : cnt (F (j-s)) + s*r ≤ cnt (F j)+s*b) :
    r ≤ cnt (layer F (j-s)) + b := by
  have hj := h.pos
  have hw := w.hi
  have := c.lower
  have := Nat.mul_le_mul_right b hs
  have := h.small
  have ht : cnt (tailSet F (j-s-1) 2) ≤ 4*r := by
    have hsub (x) (hx : tailSet F (j-s-1) 2 x) : tailSet F (j-s) 3 x :=
      ⟨q.front.incl (by omega) hx.1, fun he => hx.2 (q.front.incl (by omega) he)⟩
    have hh := tail_after q.front h hs hl (show 3 ≤ 3 by decide)
    exact (cnt_mono hsub).trans (by omega)
  have hh := q.step_cost c w (show 1 ≤ j-s-1 by omega) (Or.inl (by omega))
    ((Nat.add_le_add_right (q.front.cnt_le (by omega)) _).trans h.size) ht
  rw [show j-s-1+1 = j-s by omega] at hh
  exact hh

theorem History.lower (h : History F g r j l u b e) (c : Setting D m g r)
    (q : Book D R F m r) (w : Gap m g r u b) (hs : s ≤ l) :
    cnt (F (j-s)) + s*r ≤ cnt (F j)+s*b := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hp := ih (by omega)
    have hh := h.step c q w (show s ≤ l by omega) hp
    have he := q.front.size_tail (j-s) 1
    rw [Nat.sub_sub] at he
    rw [Nat.succ_mul,Nat.succ_mul]
    unfold layer at hh
    omega

theorem History.room (h : History F g r j l u b e) (c : Setting D m g r)
    (q : Book D R F m r) (w : Gap m g r u b) (hs : s ≤ l) :
    RoomAt F (j-s) g r u := by
  have hj := h.pos
  have hw := w.hi
  have := c.lower
  have := Nat.mul_le_mul_right b hs
  have := h.small
  have ht {k} (hk : k ≤ 3) := tail_after q.front h hs (h.lower c q w hs) hk
  refine ⟨by omega, (Nat.add_le_add_right (q.front.cnt_le (by omega)) _).trans h.size,
    ?_,?_⟩
  · have := ht (show 3 ≤ 3 by decide)
    omega
  have := ht (show 1 ≤ 3 by decide)
  unfold layer
  omega

theorem History.block (h : History F g r j l u b e) (c : Setting D m g r)
    (q : Book D R F m r) (w : Gap m g r u b) (hs : s ≤ l) : Block D F (j-s) r b :=
  q.block c w (h.room c q w hs) (Or.inl (by have := h.pos; omega))
    (h.step c q w hs (h.lower c q w hs))

def Eligible (F : ℕ → V → Prop) (m g r j : ℕ) :=
  History F g r j (window m) (buffer m) (fee m) (fee m)

theorem window_fee (m : ℕ) :
    (window m)*fee m = 10000*m^28 := by
  unfold window fee
  ring

theorem eligible_of_suffix (c : Scale m g r)
    (hj : window m+6 ≤ j) (hs : cnt (F j) + buffer m*r ≤ g*r)
    (h : ∀ k, k ≤ window m+3 → cnt (tailSet F j k) ≤ k*r+fee m) :
    Eligible F m g r j := by
  refine ⟨hj,hs,?_,h⟩
  rw [window_fee]
  have := c.gap 4 28 (by decide)
  have := c.gap 28 29 (by decide)
  unfold fee buffer
  omega

theorem Eligible.block (h : Eligible F m g r j) (c : Setting D m g r)
    (q : Book D R F m r) : Block D F j r (fee m) := by
  unfold Eligible at h
  simpa using h.block c q c.toScale.middle (Nat.zero_le _)

theorem Eligible.loss (h : Eligible F m g r j) (c : Setting D m g r)
    (q : Book D R F m r) : r ≤ cnt (layer F (j+1)) + 10*m :=
  (h.block c q).loss q c (Or.inl (by have := h.pos; omega))

end CH.Wide
