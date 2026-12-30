module

public import CH.ReverseCut
public import CH.Front

/-!
A list here uses the earlier Front definition with first layer
of size at least one. The parameter 2 only sets that initial size.
-/
@[expose] public section

namespace CH.Reverse
open Finset
open scoped Classical

open Front
def back (g : ℕ) := 215*g/1000
def span (g : ℕ) := g-1-back g
def late (g : ℕ) := 22*g/100
def slack (g r : ℕ) := r-g+10000

variable {V : Type} [Fintype V] {D : V → V → Prop} {F : ℕ → V → Prop}
  {g r j k e v d : ℕ}

abbrev layer (F : ℕ → V → Prop) (j : ℕ) := tailSet F j 1

theorem nonempty (f : Front D 2 F) (hj : 1 ≤ j) : ∃ x, F j x :=
  cnt_iff.mp ((show 0 < cnt (F 1) from f.first).trans_le (f.cnt_le hj))

theorem size_next (f : Front D 2 F) (j : ℕ) :
    cnt (layer F (j+1)) + cnt (F j) = cnt (F (j+1)) := by
  simpa only [Nat.add_sub_cancel] using f.size_tail (j+1) 1

theorem next_layer (f : Front D 2 F) {x y : V} (hx : F j x) (hy : D x y) :
    F j y ∨ layer F (j+1) y := by
  have hh := Front.cover F (j+1) 1 (f.next j _ _ hx hy)
  rw [Nat.add_sub_cancel] at hh
  exact hh

theorem lower_row (h : Hyp D g r) (f : Front D 2 F)
    {x : V} (hx : F (j-1) x) : r ≤ rowCnt D (F j) x :=
  (h.deg x).trans (cnt_mono fun _ e => ⟨f.prior (j := j) (k := 0) hx e,e⟩)

theorem Hyp.forward (h : Hyp D g r) (f : Front D 2 F) (hj : 1 ≤ j)
    (room : Room g (j+2) e 0 v) (hP : cnt (F j) ≤ (j+2)*r)
    (hQ : cnt (tailSet F j 3) ≤ 15*r) (hM : cnt (tailSet F j 2) ≤ 8*r)
    (hX : cnt (layer F j) ≤ r+v+e) :
    r ≤ cnt (layer F (j+1)) + v + 1 := by
  by_contra! hn
  apply h.cut (F j) (tailSet F j 3) (tailSet F j 2) (layer F j) room
    (nonempty f hj) hP hQ hM hX (fun _ hx => hx.1)
    (f.incl_tail (k := 1)) (f.incl_tail (k := 2))
    (fun x y hx _ edge hy => f.prev_tail x y hx edge hy)
    (fun x y hx _ edge hy => f.prev_tail x y hx edge hy)
  · intro x hx hx'
    exact lower_row h f ((Front.cover F j 1 hx).resolve_right
      (fun hy => hx' (f.incl_tail x hy)))
  · intro x hx _ hx'
    exact Or.inl (lower_row h f ((Front.cover F j 1 hx).resolve_right hx'))
  · intro x hx
    have hr : cnt (D x) ≤ rowCnt D (F j) x + cnt (layer F (j+1)) :=
      row_cover (fun _ hy => next_layer f hx.1 hy)
    have := h.deg x
    omega

theorem mul_tail (j k r : ℕ) : j*r ≤ (j-k)*r+k*r := by
  rw [← Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

theorem Hyp.propagate (h : Hyp D g r) (f : Front D 2 F)
    (hj : 1 ≤ j) (hjl : j < span g) (he : e ≤ slack g r + 1)
    (hprev : ∀ i, i ≤ j → i*(r-1) ≤ cnt (F i))
    (hj0 : j*(r-1)+e ≤ cnt (F j)) :
    (j+1)*(r-1)+e ≤ cnt (F (j+1)) := by
  have hl := h.large
  have hr := h.lower
  have hu := h.upper
  unfold span back at hjl
  unfold slack at he
  rw [Nat.succ_mul]
  by_contra! hn
  let v := cnt (F j)-(j*(r-1)+e)
  have hv : cnt (F j) = j*(r-1)+e+v := by dsimp [v]; omega
  have hsz := size_next f j
  have ht (k : ℕ) : cnt (tailSet F j k) ≤ k*(r-1)+v+e := by
    have := f.size_tail j k
    have := hprev _ (Nat.sub_le j k)
    have := mul_tail j k (r-1)
    omega
  have hh := h.forward (v := v) (e := e) f hj (by unfold Room; omega)
    (by rw [Nat.add_mul]; have := Nat.mul_le_mul_left j (Nat.sub_le r 1); omega)
    (by have := ht 3; omega) (by have := ht 2; omega)
    (by have := ht 1; unfold layer; omega)
  omega

theorem Hyp.grow (h : Hyp D g r) (f : Front D 2 F)
    (hf : r-1 ≤ cnt (F 1)) (hj : j ≤ span g) : j*(r-1) ≤ cnt (F j) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    cases j with
    | zero => simp
    | succ j =>
      by_cases hz : j = 0
      · simpa [hz] using hf
      have hs (i) (hi : i ≤ j) := ih i (by omega) (by omega)
      exact h.propagate (e := 0) f (by omega) hj (by omega) hs (hs j le_rfl)

theorem Hyp.grow_from (h : Hyp D g r) (f : Front D 2 F)
    (hf : r-1 ≤ cnt (F 1)) (he : e ≤ slack g r + 1) (hk : 1 ≤ k)
    (h0 : k*(r-1)+e ≤ cnt (F k)) (hkj : k ≤ j) (hj : j ≤ span g) :
    j*(r-1)+e ≤ cnt (F j) := by
  induction j,hkj using Nat.le_induction with
  | base => exact h0
  | succ i hi ih =>
    exact h.propagate f (by omega) hj he
      (fun t ht => h.grow f hf (by omega)) (ih (by omega))

end CH.Reverse
