module

public import CH.Late

/-!
The local hypotheses shared by all three counts of ancestors.
-/
@[expose] public section

namespace CH.Reverse
open Finset
open scoped Classical

open Front
variable {V : Type} [Fintype V] {D : V → V → Prop} {F : ℕ → V → Prop}
  {g r j k : ℕ} {p : ℕ → ℕ}

structure Site (F : ℕ → V → Prop) (g r j : ℕ) : Prop where
  lo : late g ≤ j
  hi : 100*j ≤ 64*g
  size : cnt (F j) ≤ j*r+slack g r
  tail : ∀ k, cnt (tailSet F j k) ≤ k*r+slack g r
  lower : r-1 ≤ cnt (layer F j)
  upper : cnt (layer F j) ≤ r
  exit : cnt (layer F (j+1)) + 1 = r
  prev : cnt (layer F (j-1)) ≤ r+100

theorem prev_sum (f : Front D 2 F) (j k : ℕ) :
    cnt (tailSet F (j-1) k) + cnt (layer F j) = cnt (tailSet F j (k+1)) := by
  have hh := f.size_tail (j-1) k
  rw [Nat.sub_sub,Nat.add_comm 1] at hh
  have := f.size_tail j 1
  have := f.size_tail j (k+1)
  unfold layer
  omega

theorem Site.prev_bound (s : Site F g r j) (f : Front D 2 F) (k : ℕ) :
    cnt (tailSet F (j-1) k) ≤ k*r+slack g r+1 := by
  have := prev_sum f j k
  have := s.lower
  have hh := s.tail (k+1)
  rw [Nat.succ_mul] at hh
  omega

theorem Site.loc (s : Site F g r j) (h : Hyp D g r) : Local F g r j := by
  have := h.large
  have := h.lower
  have hl := s.lo
  unfold late at hl
  have ht := s.tail 3
  have hs := s.size
  have := s.upper
  unfold slack at *
  exact ⟨by omega,s.hi,by rw [Nat.add_mul]; omega,by omega,by omega⟩

theorem Site.previous (s : Site F g r j) (h : Hyp D g r) (f : Front D 2 F) :
    Local F g r (j-1) := by
  have := h.large
  have := h.lower
  have hl := s.lo
  unfold late at hl
  have ht := s.prev_bound f 3
  have hs := s.size
  have := s.hi
  unfold slack at *
  refine ⟨by omega,by omega,?_,s.prev,by omega⟩
  rw [show j-1+2 = j+1 by omega,Nat.succ_mul]
  have := f.cnt_le (Nat.sub_le j 1)
  omega

theorem Event.site (ev : Event F r j) (h : Hyp D g r) (f : Front D 2 F)
    (hl : late g ≤ j) (hi : j ≤ g/2) : Site F g r j := by
  have h0 := h.large
  have hr := h.lower
  have hu := h.upper
  have hj : 3 ≤ j := by unfold late at hl; omega
  have hb := ev.size f
  have ht (k) : cnt (tailSet F (j-1) k) + cnt (layer F j) ≤ (k+1)*r := by
    rw [prev_sum f j k]
    exact ev.tail _
  have hp : r-1 ≤ cnt (layer F j) := by
    by_contra! hn
    let v := r-2-cnt (layer F j)
    have he : cnt (layer F j)+v+2 = r := by unfold v; omega
    have hc := h.forward (j := j-1) (v := v) (e := 2) f (by omega)
      (by unfold Room; omega)
      (by rw [show j-1+2=j+1 by omega,Nat.succ_mul]
          have := f.cnt_le (Nat.sub_le j 1); omega)
      (by have := ht 3; omega) (by have := ht 2; omega)
      (by have := ht 1; unfold layer at *; omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hc
    omega
  exact ⟨hl,by omega,hb.trans (Nat.le_add_right _ _),
    fun k => (ev.tail k).trans (Nat.le_add_right _ _),hp,by simpa using ev.tail 1,
    ev.next,by have := ht 1; unfold layer at *; omega⟩

theorem Tight.site (t : Tight F g r p) (h : Hyp D g r) (f : Front D 2 F)
    (hs : p (span g) ≤ slack g r) (hl : late g ≤ j) (hi : 100*j ≤ 64*g)
    (ht : cnt (layer F j) = r-1) (hz : cnt (layer F (j+1)) = r-1)
    (hb : cnt (layer F (j-1)) ≤ r+100) : Site F g r j := by
  have := h.large
  have := h.lower
  obtain ⟨hm,hu⟩ := t.bounds f (j := j) (by unfold span back; omega) hs
  exact ⟨hl,hi,hm,hu,ht.ge,by omega,by omega,hb⟩

end CH.Reverse
