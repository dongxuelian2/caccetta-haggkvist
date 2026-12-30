module

public import CH.Bands

/-!
Count vertices reaching the target by crossing one layer at a time.
The excesses of the intervening layers telescope to a single suffix.
-/
@[expose] public section

namespace CH.Wide
open Finset
open scoped Classical
open Front Reverse

variable {V : Type} [Fintype V] {D R : V → V → Prop} {F : ℕ → V → Prop}
  {m g r d i j k a u b t p : ℕ} {S P Q X : V → Prop}
variable {n v l h e s : ℕ} {Y Z A B : V → Prop} {x y : V}
variable {E z : ℕ} {C : V → Prop}
namespace Band

variable (w : Band D R F m g r j l u b e E)
include w

theorem first_gain (p : Aim D F j A g r z) (hC : ∀ x, C x → reach D F j A 1 k x)
    (hit : ∀ x y, D x y → C y → Hit D A (1-1+k) x)
    (hn : ∃ x, panel D F j 1 x ∧ ¬reach D F j A 1 k x) :
    z+cnt C ≤ cnt (reach D F j A 1 k)+10*m := by
  have := w.len
  apply gain w.toSetting _ _ _ (w.size (show 1 ≤ l by omega)).1 hC hn (b := 0)
  · intro x hx h
    exact p.inside x hx (fun h' => h ⟨hx,x,h',Near.self ..⟩)
  exact fun x y hx h e hy => h ⟨hx,hit x y e hy⟩

theorem advance (h : 1 ≤ s) (hs : s+1 ≤ l)
    (hC : ∀ x, C x → reach D F j A (s+1) k x)
    (hit : ∀ x y, D x y → C y → Hit D A (s+1-1+k) x)
    (hn : ∃ x, panel D F j (s+1) x ∧ ¬reach D F j A (s+1) k x) :
    r + cnt (reach D F j A s k) + cnt C ≤
      cnt (reach D F j A (s+1) k)+10*m + cnt (layer F (j-s)) := by
  let U := reach D F j A s k
  let P := panel D F j (s+1)
  have hh := w.hist.pos
  have hsub (x) (hx : U x) : layer F (j-s) x := sealed_layer hx.1
  have hl (x) (hx : P x) (hnx : ¬reach D F j A (s+1) k x) :
      r+cnt U ≤ rowCnt D P x + cnt (layer F (j-s)) := by
    have h1 : cnt (D x) ≤ rowCnt D P x + cnt (fun y => layer F (j-s) y ∧ ¬ U y) := by
      apply row_cover
      intro y e
      have he := w.book.sealed_next (j := j-(s+1)) (Or.inl (by omega)) hx e
      rw [show j-(s+1)+1 = j-s by omega] at he
      exact he.imp_right (fun hy => ⟨hy,fun hy' =>
        hnx ⟨hx,target_step hy'.2 e (by omega)⟩⟩)
    have := cnt_sub _ _ hsub
    have := w.deg x
    omega
  exact gain w.toSetting P _ C (w.size hs).1 hC hn hl
    (fun x y hx h e hy => h ⟨hx,hit x y e hy⟩)

theorem direct (p : Aim D F j A g r z) (hs : 1 ≤ s) (hs' : s ≤ l) :
    z + (s-1)*r ≤ cnt (reach D F j A s 0)+4*E+(s-1)*b + cnt (tailSet F (j-1) (s-1)) := by
  induction s,hs using Nat.le_induction with
  | base =>
    have hn : z ≤ cnt (reach D F j A 1 0)+2*b := by
      by_cases h : ∃ x, panel D F j 1 x ∧ ¬reach D F j A 1 0 x
      · have hh := w.first_gain p (C := fun _ => False) (by simp) (by simp) h
        have := w.rate
        omega
      push Not at h
      have := cnt_mono h
      have := (w.size hs').2
      have := p.bound
      omega
    have := w.fees
    simp only [Nat.sub_self,zero_mul,add_zero]
    omega
  | succ s hs ih =>
    have htail := (w.segment_size (show 1 ≤ s+1 by omega) hs').1
    rw [Nat.add_sub_cancel] at htail ⊢
    by_cases h : ∃ x, panel D F j (s+1) x ∧ ¬reach D F j A (s+1) 0 x
    · have hh := w.advance hs hs' (C := fun _ => False) (by simp) (by simp) h
      have := ih (by omega)
      have := w.rate
      have ht := w.book.front.size_tail (j-1) (s-1)
      rw [Nat.sub_sub,show 1+(s-1) = s by omega] at ht
      have ht' := w.book.front.size_tail (j-1) s
      rw [Nat.sub_sub,add_comm 1 s] at ht'
      have hl := w.book.front.size_tail (j-s) 1
      rw [Nat.sub_sub] at hl
      have he : (s-1)*r + r = s*r := by rw [← Nat.succ_mul,show (s-1).succ = s by omega]
      have he' : (s-1)*b + b = s*b := by rw [← Nat.succ_mul,show (s-1).succ = s by omega]
      unfold layer at hh
      omega
    push Not at h
    have := cnt_mono h
    have := (w.size hs').2
    have := p.bound
    have := w.fees
    omega

theorem reach_many (p : Aim D F j A g r z) (hs : 1 ≤ s) (hs' : s ≤ l) :
    z ≤ cnt (reach D F j A s 0)+6*E ∧ g ≤ 2*cnt (reach D F j A s 0) := by
  have := w.direct p hs hs'
  have := (w.segment_size hs hs').2
  have := Nat.mul_le_mul_right b (show s-1 ≤ l by omega)
  have := w.fees
  have := w.small
  have := p.high
  omega

end Band

end CH.Wide
