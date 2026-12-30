module

public import CH.Delay

/-!
Adding the predecessor counts over disjoint layers. The innermost
layers enter as entire panels. The outermost layer enters through the
count with no delay.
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

theorem pack (p : Aim D F j A g r z) (hn : 40*m ≤ n) (hn' : n ≤ l) :
    n*r ≤ cnt (fun x => tailSet F (j-1) n x ∧ Hit D A n x) + 2*E := by
  let Y := fun i x => tailSet F (j-1) i x ∧ Hit D A n x
  have aux (i) (hi : i ≤ n) : i*r ≤ cnt (Y i) + 2*(i*b) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hsub (x) (hx : Y i x) : Y (i+1) x :=
        ⟨w.book.front.incl_tail _ hx.1,hx.2⟩
      have hsub' (x) (hx : panel D F j (i+1) x) : Y (i+1) x := by
        have hh := sealed_layer hx
        have h1 := w.hist.pos
        exact ⟨⟨w.book.front.incl (by omega) hh.1,
          fun e => hh.2 (w.book.front.incl (by omega) e)⟩,
          w.all_hit p (by omega) (by omega) hi hn hx⟩
      have hsum := cnt_disjoint_le hsub hsub'
        (fun _ h h' => h.1.2 (w.book.front.incl (by omega) (sealed_layer h').1))
      have := (w.size (show i+1 ≤ l by omega)).2
      have := ih (by omega)
      rw [Nat.succ_mul i r,Nat.succ_mul i b]
      omega
  have := w.fees
  have := Nat.mul_le_mul_right b hn'
  have hh := aux n le_rfl
  unfold Y at hh
  omega

theorem ancestors (p : Aim D F j A g r z) :
    (l-1)*r+z ≤ cnt (fun x => F (j-1) x ∧ Hit D A (l-1) x) + 8*E := by
  have := w.len
  have hf := w.book.front
  have hs (x) (hx : tailSet F (j-1) (l-1) x ∧ Hit D A (l-1) x) :
      F (j-1) x ∧ Hit D A (l-1) x := ⟨hx.1.1,hx.2⟩
  have ht (x) (hx : reach D F j A l 0 x) : F (j-1) x ∧ Hit D A (l-1) x :=
    ⟨hf.incl (by omega) (sealed_layer hx.1).1,hx.2⟩
  have hh := cnt_disjoint_le hs ht
    (fun _ h h' => h.1.2 (hf.incl (by omega) (sealed_layer h'.1).1))
  have := w.pack p (show 40*m ≤ l-1 by omega) (Nat.sub_le l 1)
  have := (w.reach_many p (by omega) le_rfl).1
  omega

theorem short_aim (p : Aim D F j A g r z)
    (hz : ∀ x, A x → ∀ y, Z y → Short D 2 x y)
    (hS : ∀ x, S x → layer F j x) :
    (l-1)*r+z + cnt (fresh D S Z (g-l)) ≤ Fintype.card V + 8*E := by
  let U := fun x => F (j-1) x ∧ Hit D A (l-1) x
  have hno (x) (hx : U x) (hb : fresh D S Z (g-l) x) : False := by
    have hns : ¬S x := fun h => (hS x h).2 hx.1
    obtain ⟨y,hy,k,hk,hw⟩ := beyond hb hns
    obtain ⟨t,ht,i,hi,w'⟩ := hx.2
    obtain ⟨j,hj,hj',w''⟩ := hz t ht y hy
    have := w.len
    exact w.girth (k+(i+j)) (by omega) (by omega) _ (hw.append (w'.append w''))
  have hh := cnt_disjoint_le (R := fun _ => True) (fun _ _ => trivial)
    (fun _ _ => trivial) hno
  have he : cnt (fun _ : V => True) = Fintype.card V := by simp [cnt]
  have h0 : (l-1)*r+z ≤ cnt U+8*E := w.ancestors p
  omega

end Band

end CH.Wide
