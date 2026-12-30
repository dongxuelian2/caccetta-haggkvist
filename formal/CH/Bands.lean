module

public import CH.Maximum

/-!
Working backwards through a segment of a list. The parameter E
bounds both the cumulative loss and the variation allowed by suffixes.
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

abbrev panel (D : V → V → Prop) (F : ℕ → V → Prop) (j s : ℕ) :=
  sealed D F (j-s)

def reach (D : V → V → Prop) (F : ℕ → V → Prop) (j : ℕ) (A : V → Prop)
    (s k : ℕ) (x : V) :=
  panel D F j s x ∧ Hit D A (s-1+k) x

structure Band (D R : V → V → Prop) (F : ℕ → V → Prop)
    (m g r j l u b e E : ℕ) : Prop extends Setting D m g r where
  book : Book D R F m r
  gap : Gap m g r u b
  hist : History F g r j l u b e
  spare : e + (l+2)*b ≤ E
  small : 100*E ≤ g
  rate : 10*m ≤ b
  len : 50*m+4 ≤ l

structure Aim (D : V → V → Prop) (F : ℕ → V → Prop) (j : ℕ) (A : V → Prop)
    (g r z : ℕ) : Prop where
  high : 2*g ≤ 3*z
  bound : z ≤ r
  inside : ∀ x, panel D F j 1 x → ¬A x → z ≤ rowCnt D (panel D F j 1) x

omit [Fintype V] in
theorem target_mono (h : Hit D A i x) (hi : i ≤ k) : Hit D A k x := by
  obtain ⟨y,hy,hw⟩ := h
  exact ⟨y,hy,hw.mono hi⟩

omit [Fintype V] in
theorem target_step (h : Hit D A i y) (he : D x y) (hi : i+1 ≤ k) : Hit D A k x := by
  obtain ⟨z,hz,hw⟩ := h
  exact ⟨z,hz,(Near.pre he hw).mono hi⟩

theorem gain (c : Setting D m g r) (P X C : V → Prop)
    (hs : cnt P ≤ 2*r) (hc : ∀ x, C x → X x)
    (hn : ∃ x, P x ∧ ¬ X x)
    (hl : ∀ x, P x → ¬ X x → a ≤ rowCnt D P x + b)
    (ha : ∀ x y, P x → ¬ X x → D x y → ¬ C y) :
    a + cnt C ≤ cnt X + 10*m + b := by
  let Y := fun x => P x ∧ ¬X x
  obtain ⟨v,hv,hw⟩ := c.toScale.tiny_row c.girth hn
    ((cnt_mono fun _ h => h.1).trans hs)
  have he : rowCnt D P v ≤ rowCnt D Y v + cnt (fun y => X y ∧ ¬ C y) := by
    apply cnt_cover
    rintro y ⟨hy,e⟩
    by_cases h : X y
    · exact Or.inr ⟨h,ha v y hv.1 hv.2 e⟩
    exact Or.inl ⟨⟨hy,h⟩,e⟩
  have := hl v hv.1 hv.2
  have := cnt_sub X C hc
  change rowCnt D Y v ≤ _ at hw
  omega

namespace Band

variable (w : Band D R F m g r j l u b e E)
include w

theorem fees : e+l*b+2*b ≤ E ∧ b ≤ E ∧ 10*m ≤ E := by
  have hh := w.spare
  rw [add_mul] at hh
  have := w.rate
  omega

theorem block (hs : s ≤ l) : Block D F (j-s) r b :=
  w.hist.block w.toSetting w.book w.gap hs

theorem size (hs : s ≤ l) :
    cnt (panel D F j s) ≤ 2*r ∧ r ≤ cnt (panel D F j s) + 2*b :=
  ⟨(cnt_mono fun _ h => sealed_layer h).trans (w.block hs).top,(w.block hs).many⟩

theorem cap (hs : s ≤ l) : cnt (layer F (j-s)) ≤ r+E := by
  have hh := w.hist
  have ht := tail_after w.book.front hh hs
    (hh.lower w.toSetting w.book w.gap hs) (show 1 ≤ 3 by decide)
  have := Nat.mul_le_mul_right b hs
  have := w.fees
  unfold layer
  omega

theorem segment_size (hs : 1 ≤ s) (hs' : s ≤ l) :
    (s-1)*r ≤ cnt (tailSet F (j-1) (s-1)) + E ∧
    cnt (tailSet F (j-1) (s-1)) ≤ (s-1)*r+E := by
  have h1 := w.hist.lower w.toSetting w.book w.gap hs'
  have h2 := w.hist.tail s (by omega)
  have h3 := w.hist.lower w.toSetting w.book w.gap (show 1 ≤ l by omega)
  have h4 := w.hist.tail 1 (by omega)
  have f := w.book.front
  have ha := f.size_tail (j-1) (s-1)
  rw [Nat.sub_sub,show 1+(s-1) = s by omega] at ha
  have := f.size_tail j 1
  have := f.size_tail j s
  have := Nat.mul_le_mul_right b hs'
  have := w.fees
  rw [Nat.sub_mul,one_mul]
  omega

end Band

end CH.Wide
