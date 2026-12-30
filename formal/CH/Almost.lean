module

public import CH.FirstBand

/-!
Using the end bound twice: first to control low rows at every maximum
loss, then to bound each early prefix from both sides.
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
variable (o : Opt D m g r a d)
include o

theorem ordinary_floor (h : Prepared D R F m r a) (hi : i+window m ≤ g) :
    i*a ≤ cnt (F i)+20*m^30 := by
  have c := o.toSetting.toScale
  have ht := c.short_times
  by_cases h2 : 2 ≤ i
  · have hh := h.book.boost o.toSetting o.safe (by have := o.split; omega)
      (show 2 ≤ 2 by decide) (by have := c.large; omega) (Nat.zero_le _) h.two h.one h.two h2 hi
    exact hh
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · simp
  rw [one_mul]
  have := h.one
  omega

theorem low_ceiling (q : Book D R F m r) (h : Achieves D F m g r a j) :
    cnt (low D (sealed D F j) m) ≤ g*d + tol m := by
  obtain ⟨R',F',h',hs⟩ := first_band o q h
  have ht := o.toSetting.toScale.times
  unfold initLen at ht
  have hh := ordinary_floor o h' (show g-window m + window m ≤ g by omega)
  have hmul : (g-window m)*r ≤ (g-window m)*a + g*d := by
    rw [← o.split,mul_add]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
  have := o.toSetting.toScale.short_times
  unfold tol
  omega

structure CloseList (D R : V → V → Prop) (F : ℕ → V → Prop) (m g r a : ℕ)
    : Prop extends Prepared D R F m r a where
  lower : ∀ i, i ≤ g/2+1 → i*a ≤ cnt (F i)+20*m^30
  upper : ∀ i, 2 ≤ i → i ≤ g/2+1 → cnt (F i) ≤ i*a + 40*m^30

theorem close_list (q : Book D R F m r) (h : Achieves D F m g r a j) :
    ∃ R' F', CloseList D R' F' m g r a := by
  obtain ⟨R',F',h',hs⟩ := first_band o q h
  have c := o.toSetting.toScale
  have hg := c.large
  have ht := c.times
  have hl := c.short_times
  have hpos := c.mp
  have hr := o.split
  have hlow := (top_little o q h).count_low
  have he : (g-window m)*r = (g-window m)*a + (g-window m)*d := by rw [← hr,mul_add]
  have hh : cnt (F' (g-window m)) ≤ (g-window m)*a + 5*buffer m := by
    have := Nat.mul_le_mul_right d (show g-window m ≤ g-1 by omega)
    omega
  unfold initLen at ht
  refine ⟨R',F',h',fun i hi => ordinary_floor o h' (by omega),?_⟩
  intro i hi hi'
  by_contra! hn
  have hfee : 40*m^30 ≤ r := by have := c.lower; omega
  have hb := h'.book.boost o.toSetting o.safe (by omega) hi hi' hfee
    (by omega) h'.one h'.two (show i ≤ g-window m by omega) (by omega)
  have := pow_pos hpos 30
  omega

end CH.Wide
