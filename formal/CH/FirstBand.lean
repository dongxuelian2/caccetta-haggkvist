module

public import CH.ExitSet

/-!
From any occurrence of the largest loss construct a fresh list with
a bound at its far end. The number of low rows is retained in the bound.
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

def err (m : ℕ) := 100000*m^28

omit o in
theorem Scale.error (c : Scale m g r) :
    fee m+(window m+2)*fee m ≤ err m ∧ 100*err m ≤ buffer m ∧
    10*m ≤ fee m ∧ 50*m+4 ≤ window m := by
  have := c.gap 28 29 (by decide)
  have := c.gap 4 28 (by decide)
  have := c.jump 4 (by decide)
  have := c.jump 24 (by decide)
  have := c.mp
  rw [add_mul,window_fee]
  unfold err buffer fee window
  omega

theorem initial_band (q : Book D R F m r) (h : Eligible F m g r j) :
    Band D R F m g r j (window m) (buffer m) (fee m) (fee m) (err m) := by
  have c := o.toSetting.toScale
  have := c.error
  have := c.times
  exact ⟨o.toSetting,q,c.middle,h,by omega,by omega,by omega,by omega⟩

theorem top_little (q : Book D R F m r) (h : Achieves D F m g r a j) :
    Little D (sealed D F j) m g r d := by
  have hs := h.1.block o.toSetting q
  have hc := o.split
  have hj := h.1.pos
  have he := h.2
  exact ⟨o.toSetting.toScale,o.girth,hs.ne,
    (cnt_mono (fun _ e => sealed_layer e)).trans hs.top,o.dp,
    q.min_internal o.toSetting (Or.inl (by omega)) (by omega)⟩

theorem weak_aim (q : Book D R F m r) (h : Achieves D F m g r a j) :
    let L := low D (sealed D F j) m
    Aim D F j (sends D L m) g r (cnt L - 4*buffer m) := by
  intro L
  have c := o.toSetting.toScale
  have ht := c.times
  have hL : g ≤ cnt L := by
    have hh : (g-1)*d < cnt L := (top_little o q h).count_low
    have he := Nat.mul_le_mul_left (g-1) (show 1 ≤ d from o.dp)
    rw [mul_one] at he
    omega
  have hsub (x) (hx : L x) : layer F j x := sealed_layer hx.1
  have hu : cnt (layer F j) ≤ r+fee m := by
    have hh := h.1.tail 1 (by omega)
    rwa [one_mul] at hh
  constructor
  · omega
  · have := cnt_mono hsub; omega
  intro x hx hn
  have hh := aim_count q o.toSetting (by have := h.1.pos; omega) hsub hx
  unfold sends at hn
  omega

structure Prepared (D R : V → V → Prop) (F : ℕ → V → Prop) (m r a : ℕ) : Prop where
  book : Book D R F m r
  consec : Consecutive D F
  one : a ≤ cnt (F 1) + buffer m
  two : 2*a ≤ cnt (F 2) + buffer m

theorem first_band (q : Book D R F m r) (h : Achieves D F m g r a j) :
    ∃ R' F', Prepared D R' F' m r a ∧
      cnt (F' (g-window m)) + cnt (low D (sealed D F j) m) ≤
        (g-window m)*r + 5*buffer m := by
  let S := sealed D F j
  let L := low D S m
  let Y := layer F (j+1)
  let Z := retained D L Y m
  have c := o.toSetting.toScale
  have bnd := initial_band o q h.1
  have p := weak_aim o q h
  have he : cnt Y = a := h.2
  have hs := top_little o q h
  have hr := o.split
  have hrow (x y) (hx : S x) (e : D x y) : S y ∨ Y y :=
    q.sealed_next (Or.inl (by have := h.1.pos; omega)) hx e
  have hy : cnt Y ≤ cnt Z + width m :=
    few_discarded o.toSetting hs.size (by omega) hrow
  have hnew := restart o.toSetting hs.ne hrow (Z := Z) (fun _ e => e.1) hy
  have hdis (x) (hx : S x) : ¬ Z x := by
    intro hz
    have hn : ¬ F j x := by simpa only [Nat.add_sub_cancel] using hz.1.2
    exact hn (sealed_layer hx).1
  have h1 := h.1.block o.toSetting q
  have h2 := fresh_start (S := S) (Z := Z) (D := D) c (show a ≤ r by omega)
    h1.many (by have := o.du; omega) hdis
  refine ⟨_,_,⟨hnew,fresh_consecutive hnew,h2.1,h2.2⟩,?_⟩
  have ht : (window m-1)*r + (cnt L-4*buffer m) + cnt (fresh D S Z (g-window m)) ≤
      Fintype.card V + 8*err m :=
    bnd.short_aim p (fun _ hx _ hy => sends_two hx hy) (fun _ hx => sealed_layer hx)
  have hg := c.times
  have herr := c.error
  have hN := o.size
  have hmul : (g-window m)*r + (window m-1)*r = (g-1)*r := by
    rw [← add_mul]
    congr 1
    unfold initLen at hg
    omega
  change cnt (fresh D S Z (g-window m)) + cnt L ≤ _
  omega

end CH.Wide
