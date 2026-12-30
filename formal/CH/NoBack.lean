module

public import CH.FastPrefix

/-!
Near the beginning of the new list, a minimum next layer cannot
send edges back into its prefix. The same exclusion persists through
the rest of the short segment.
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

omit [Fintype V] in
theorem pull_to (h : Consecutive D F) (hi : 2 ≤ i) (hij : i ≤ j)
    (hx : layer F j x) : ∃ y, layer F i y ∧ Near D (j-i) y x := by
  induction j,hij using Nat.le_induction generalizing x with
  | base => exact ⟨x,hx,Near.self ..⟩
  | succ j h1 ih =>
    obtain ⟨z,hz,e⟩ := h j (by omega) x hx
    obtain ⟨y,hy,w⟩ := ih hz
    exact ⟨y,hy,(w.step e).mono (by omega)⟩

variable (o : Opt D m g r a d) (f : CloseList D R F m g r a)
include o f

theorem all_exits (h : Achieves D F m g r a i)
    (hx : minimumRows D F i d x) (hy : layer F (i+1) y) : D x y := by
  let Y := layer F (i+1)
  have h1 : cnt (D x) ≤ rowCnt D (sealed D F i) x + rowCnt D Y x := by
    apply cnt_cover
    intro z e
    have he := f.book.sealed_next (Or.inl (by have := h.1.pos; omega)) hx.1 e
    exact he.imp (fun h => ⟨h,e⟩) (fun h => ⟨h,e⟩)
  have hh : cnt Y ≤ rowCnt D Y x := by
    have := o.deg x
    have := o.split
    have := hx.2
    have he : cnt Y = a := h.2
    omega
  exact (cnt_eq_of_subset (fun _ h => h.1) hh hy).2

theorem early_hit (h : Achieves D F m g r a i) (hi : i ≤ earlyLimit m)
    (hx : F i x) : Hit D (minimumRows D F i d) (g-margin m) x := by
  have c := o.toSetting.toScale
  have hl := c.large
  have ht := c.early_time
  have he := c.times
  rcases Front.cover F i 1 hx with hp|hp
  · exact target_mono (old_hit o f h hi hp) (by omega)
  by_cases hs : sealed D F i x
  · exact (top_little o f.book h).quick hs (low_ceiling o f.book h)
  have hb := initial_band o f.book h.1
  have hroom : RoomAt F i g r (buffer m) := by
    simpa using hb.hist.room o.toSetting f.book c.middle (Nat.zero_le _)
  obtain ⟨y,hy,w⟩ := (f.book.seal o.toSetting c.middle hroom
    (Or.inl (by have := h.1.pos; omega))).2 x hp hs
  obtain ⟨z,hz,w'⟩ := old_hit o f h hi hy
  have hh : cnt (layer F i) ≤ r+fee m := by simpa using h.1.tail 1 (by omega)
  exact ⟨z,hz,(w.append w').mono (by omega)⟩

theorem no_return (h : Achieves D F m g r a i) (hij : i < j) (hj : j ≤ earlyLimit m)
    (hx : layer F j x) (he : D x y) : ¬ F i y := by
  intro hy
  have hp := h.1.pos
  obtain ⟨z,hz,k,hk,hk'⟩ := pull_to f.consec (show 2 ≤ i+1 by omega) hij hx
  obtain ⟨w,hw,l,hl,hl'⟩ := early_hit o f h (by omega) hy
  have := o.toSetting.toScale.early_time
  exact o.girth (l+1+(k+1)) (by omega) (by omega) y
    ((hl'.append (.step (all_exits o f h hw hz) (.nil _))).append
      (hk'.append (.step he (.nil _))))

theorem all_sealed (h : Achieves D F m g r a (j-1)) (hj : j ≤ earlyLimit m)
    (hx : layer F j x) : sealed D F j x := by
  have hp := h.1.pos
  refine ⟨layer F j,hx,fun _ h => h,?_⟩
  intro y z hy e hz
  exact ⟨hz,no_return o f h (by omega) hj hy e⟩

end CH.Wide
