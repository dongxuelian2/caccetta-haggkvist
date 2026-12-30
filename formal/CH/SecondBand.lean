module

public import CH.ExactTail

/-!
The second use of the reverse count starts at two selected indices.
The outermost layer now supplies the exact number of low rows.
-/
@[expose] public section

namespace CH.Wide
open Finset
open scoped Classical
open Front Reverse

variable {V : Type} [Fintype V] {D R : V → V → Prop} {F : ℕ → V → Prop}
  {m g r d i j k a u b t : ℕ} {S P Q X : V → Prop}
variable {n v l h e s : ℕ} {Y Z A B : V → Prop} {x y : V}
variable {E z : ℕ} {C : V → Prop}
def reachOne (D : V → V → Prop) (A : V → Prop) (x : V) :=
  ∃ y, A y ∧ D x y

abbrev towards (D : V → V → Prop) (F : ℕ → V → Prop) (j d : ℕ) :=
  reachOne D (minimumRows D F j d)

structure Pair (D R : V → V → Prop) (F : ℕ → V → Prop) (m g r a d i j : ℕ)
    : Prop extends Opt D m g r a d where
  list : CloseList D R F m g r a
  first : Selected D F m g r a i
  last : Selected D F m g r a j
  apart : i+spanLen m ≤ j

variable (p : Pair D R F m g r a d i j)
include p

theorem Pair.times : 10 ≤ i ∧ i+buffer m+50*m+10 ≤ j ∧
    j+2 ≤ earlyLimit m ∧ j+window m ≤ g := by
  have := p.first.lo
  have := p.last.hi
  have := p.apart
  have ht := p.toOpt.toSetting.toScale.early_time
  unfold initLen at ht
  unfold earlyLimit at *
  omega

theorem Pair.last_eq : cnt (layer F j) = a := by
  have h := p.last.left.2
  rwa [Nat.sub_add_cancel (show 1 ≤ j by have := p.times; omega)] at h

theorem Pair.band : Band D R F m g r j (j-i) (g/4) (cost m) 0 (10^9*m^31) := by
  have c := p.toOpt.toSetting.toScale
  have h1 := p.times
  have h2 := c.early_time
  have h3 := c.gap 31 32 (by decide)
  have h4 := c.lo
  have h5 := c.jump 31 (by decide)
  have hb : (j-i+2)*cost m ≤ 10^9*m^31 := by
    calc
      _ ≤ earlyLimit m * cost m := Nat.mul_le_mul_right _ (by omega)
      _ = 600000000*m^31 := by unfold earlyLimit spanLen cost; ring
      _ ≤ _ := by omega
  have h6 : History F g r j (j-i) (g/4) (cost m) 0 := by
    have := Nat.mul_le_mul_right (cost m) (show j-i ≤ j-i+2 by omega)
    exact ⟨by omega,place (early_size p.toOpt p.list (by omega)) (by omega),
      by omega,fun k hk => p.last.slope k (by omega)⟩
  exact ⟨p.toOpt.toSetting,p.list.book,c.early,h6,by omega,by omega,
    by unfold cost; omega,by omega⟩

theorem Pair.aim : Aim D F j (towards D F j d) g r (g-2*tol m) := by
  have c := p.toOpt.toSetting.toScale
  have := c.short_times
  have := p.lower
  refine ⟨by unfold tol; omega,by omega,?_⟩
  intro x hx hn
  let L := minimumRows D F j d
  have h0 : rowCnt D L x = 0 :=
    cnt_empty (fun y hy => hn ⟨y,hy.1,hy.2⟩)
  have hh : g ≤ cnt L + 2*tol m := target_size p.toOpt p.list p.last.mid
  have h1 := aim_count (L := L) p.list.book p.toOpt.toSetting (by have := p.times; omega)
    (fun _ he => sealed_layer he.1) hx
  have := p.last_eq
  have := p.split
  omega

theorem Pair.outer :
    (g-1)*d < cnt (reach D F j (towards D F j d) (j-i) 0) := by
  have ht := p.times
  have hg := p.toOpt.toSetting.toScale.short_times
  have hw := p.band
  have hc := (hw.reach_many p.aim (show 1 ≤ j-i-1 by omega) (by omega)).2
  let U := reach D F j (towards D F j d) (j-i-1) 0
  have hs (x) (hx : U x) : layer F (i+1) x := by
    have hh := sealed_layer hx.1
    rwa [show j-(j-i-1) = i+1 by omega] at hh
  have hh : g ≤ 2*cnt U := hc
  have hl := top_little p.toOpt p.list.book p.first.mid
  apply lt_of_lt_of_le hl.count_low
  apply cnt_mono
  intro x hx
  have hxx : panel D F j (j-i) x := by
    unfold panel
    rw [show j-(j-i) = i by omega]
    exact hx.1
  refine ⟨hxx,?_⟩
  by_contra hn
  let T := layer F (i+1)
  have hb : cnt (D x) ≤ rowCnt D (sealed D F i) x + cnt (fun y => T y ∧ ¬U y) := by
    apply row_cover
    intro y e
    refine (p.list.book.sealed_next (Or.inl (by omega)) hx.1 e).imp_right (fun h => ⟨h,?_⟩)
    intro hy
    exact hn (target_step hy.2 e (by omega))
  have he : cnt (fun y => T y ∧ ¬U y) + cnt U = cnt T := cnt_sub _ _ hs
  have hf : cnt T = a := p.first.mid.2
  have := p.split
  have := p.deg x
  have := hx.2
  have := p.toOpt.toSetting.toScale.large
  omega

end CH.Wide
