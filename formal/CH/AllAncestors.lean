module

public import CH.SecondBand

/-!
Every vertex in the intermediate layers reaches a minimum row quickly
enough. The vertices omitted by the panel argument cannot all be
successors of one row.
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

theorem find_level (f : Front D 2 F) (h : F j x) (hn : ¬ F i x) :
    ∃ t, i < t ∧ t ≤ j ∧ layer F t x := by
  let q := Nat.find (show ∃ k, F k x from ⟨j,h⟩)
  have hw : ∃ k, F k x := ⟨j,h⟩
  have hq : F q x := Nat.find_spec hw
  have hl : i < q := lt_of_not_ge fun he => hn (f.incl he hq)
  exact ⟨q,hl,Nat.find_min' hw h,hq,Nat.find_min hw (show q-1 < q by omega)⟩

omit [Fintype V] in
theorem finish_hit (h : Hit D (reachOne D A) i x) (hi : i+1 ≤ k) :
    Hit D A k x := by
  obtain ⟨y,⟨z,hz,e⟩,w⟩ := h
  exact ⟨z,hz,(w.step e).mono hi⟩

variable (p : Pair D R F m g r a d i j)
include p

theorem Pair.inside (hx : F (j-1) x) (hn : ¬F (i+1) x) :
    Hit D (minimumRows D F j d) (j-i) x := by
  let n := j-i-2
  let T := towards D F j d
  let A := minimumRows D F j d
  let Y := fun y => F (j-1) y ∧ ¬F (i+1) y
  have ht := p.times
  have hcap := p.toOpt.toSetting.toScale.short_times
  have hw := p.band
  have hb := hw.pack p.aim (show 40*m ≤ n by unfold n; omega) (by unfold n; omega)
  have htail : tailSet F (j-1) n = Y := by
    unfold tailSet
    rw [show j-1-n = i+1 by unfold n; omega]
  rw [htail] at hb
  have hpack : n*r ≤ cnt (fun y => Y y ∧ Hit D T n y) + 2*(10^9*m^31) := hb
  have h0 : cnt Y ≤ n*r + 10^9*m^31 := by
    have hh := hw.segment_size (show 1 ≤ n+1 by unfold n; omega) (by unfold n; omega)
    rw [Nat.add_sub_cancel,htail] at hh
    exact hh.2
  have he : cnt (fun y => Y y ∧ ¬Hit D T n y) ≤ 3*(10^9*m^31) := by
    have := cnt_split Y (Hit D T n)
    omega
  have hsz : g ≤ cnt A + 2*tol m := target_size p.toOpt p.list p.last.mid
  obtain ⟨v,hv,hv',hx'⟩ := find_level p.list.book.front hx hn
  have hbefore : Achieves D F m g r a (i+1) := p.first.right
  have hnr (y) (e : D x y) := no_return p.toOpt p.list hbefore hv (by omega) hx' e
  have hfx : ¬ F 1 x := fun h => hn (p.list.book.front.incl (by omega) h)
  by_contra hbad
  have hrow : cnt (D x) ≤ cnt (fun y => Y y ∧ ¬Hit D T n y) +
      cnt (fun y => layer F j y ∧ ¬ A y) := by
    apply cnt_cover
    intro y e
    have hy := p.list.book.front.prior (j := j) (k := 0) hx
      (p.list.book.intact x y hfx e)
    rcases Front.cover F j 1 hy with hy'|hy'
    · refine Or.inl ⟨⟨hy',hnr y e⟩,?_⟩
      intro h
      exact hbad (target_step (finish_hit h (show n+1 ≤ n+1 from le_rfl)) e
        (by unfold n; omega))
    exact Or.inr ⟨hy',fun ha =>
      hbad ⟨y,ha,1,by omega,.step e (.nil _)⟩⟩
  have := cnt_sub (layer F j) A (fun _ h => sealed_layer h.1)
  have := p.last_eq
  have := p.deg x
  have := p.split
  have := hw.small
  have := p.toOpt.toSetting.toScale.large
  unfold tol at hsz
  omega

theorem Pair.middle_hit (hx : F (j-1) x) (hn : ¬ F i x) :
    Hit D (minimumRows D F j d) (j-i) x := by
  have ht := p.times
  by_cases h : F (i+1) x
  · have hs : sealed D F (i+1) x :=
      all_sealed p.toOpt p.list (by rw [Nat.add_sub_cancel]; exact p.first.mid)
        (by omega) ⟨h,by rwa [Nat.add_sub_cancel]⟩
    have hp : panel D F j (j-i-1) x := by
      unfold panel
      rwa [show j-(j-i-1) = i+1 by omega]
    have hh := p.band.all_hit p.aim (show 1 ≤ j-i-1 by omega) (by omega)
      (le_refl _) (by omega) hp
    exact finish_hit hh (by omega)
  exact p.inside hx h

theorem Pair.exact_ancestors :
    (g-1)*d+(j-i-1)*a <
      cnt (fun x => F (j-1) x ∧ Hit D (minimumRows D F j d) (j-i) x) := by
  have ht := p.times
  have hh := selected_tail p.toOpt p.list p.first (show i ≤ j-1 by omega) (by omega)
  have ht' := p.list.book.front.size_tail (j-1) (j-i-1)
  rw [show j-1-(j-i-1) = i by omega] at ht'
  rw [show j-1-i = j-i-1 by omega] at hh
  let U := reach D F j (towards D F j d) (j-i) 0
  let W := tailSet F (j-1) (j-i-1)
  have hw (x) (hx : U x) : F i x := by
    have he := (sealed_layer hx.1).1
    rwa [show j-(j-i) = i by omega] at he
  have hn (x) (hx : W x) (hi : F i x) : False :=
    hx.2 (p.list.book.front.incl (by omega) hi)
  have hle : cnt U+cnt W ≤
      cnt (fun x => F (j-1) x ∧ Hit D (minimumRows D F j d) (j-i) x) := by
    apply cnt_disjoint_le
    · exact fun x hx => ⟨p.list.book.front.incl (by omega) (hw x hx),
        finish_hit hx.2 (by omega)⟩
    · exact fun x hx => ⟨hx.1,p.middle_hit hx.1 (hn x hx)⟩
    exact fun x hu hv => hn x hv (hw x hu)
  have h1 : (g-1)*d < cnt U := p.outer
  change cnt W + _ = _ at ht'
  omega

end CH.Wide
