module

public import CH.NewList

/-!
A loss near the start produces at least g marked vertices. Each has a
large positive ball if no admissible interior step loses a vertex.
-/
@[expose] public section

namespace CH.Wide
open Finset
open scoped Classical
open Front Reverse

variable {V : Type} [Fintype V] {D R : V → V → Prop} {F : ℕ → V → Prop}
  {m g r d i j k a u b t p : ℕ} {S P Q X : V → Prop}
variable {n v l h e s : ℕ} {Y Z A B : V → Prop} {x y : V}
def flagged (D : V → V → Prop) (m r : ℕ) (x : V) :=
  ∃ S Y : V → Prop, low D S m x ∧ cnt S ≤ 2*r ∧ r ≤ cnt S + 2*fee m ∧
    (∀ z, S z → 1 ≤ rowCnt D S z) ∧ cnt Y ≤ r ∧
    ∀ z y, S z → D z y → S y ∨ Y y

theorem pay_layer (c : Setting D m g r) (q : Book D R F m r)
    (h : 2 ≤ j ∨ R = D) (hb : Block D F j r (cost m))
    (ht : cnt (layer F (j+1)) < r) :
    g ≤ cnt (fun z => layer F j z ∧ flagged D m r z) := by
  let S := sealed D F j
  let Y := layer F (j+1)
  have hs : cnt S ≤ 2*r := (cnt_mono fun _ hx => sealed_layer hx).trans hb.top
  have hmin (x) (hx : S x) : 1 ≤ rowCnt D S x :=
    q.min_internal c h (by omega) x hx
  have hl : Little D S m g r 1 := ⟨c.toScale,c.girth,hb.ne,hs,by decide,hmin⟩
  have hh := hl.count_low
  rw [mul_one] at hh
  apply le_trans (show g ≤ cnt (low D S m) by omega)
  have hmany := hb.many
  have htime := c.toScale.times
  apply cnt_mono
  intro x hx
  exact ⟨sealed_layer hx.1,S,Y,hx,hs,by unfold S; omega,hmin,ht.le,
    fun z y hz e => q.sealed_next h hz e⟩


theorem reward (c : Setting D m g r) (safe : Safe D m g r r)
    (hx : flagged D m r x) (hi : g/2-1 ≤ i) (hi' : i ≤ g/2) :
    i*r+g/3 ≤ cnt (Short D i x) := by
  obtain ⟨S,Y,hx,hs,hl,hmin,hy,hr⟩ := hx
  let Z := fun z => D x z ∧ ¬ S z
  have hZY (z) (hz : Z z) : Y z := (hr x z hx.1 hz.1).resolve_left hz.2
  have hdis (z) (hz : S z) : ¬Z z := fun h => h.2 hz
  have hz : cnt Z ≤ r := (cnt_mono hZY).trans hy
  have hsz := c.toScale.short_times
  have ht := c.toScale.times
  have hg := c.toScale.large
  have hz' : r ≤ cnt Z + width m := by
    have h0 : cnt (D x) ≤ cnt Z + rowCnt D S x := by
      apply cnt_cover
      intro z e
      by_cases h : S z
      · exact Or.inr ⟨h,e⟩
      exact Or.inl ⟨e,h⟩
    have := c.deg x
    have := hx.2
    omega
  have hq := restart c ⟨x,hx.1⟩ hr hZY (by omega)
  have he := fresh_start (D := D) c.toScale (le_refl r) hl (show r ≤ cnt Z+10*m+width m by omega) hdis
  have h2 : cnt (fresh D S Z 2) = cnt S+cnt Z := by rw [fresh_two,cnt_disjoint S Z hdis]
  have hh := hq.boost c safe le_rfl (show 2 ≤ 2 by decide) (by omega)
    (show cnt S+cnt Z-2*r ≤ r by omega) (by omega) he.1 he.2
    (show 2 ≤ i+1 by omega) (by unfold initLen at ht; omega)
  have hloc := internal_gain c.girth hmin hx.1 (show 1 ≤ i by omega)
    (by have := hx.2; omega)
  let B := fun z => fresh D S Z (i+1) z ∧ ¬ S z
  have hplus : cnt B + cnt S = cnt (fresh D S Z (i+1)) :=
    cnt_sub _ _ fun _ h => ⟨by omega,Or.inl h⟩
  have hs' (z) (hz : B z) : Short D i x z := by
    obtain ⟨y,hy,k,hk,w⟩ := beyond hz.1 hz.2
    exact ⟨k+1,by omega,by omega,.step hy.1 w⟩
  have ht' : cnt B + cnt (fun z => S z ∧ Short D i x z) ≤ cnt (Short D i x) :=
    cnt_disjoint_le hs' (fun _ h => h.2) (fun _ h e => h.2 e.1)
  rw [Nat.succ_mul i r] at hh
  omega

end CH.Wide
