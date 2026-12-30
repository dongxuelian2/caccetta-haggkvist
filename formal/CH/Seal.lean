module

public import CH.Levels

/-!
The largest subset of a layer from which there is no return to an
earlier level without leaving the prefix. A small retained set bounds
the exceptional vertices and the length of the return paths.
-/
@[expose] public section

namespace CH.Wide
open Finset
open scoped Classical
open Front Reverse

variable {V : Type} [Fintype V] {D R : V → V → Prop} {F : ℕ → V → Prop}
  {m g r d i j k a u b t p : ℕ} {S P Q X : V → Prop}
variable {n v l h e s : ℕ} {Y Z A B : V → Prop} {x y : V}
variable {U : V → Prop}

def sealed (D : V → V → Prop) (F : ℕ → V → Prop) (j : ℕ) (x : V) :=
  ∃ S : V → Prop, S x ∧ (∀ y, S y → layer F j y) ∧
    ∀ y z, S y → D y z → F j z → S z

omit [Fintype V] in
theorem sealed_layer (hx : sealed D F j x) : layer F j x := by
  obtain ⟨_,hx,h,_⟩ := hx
  exact h _ hx

omit [Fintype V] in
theorem sealed_step (hx : sealed D F j x) (e : D x y) (hy : F j y) :
    sealed D F j y := by
  obtain ⟨S,hx,h,hs⟩ := hx
  exact ⟨S,hs x y hx e hy,h,hs⟩

theorem Book.sealed_next (q : Book D R F m r) (h : 2 ≤ j ∨ R = D)
    (hx : sealed D F j x) (e : D x y) : sealed D F j y ∨ layer F (j+1) y :=
  (q.next h (sealed_layer hx) e).imp_left (sealed_step hx e)

structure RoomAt (F : ℕ → V → Prop) (j g r u : ℕ) : Prop where
  pos : 1 ≤ j
  size : cnt (F j) + u*r ≤ g*r
  suffix : cnt (tailSet F j 3) ≤ 5*r
  top : 100*(cnt (layer F j)-r) ≤ u

theorem Book.no_keep (q : Book D R F m r) (c : Setting D m g r)
    (w : Gap m g r u b) (z : RoomAt F j g r u)
    (hplain : 3 ≤ j ∨ R = D)
    (hs : ∀ x, U x → layer F j x) (hk : Holds D (F (j-1)) U)
    (hc : cnt U = cnt (layer F j)-r+b) : False := by
  have f := q.front
  let P := fun x => F (j-1) x ∨ U x
  have sub (x) (hx : P x) : F j x :=
    hx.elim (fun hx' => f.incl (Nat.sub_le _ _) hx') (fun hu => (hs x hu).1)
  have hne : ∃ x, P x :=
    (cnt_iff.mp (show 0 < cnt U by have := w.pos; omega)).imp fun _ hx => Or.inr hx
  have hcost : cnt (fun x => layer F j x ∧ ¬ U x) + b ≤ r := by
    have := cnt_sub _ _ hs
    omega
  have hr := c.lower
  have hu := w.hi
  have hl := w.lo
  have hw := w.spare
  have ht := z.suffix
  have ha : cnt (tailSet F j 2) ≤ 5*r :=
    (cnt_mono (f.incl_tail (k := 2))).trans ht
  have he : 32*cnt (tailSet F j 3) ≤ u*(r-width m) := by
    have hh := Nat.mul_le_mul_right (r-width m) hl
    omega
  apply no_cut (r := r-width m) (sub_girth c.girth q.sub)
    P (tailSet F j 3) (tailSet F j 2) U hne hl hu (by omega) w.pos
    (show 0 < 1 by decide) (w.budget c.toScale
      ((Nat.add_le_add_right (cnt_mono sub) _).trans z.size))
    he (by have := w.pay; omega) (by have := z.top; omega)
    (fun v hv => f.incl_tail v (hs v hv)) (f.incl_tail (k := 2))
    (fun x v hx _ e hv => f.prev_tail x v (sub x hx) e (hs v hv))
    (fun x v hx _ e hv => f.prev_tail x v (sub x hx) e hv)
  · intro x hx hn
    have ho := (Front.cover F j 2 (sub x hx)).resolve_right hn
    exact (q.rows x).trans (cnt_mono fun z e => ⟨Or.inl (f.prior (j := j) (k := 1) ho e),e⟩)
  · intro x hx hm hn
    have ho : F (j-1) x := hx.resolve_right hn
    have hfull (y) (e : D x y) : R x y := by
      rcases hplain with h|rfl
      · exact q.intact x y (fun he' => hm.2 (f.incl (by omega) he')) e
      exact e
    have hb : cnt (D x) ≤ rowCnt R P x + cnt (fun z => layer F j z ∧ ¬ U z) := by
      apply cnt_cover
      intro z e
      have he' := hfull z e
      rcases Front.cover F j 1 (f.prior (j := j) (k := 0) ho he') with hz|hz
      · exact Or.inl ⟨Or.inl hz,he'⟩
      by_cases h' : U z
      · exact Or.inl ⟨Or.inr h',he'⟩
      exact Or.inr ⟨hz,h'⟩
    have := c.deg x
    omega
  intro x _ hx
  obtain ⟨y,e,hy⟩ := hk x hx
  have h : 2 ≤ j ∨ R = D := hplain.imp_left (by omega)
  exact cnt_pos (x := y) ⟨hy,q.full h (hs _ hx) e⟩

theorem Book.seal (q : Book D R F m r) (c : Setting D m g r)
    (w : Gap m g r u b) (z : RoomAt F j g r u)
    (hplain : 3 ≤ j ∨ R = D) :
    cnt (layer F j) ≤ cnt (sealed D F j) + (cnt (layer F j)-r+b) ∧
    ∀ x, layer F j x → ¬sealed D F j x →
      Hit D (F (j-1)) (cnt (layer F j)-r+b) x := by
  obtain ⟨U,hs,hk,hc,hh⟩ := stop D (F (j-1)) (layer F j) (cnt (layer F j)-r+b)
  have hend := hh.resolve_left (q.no_keep c w z hplain hs hk)
  let S := fun x => layer F j x ∧ ¬ U x
  have hS (x) (hx : S x) : sealed D F j x := by
    refine ⟨S,hx,fun _ h => h.1,?_⟩
    intro y v hy e hv
    have := hend y hy.1 hy.2 v e
    exact ⟨⟨hv,fun he => this (Or.inl he)⟩,fun he => this (Or.inr he)⟩
  have hU (x) (hx : layer F j x) (hn : ¬ sealed D F j x) : U x :=
    Classical.byContradiction (fun h => hn (hS x ⟨hx,h⟩))
  constructor
  · exact (cnt_cover (P := sealed D F j) (Q := U)
      (fun x hx => or_iff_not_imp_left.mpr (hU x hx))).trans (Nat.add_le_add_left hc _)
  intro x hx hn
  let A := fun y => F (j-1) y ∨ U y
  have h1 : cnt (fun y => A y ∧ ¬ F (j-1) y) ≤ cnt U :=
    cnt_mono fun _ e => e.1.resolve_left e.2
  refine small_hit c.girth (d := 1) (S := A) (Or.inr (hU x hx hn)) ?_ ?_ (by omega)
  · intro y hy hny
    obtain ⟨v,e,hv⟩ := hk y (hy.resolve_left hny)
    exact cnt_pos (x := v) ⟨hv,e⟩
  have := z.top
  have := w.hi
  have := w.lo
  have := w.spare
  omega

structure Block (D : V → V → Prop) (F : ℕ → V → Prop) (j r b : ℕ) : Prop where
  many : r ≤ cnt (sealed D F j) + 2*b
  top : cnt (layer F j) ≤ 2*r
  ne : ∃ x, sealed D F j x

theorem Book.block (q : Book D R F m r) (c : Setting D m g r)
    (w : Gap m g r u b) (z : RoomAt F j g r u)
    (hplain : 3 ≤ j ∨ R = D) (hl : r ≤ cnt (layer F j)+b) : Block D F j r b := by
  have hh := (q.seal c w z hplain).1
  have := z.top
  have := w.hi
  have := w.lo
  have := w.spare
  have := c.lower
  exact ⟨by omega,by omega,cnt_iff.mp (by omega)⟩

theorem Book.min_internal (q : Book D R F m r) (c : Setting D m g r)
    (hfull : 2 ≤ j ∨ R = D) (he : cnt (layer F (j+1))+d ≤ r)
    (x) (hx : sealed D F j x) : d ≤ rowCnt D (sealed D F j) x := by
  have hh : cnt (D x) ≤ rowCnt D (sealed D F j) x + cnt (layer F (j+1)) :=
    row_cover fun y e => q.sealed_next hfull hx e
  have := c.deg x
  omega

theorem Block.loss (hh : Block D F j r b) (q : Book D R F m r)
    (c : Setting D m g r) (hfull : 2 ≤ j ∨ R = D) :
    r ≤ cnt (layer F (j+1))+10*m := by
  have hs : cnt (sealed D F j) ≤ 2*r :=
    (cnt_mono (fun _ hx => sealed_layer hx)).trans hh.top
  obtain ⟨x,hx,hx'⟩ := c.toScale.tiny_row c.girth hh.ne hs
  have h1 : cnt (D x) ≤ rowCnt D (sealed D F j) x + cnt (layer F (j+1)) :=
    row_cover fun y e => q.sealed_next hfull hx e
  have := c.deg x
  omega

end CH.Wide
