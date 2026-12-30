module

public import CH.TightList

/-!
Keep vertices one at a time whenever they can reach a preceding
level. The two-mark inequality stops the construction before step 200.
-/
@[expose] public section

namespace CH.Reverse
open Finset
open scoped Classical

open Front
variable {V : Type} [Fintype V] {D : V → V → Prop} {F : ℕ → V → Prop}
  {g r j : ℕ} {T U C : V → Prop}

structure Local (F : ℕ → V → Prop) (g r j : ℕ) : Prop where
  pos : 1 ≤ j
  hi : 100*j ≤ 64*g
  size : cnt (F j) ≤ (j+2)*r
  level : cnt (layer F j) ≤ r+100
  tail : cnt (tailSet F j 3) ≤ 5*r

def Holds (D : V → V → Prop) (C U : V → Prop) :=
  ∀ x, U x → ∃ y, D x y ∧ (C y ∨ U y)

theorem stop (D : V → V → Prop) (C T : V → Prop) (a : ℕ) :
    ∃ U : V → Prop, (∀ x, U x → T x) ∧ Holds D C U ∧ cnt U ≤ a ∧
      (cnt U = a ∨ ∀ x, T x → ¬U x → ∀ y, D x y → ¬(C y ∨ U y)) := by
  induction a with
  | zero =>
    exact ⟨fun _ => False,by simp,by simp [Holds],by simp [cnt],Or.inl (by simp [cnt])⟩
  | succ a ih =>
    obtain ⟨U,hs,hk,hc,hh⟩ := ih
    by_cases h : ∀ x, T x → ¬U x → ∀ y, D x y → ¬(C y ∨ U y)
    · exact ⟨U,hs,hk,by omega,Or.inr h⟩
    have he := hh.resolve_right h
    push Not at h
    obtain ⟨x,hx,hx',y,e,hy⟩ := h
    refine ⟨fun z => U z ∨ z = x,?_,?_,by rw [cnt_insert hx',he],Or.inl ?_⟩
    · rintro z (hz|rfl)
      · exact hs z hz
      · exact hx
    · rintro z (hz|rfl)
      · obtain ⟨w,hw,h'⟩ := hk z hz
        exact ⟨w,hw,h'.imp_right (fun hu => Or.inl hu)⟩
      · exact ⟨y,e,hy.imp_right (fun hu => Or.inl hu)⟩
    · rw [cnt_insert hx',he]

theorem Hyp.no_keep (h : Hyp D g r) (f : Front D 2 F) (hj : Local F g r j)
    (hs : ∀ x, U x → layer F j x)
    (hk : Holds D (F (j-1)) U) (hc : cnt U ≤ 200)
    (hbig : cnt U = 200 ∨ ∀ x, layer F j x → U x) : False := by
  let P := fun x => F (j-1) x ∨ U x
  have sub (x) (hx : P x) : F j x :=
    hx.elim (fun hx' => f.incl (Nat.sub_le _ _) hx') (fun hu => (hs x hu).1)
  have hne : ∃ x, P x := by
    rcases hbig with h1|h1
    · exact (cnt_iff.mp (show 0 < cnt U by omega)).imp fun _ hx => Or.inr hx
    obtain ⟨x,hx⟩ := nonempty f hj.pos
    exact ⟨x,(Front.cover F j 1 hx).imp_right (h1 x)⟩
  have hcost : cnt (fun x => layer F j x ∧ ¬ U x) + 100 ≤ r := by
    have hl := h.large
    have hr := h.lower
    rcases hbig with he|he
    · have := cnt_sub _ _ hs
      have := hj.level
      omega
    · rw [cnt_empty (fun x hx => hx.2 (he x hx.1))]
      omega
  have hl := h.large
  have hr := h.lower
  have hu := h.upper
  have hi := hj.hi
  have ha : cnt (tailSet F j 2) ≤ 5*r :=
    (cnt_mono (f.incl_tail (k := 2))).trans hj.tail
  apply h.budget (b := j+2) (t := 100) (p := 1) (m := 60*g) (z := 200000)
    P (tailSet F j 3) (tailSet F j 2) U hne (by omega) ((cnt_mono sub).trans hj.size)
    (by have := hj.tail; omega) (by decide) (by decide) (by omega) (by omega) (by omega)
    (fun z hz => f.incl_tail z (hs z hz)) (f.incl_tail (k := 2))
    (fun x z hx _ e hz => f.prev_tail x z (sub x hx) e (hs z hz))
    (fun x z hx _ e hz => f.prev_tail x z (sub x hx) e hz)
  · intro x hx hn
    have ho := (Front.cover F j 2 (sub x hx)).resolve_right hn
    exact (h.deg x).trans (cnt_mono fun z e => ⟨Or.inl (f.prior (j := j) (k := 1) ho e),e⟩)
  · intro x hx _ hn
    have ho : F (j-1) x := hx.resolve_right hn
    have hb : cnt (D x) ≤ rowCnt D P x + cnt (fun z => layer F j z ∧ ¬ U z) := by
      apply row_cover
      intro z e
      rcases Front.cover F j 1 (f.prior (j := j) (k := 0) ho e) with hz|hz
      · exact Or.inl (Or.inl hz)
      by_cases h' : U z
      · exact Or.inl (Or.inr h')
      · exact Or.inr ⟨hz,h'⟩
    have := h.deg x
    omega
  · intro x _ hx
    obtain ⟨z,e,hz⟩ := hk x hx
    exact cnt_pos (x := z) ⟨hz,e⟩

structure Piece (D : V → V → Prop) (F : ℕ → V → Prop) (j : ℕ) (S : V → Prop) : Prop where
  ne : ∃ x, S x
  sub : ∀ x, S x → layer F j x
  size : cnt (layer F j) ≤ cnt S + 200
  stay : ∀ x y, S x → D x y → F j y → S y

theorem Hyp.piece (h : Hyp D g r) (f : Front D 2 F) (hj : Local F g r j) :
    ∃ S, Piece D F j S := by
  obtain ⟨U,hs,hk,hc,hh⟩ := stop D (F (j-1)) (layer F j) 200
  have hend := hh.resolve_left (fun he => h.no_keep f hj hs hk hc (Or.inl he))
  let S := fun x => layer F j x ∧ ¬ U x
  have H : cnt S + cnt U = cnt (layer F j) := cnt_sub _ _ hs
  refine ⟨S,?_,fun _ hx => hx.1,by omega,?_⟩
  · by_contra! hn
    exact h.no_keep f hj hs hk hc (Or.inr fun x hx => by
      by_contra hh'
      exact hn x ⟨hx,hh'⟩)
  · intro x y hx e hy
    have := hend x hx.1 hx.2 y e
    exact ⟨⟨hy,fun he => this (Or.inl he)⟩,fun he => this (Or.inr he)⟩

theorem Hyp.returns (h : Hyp D g r) (f : Front D 2 F) (hj : Local F g r j)
    (hs : ∀ x, U x → layer F j x)
    (hk : ∀ x, U x → ∃ y, D x y ∧ F (j-1) y) : cnt U ≤ 200 := by
  obtain ⟨S,hS⟩ := h.piece f hj
  have hd : ∀ x, U x → ¬ S x := by
    intro x hx ht
    obtain ⟨y,e,hy⟩ := hk x hx
    exact (hS.sub y (hS.stay x y ht e (f.incl (Nat.sub_le _ _) hy))).2 hy
  have := cnt_disjoint_le hs hS.sub hd
  have := hS.size
  omega

end CH.Reverse
