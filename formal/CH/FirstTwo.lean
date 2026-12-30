module

public import CH.Ancestors

/-!
Estimates for the first two reverse distances. When the current
level also has minimum size there are g direct predecessors.
-/
@[expose] public section

namespace CH.Reverse
open Finset
open scoped Classical

open Front
variable {V : Type} [Fintype V] {D : V → V → Prop} {F : ℕ → V → Prop}
  {g r j : ℕ} {A : V → Prop}

local notation "U" => up D F j A
local notation "B" => layer F (j-1)
local notation "T" => layer F j
local notation "R" => fun y => layer F j y ∧ ¬A y

theorem Site.direct (s : Site F g r j) (h : Hyp D g r) (f : Front D 2 F)
    (ha : ∀ x, A x → T x) : r ≤ cnt (U 1) + cnt R + 20 := by
  by_contra! hn
  let P := fun x => F (j-1) x ∧ ¬ U 1 x
  have hl := h.large
  have hr := h.lower
  have hu := h.upper
  have hi := s.hi
  have hj : 4 ≤ j := by have := s.lo; unfold late at this; omega
  have hs (k) := s.prev_bound f k
  have hb (x) (hx : P x) : F (j-1) x := hx.1
  have he : ∃ x, P x := by
    obtain ⟨x,hx⟩ := nonempty f (show 1 ≤ j-1-1 by omega)
    exact ⟨x,f.incl (Nat.sub_le _ _) hx,fun h' => (up_base f ha x h').2 hx⟩
  have hfull (x) (hx : P x) (hm : ¬ tailSet F (j-1) 2 x) :
      r ≤ rowCnt D P x := by
    have he' := (Front.cover F (j-1) 2 hx.1).resolve_right hm
    apply (h.deg x).trans
    apply cnt_mono
    intro y e
    have hh := f.prior (j := j-1) (k := 1) he' e
    exact ⟨⟨f.incl (Nat.sub_le _ _) hh,fun h' => (up_base f ha y h').2 hh⟩,e⟩
  have hp := (s.previous h f).size
  have ht (k) : cnt (tailSet F (j-1) k) ≤ (k+1)*r := by
    have := hs k
    unfold slack at this
    rw [Nat.succ_mul]
    omega
  apply h.budget (b := j-1+2) (t := r) (p := 21) (m := 4000) (z := 172*g)
    P (tailSet F (j-1) 4) (tailSet F (j-1) 3) (tailSet F (j-1) 2)
    he (by omega) ((cnt_mono hb).trans hp) (by have := ht 4; omega) (by omega)
    (by decide) (by have := ht 3; omega) (by have := ht 2; omega) (by omega)
    (f.incl_tail (k := 2)) (f.incl_tail (k := 3))
    (fun x y hx _ e hy => f.prev_tail x y hx.1 e hy)
    (fun x y hx _ e hy => f.prev_tail x y hx.1 e hy)
    (fun x hx hm => hfull x hx (fun h' => hm (f.incl_tail x h')))
    (fun x hx _ hm => hfull x hx hm)
  intro x hx _
  have hh : cnt (D x) ≤ rowCnt D P x + cnt (fun y => U 1 y ∨ T y ∧ ¬A y) := by
    apply row_cover
    intro y e
    rcases Front.cover F j 1 (f.prior (j := j) (k := 0) hx.1 e) with hy|hy
    · by_cases hn' : U 1 y
      · exact Or.inr (Or.inl hn')
      · exact Or.inl ⟨hy,hn'⟩
    · exact Or.inr (Or.inr ⟨hy,fun hay => hx.2 (up_first hx.1 e hay)⟩)
  have := h.deg x
  have := cnt_or_le (U 1) R
  omega

theorem Site.returns (s : Site F g r j) (h : Hyp D g r) (f : Front D 2 F)
    (ha : ∀ x, A x → T x) (hd : cnt R ≤ 2*(r-g)+250) :
    ∀ x, B x ∧ ¬U 2 x → ∃ y, D x y ∧ F (j-1-1) y := by
  intro x hx
  by_contra! hn
  have hc : cnt (D x) ≤ cnt (fun y => B y ∧ ¬U 1 y) + cnt R := by
    apply cnt_cover
    intro y e
    rcases Front.cover F j 1 (f.prior (j := j) (k := 0) hx.1.1 e) with hy|hy
    · exact Or.inl ⟨⟨hy,hn y e⟩,fun h' => hx.2 (up_prev hx.1.1 e h')⟩
    · exact Or.inr ⟨hy,fun hay => hx.2 (up_step (up_first hx.1.1 e hay))⟩
  have := s.direct h f ha
  have := cnt_sub B (U 1) (up_base f ha)
  have := s.prev
  have := h.deg x
  have := h.large
  have := h.lower
  have := h.upper
  omega

theorem Site.missed (s : Site F g r j) (h : Hyp D g r) (f : Front D 2 F)
    (ha : ∀ x, A x → T x) (hd : cnt R ≤ 2*(r-g)+250) :
    Reverse.missed D F j A ≤ 200 :=
  h.returns f (s.previous h f) (fun _ hx => hx.1) (s.returns h f ha hd)

theorem Site.improved (s : Site F g r j) (h : Hyp D g r) (f : Front D 2 F)
    (hd : cnt R ≤ 2*(r-g)+250) (ht : cnt T = r-1) : g ≤ cnt (U 1) := by
  have := h.large
  have := h.lower
  have := h.upper
  have hj : 2 ≤ j := by have := s.lo; unfold late at this; omega
  obtain ⟨C,hc⟩ := h.piece f (s.previous h f)
  have t := hc.trap f (show cnt (layer F (j-1+1)) + 1 = r by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)]; omega)
  apply (many_short_rows h.girth (by omega) hc.ne (t.inside h)).trans
  apply cnt_mono
  intro x hx
  by_contra hn
  have hr : cnt (D x) ≤ rowCnt D C x + cnt R := by
    apply row_cover
    intro y e
    rcases t.stay x hx.1 y e with hy|hy
    · exact Or.inl hy
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hy
      exact Or.inr ⟨hy,fun h' => hn (up_first (hc.sub x hx.1).1 e h')⟩
  have := cnt_mono hc.sub
  have := s.prev
  have := h.deg x
  have := hx.2
  omega

end CH.Reverse
