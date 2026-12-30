module

public import CH.FastHit

/-!
The final count has no exceptional vertices. In the presence of four
consecutive minimum levels the disjoint sets contain (g−1)r+1 vertices.
-/
@[expose] public section

namespace CH.Reverse
open Finset
open scoped Classical

open Front
variable {V : Type} [Fintype V] {D : V → V → Prop} {F : ℕ → V → Prop}
  {g r j : ℕ} {p : ℕ → ℕ}

theorem NoReturn.piece (hn : NoReturn D F j) (hne : 0 < cnt (layer F j)) :
    Piece D F j (layer F j) :=
  ⟨cnt_iff.mp hne,fun _ hx => hx,Nat.le_add_right _ _,fun x y hx e hy => ⟨hy,hn x hx y e⟩⟩

theorem Site.last (s : Site F g r j) (h : Hyp D g r) (f : Front D 2 F)
    (hN : Fintype.card V ≤ (g-1)*r)
    (ht : cnt (layer F j) = r-1) (hn : NoReturn D F j) (hb : NoReturn D F (j-1))
    (fit : ∀ i, 2 ≤ i → i ≤ back g → ∃ ε, Fits F g r j (r-g) i ε) : False := by
  have := h.large
  have := h.lower
  have hs := hn.piece (by omega)
  have hd := s.few h f hs
  have h1 := s.improved h f hd ht
  have h0 : Reverse.missed D F j (full D (layer F j)) = 0 := by
    apply cnt_empty
    intro x hx
    obtain ⟨y,e,hy⟩ := s.returns h f (fun _ hx' => hx'.1) hd x hx
    exact hb x hx.1 y e hy
  have hh := s.restart h f hs hN (μ := r-g) (by omega) fit
  have := h.grow (s.reseed h).1 (s.reseed h).2 (le_refl (span g))
  omega

theorem Tight.finish (t : Tight F g r p) (h : Hyp D g r) (f : Front D 2 F)
    (hN : Fintype.card V ≤ (g-1)*r) (hp : p (span g) ≤ 10000)
    (hl : late g ≤ j) (hi : 100*j ≤ 24*g)
    (hj : j+1 ≤ span g) (he : p (j+1) = p (j-3)) : False := by
  have := h.large
  have := h.lower
  have := h.upper
  have hj0 : 4 ≤ j := by unfold late at hl; omega
  have flat (k : ℕ) (hk : j-2 ≤ k) (hk' : k ≤ j+1) : cnt (layer F k) = r-1 :=
    t.flat f (by omega) (by omega) hk' hj he
  have ha := flat (j-2) le_rfl (by omega)
  have hb := flat (j-1) (by omega) (by omega)
  have ht := flat j (by omega) (by omega)
  have hz := flat (j+1) (by omega) le_rfl
  have s := t.site h f (by unfold slack; omega) hl (by omega) ht hz (by omega)
  have hn := t.no_return h f hp (by omega) (by omega) hb
    (by rw [Nat.sub_add_cancel (show 1 ≤ j by omega)]; exact ht)
  have hn' := t.no_return h f hp (by omega) (by omega) ha
    (by rw [show j-2+1 = j-1 by omega]; exact hb)
  rw [show j-2+1 = j-1 by omega] at hn'
  rw [Nat.sub_add_cancel (show 1 ≤ j by omega)] at hn
  apply s.last h f hN ht hn hn'
  intro i _ _
  refine ⟨p (span g),by unfold slack; omega,
    (t.bounds f (j := j) (by omega) le_rfl).2 _,by omega,by omega⟩

theorem Hyp.exact [Nonempty V] (h : Hyp D g r) : (g-1)*r < Fintype.card V := by
  by_contra! hN
  obtain ⟨F,j,p,f,t,hp,hl,hi,hj,he⟩ := h.four hN
  exact t.finish h f hN hp hl hi hj he

end CH.Reverse
