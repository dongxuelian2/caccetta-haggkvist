module

public import CH.Restart

/-!
At the first usable consecutive pair the excess already spent
reduces all the remaining suffix budgets.
-/
@[expose] public section

namespace CH.Reverse
open Finset
open scoped Classical

open Front
variable {V : Type} [Fintype V] {D : V → V → Prop} {F : ℕ → V → Prop}
  {g r j : ℕ} {p : ℕ → ℕ}

theorem Tight.fits (t : Tight F g r p) (h : Hyp D g r) (f : Front D 2 F)
    (hp : p (span g) ≤ slack g r) (hi : 100*j ≤ 64*g)
    (hjs : j+1 ≤ span g) (he : ∀ i, i < j → i ≤ late g + 2*p i)
    (i : ℕ) (_ : 2 ≤ i) (hb : i ≤ back g) :
    ∃ ε, Fits F g r j (r-g) i ε := by
  have := h.large
  have := h.lower
  have := h.upper
  have := t.mono j _ (by omega) (le_refl (span g))
  have := t.mono (j-(i+2)) j (Nat.sub_le _ _) (by omega)
  have ht := t.tail f (j := j) (by omega) (i+2)
  have hm : j-(i+2) ≤ late g + 2*p (j-(i+2)) := by
    by_cases hj : j = 0
    · omega
    · exact he _ (by omega)
  refine ⟨slack g r - p (j-(i+2)),Nat.sub_le _ _,by omega,?_,?_⟩
  · unfold late at hm
    unfold back at hb
    unfold slack at *
    omega
  · unfold slack at *
    omega

theorem SmallEnd.pair (hs : SmallEnd D g r (slack g r)) (h : Hyp D g r) :
    ∃ F j, Front D 2 F ∧ Site F g r j ∧ cnt (layer F j) = r-1 ∧
      ∀ i, 2 ≤ i → i ≤ back g → ∃ ε, Fits F g r j (r-g) i ε := by
  obtain ⟨F,p,f,t,hp⟩ := hs
  have := h.large
  have := h.lower
  have := h.upper
  obtain ⟨j,hl,hi,hj,hpair,he⟩ := find_pair h.large t.mono (by unfold slack at hp; omega)
  obtain ⟨h1,h2⟩ := hpair
  have hj0 : 3 ≤ j := by unfold late at hl; omega
  have ht := t.flat f (j := j) le_rfl (by omega) (by omega) hj h1
  have hz := t.flat f (j := j+1) (by omega) (by omega) le_rfl hj h1
  have hb : cnt (layer F (j-1)) ≤ r+100 := by
    have hh := t.layer_eq f (j := j-1) (by omega) (by omega)
    rw [show j-1-1 = j-2 by omega] at hh
    omega
  exact ⟨F,j,f,t.site h f hp hl hi ht hz hb,ht,t.fits h f hp hi hj he⟩

theorem SmallEnd.second (hs : SmallEnd D g r (slack g r)) (h : Hyp D g r)
    (hN : Fintype.card V ≤ (g-1)*r) : SmallEnd D g r 10000 := by
  obtain ⟨F,j,f,s,ht,fit⟩ := hs.pair h
  obtain ⟨S,p⟩ := h.piece f (s.loc h)
  have hd := s.few h f p
  have hh := s.improved h f hd ht
  have hu := s.missed h f (fun _ hx => p.sub _ hx.1) hd
  have := h.lower
  have := h.large
  have := p.size
  have := s.restart h f p hN (μ := r-g) (by omega) fit
  apply s.small h (by unfold slack; omega)
  omega

theorem Hyp.four [Nonempty V] (h : Hyp D g r) (hN : Fintype.card V ≤ (g-1)*r) :
    ∃ F j p, Front D 2 F ∧ Tight F g r p ∧ p (span g) ≤ 10000 ∧
      late g ≤ j ∧ 100*j ≤ 24*g ∧ j+1 ≤ span g ∧ p (j+1) = p (j-3) := by
  obtain ⟨F,j,f,hl,hi,ev⟩ := h.late_event hN
  obtain ⟨G,p,q,t,hp⟩ := (ev.restart h f hl hi hN).second h hN
  obtain ⟨k,h1,h2,h3,h4⟩ := find_four h.large t.mono hp
  exact ⟨G,k,p,q,t,hp,h1,h2,h3,h4⟩

end CH.Reverse
