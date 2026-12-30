module

public import CH.ReverseStep

/-!
Disjointness of the restarted list and the reverse search.
The exact arithmetic includes the extra vertex required at equality.
-/
@[expose] public section

namespace CH.Reverse
open Finset
open scoped Classical

open Front
variable {V : Type} [Fintype V] {D : V → V → Prop} {F : ℕ → V → Prop}
  {g r j μ a : ℕ} {S : V → Prop}

local notation "A" => full D S
local notation "Z" => layer F (j+1)
local notation "T" => layer F j
local notation "U" => up D F j (full D S)
local notation "R" => fun y => layer F j y ∧ ¬full D S y

theorem partition (hg : 10000000 ≤ g) (hr : g ≤ r) :
    (g-1)*r + 1 = span g*(r-1)+(back g-1)*(r-1)+g+(r-1) := by
  have he : span g + (back g-1) + 1 = g-1 := by unfold span back; omega
  have hh : (g-1)*r = (g-1)*(r-1)+(g-1) := by
    conv_rhs => rhs; rw [← Nat.mul_one (g-1)]
    rw [← Nat.mul_add,Nat.sub_add_cancel (by omega : 1 ≤ r)]
  have hm := congrArg (· * (r-1)) he
  rw [Nat.succ_mul,Nat.add_mul] at hm
  omega

theorem Site.trapped (s : Site F g r j) (f : Front D 2 F) (p : Piece D F j S) :
    Trap D r S Z := p.trap f s.exit

theorem Site.few (s : Site F g r j) (h : Hyp D g r) (f : Front D 2 F)
    (p : Piece D F j S) : cnt R ≤ 2*(r-g)+250 :=
  (s.trapped f p).few h p.sub (by have := s.upper; omega)

theorem Site.disjoint (s : Site F g r j) (h : Hyp D g r) (f : Front D 2 F)
    (p : Piece D F j S) :
    cnt (seed D Z (span g)) + cnt S + cnt (U (back g)) ≤ Fintype.card V := by
  have t := s.trapped f p
  have hs : cnt S ≤ r := (cnt_mono p.sub).trans s.upper
  have hi : span g + back g < g := by have := h.large; unfold span back; omega
  have hd (x) (hx : S x) : ¬U (back g) x := fun he => (p.sub x hx).2 (up_sub he)
  have hx (x) (hx' : S x ∨ U (back g) x) : ¬seed D Z (span g) x := by
    have hh : Hit D A (back g) x :=
      hx'.elim (fun h' => t.hit h (by omega) h') (fun h' => up_hit h')
    exact hh.avoid h.girth hi (fun _ ha _ hz => t.send h ha hz)
  rw [Nat.add_assoc,← cnt_disjoint S _ hd,Nat.add_comm,← cnt_disjoint _ _ hx]
  exact (card_le_univ _)

theorem Site.restart (s : Site F g r j) (h : Hyp D g r) (f : Front D 2 F)
    (p : Piece D F j S) (hN : Fintype.card V ≤ (g-1)*r)
    (hfirst : r ≤ cnt (U 1)+μ)
    (fit : ∀ i, 2 ≤ i → i ≤ back g → ∃ ε, Fits F g r j μ i ε) :
    cnt (seed D Z (span g)) + cnt S + cnt (U 1) + 1 ≤
      span g*(r-1) + g + (r-1) + 11*Reverse.missed D F j A := by
  have := s.up_count h f (fun x hx => p.sub x hx.1) (s.few h f p) hfirst fit
  have := s.disjoint h f p
  have := partition h.large h.lower
  omega

def SmallEnd (D : V → V → Prop) (g r a : ℕ) :=
  ∃ F p, Front D 2 F ∧ Tight F g r p ∧ p (span g) ≤ a

theorem Site.reseed (s : Site F g r j) (h : Hyp D g r) :
    Front D 2 (seed D Z) ∧ r-1 ≤ cnt (seed D Z 1) := by
  have := s.exit
  have := h.large
  have := h.lower
  exact ⟨seed_front D (by omega),by rw [seed_one]; omega⟩

theorem Site.small (s : Site F g r j) (h : Hyp D g r)
    (ha : a ≤ slack g r) (he : cnt (seed D Z (span g)) ≤ span g*(r-1)+a) :
    SmallEnd D g r a := by
  obtain ⟨f,hf⟩ := s.reseed h
  obtain ⟨p,ht,hp⟩ := h.tight f hf ha he
  exact ⟨_,p,f,ht,hp⟩

theorem Event.restart (ev : Event F r j) (h : Hyp D g r) (f : Front D 2 F)
    (hl : late g ≤ j) (hi : j ≤ g/2) (hN : Fintype.card V ≤ (g-1)*r) :
    SmallEnd D g r (slack g r) := by
  have s := ev.site h f hl hi
  obtain ⟨W,p⟩ := h.piece f (s.loc h)
  let Y := full D W
  let d := cnt (fun x => T x ∧ ¬Y x)
  have ha (x) (hx : Y x) : T x := p.sub x hx.1
  have hd : d ≤ 2*(r-g)+250 := s.few h f p
  have hb : r ≤ cnt (up D F j Y 1)+(d+20) := by
    rw [← Nat.add_assoc]; exact s.direct h f ha
  have hg := h.large
  have hr := h.lower
  have hu := h.upper
  have fit (i) (_ : 2 ≤ i) (_ : i ≤ back g) : ∃ ε, Fits F g r j (d+20) i ε :=
    ⟨0,Nat.zero_le _,ev.tail _,by omega,by omega⟩
  have hs := s.restart h f p hN hb fit
  have hm := s.missed h f ha hd
  have hc : d + cnt Y = cnt T := cnt_sub _ _ ha
  have hw : 2*g ≤ cnt W + cnt Y + 50 := (s.trapped f p).many h
  have ht := s.upper
  dsimp only [Y] at hb hm
  apply s.small h le_rfl
  unfold slack
  omega

end CH.Reverse
