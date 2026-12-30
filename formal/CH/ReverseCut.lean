module

public import CH.CutCount

/-!
The integer cut used for both forward levels and reverse distances.
The gap permits extra losses on marked middle rows.
-/
@[expose] public section

namespace CH.Reverse
open Finset
open scoped Classical

variable {V : Type} [Fintype V] {D : V → V → Prop}
  {g r b e u v : ℕ} {P Q M X : V → Prop}

def Room (g b e u v : ℕ) := v ≤ 6*g/5 ∧ 10*e ≤ 7*g ∧
  (100*(b+e+u) ≤ 99*g ∨ (10 ≤ v ∧ 20*b ≤ 13*g ∧ 5*(e+u) ≤ 6*g ∧ 2*u ≤ g))

def toll (e u v : ℕ) := 2004000 + if 10 ≤ v then 112*(e+u) else 500*(e+u)
def loss (v : ℕ) := if v ≤ 3 then 1 else 3

theorem Room.bounds (h : Room g b e u v) (hg : 10000000 ≤ g) :
    b ≤ g ∧ u + 4000 ≤ g ∧ 500*b + 3*g + toll e u v + 41000 < 500*g := by
  unfold Room at h
  unfold toll
  split <;> omega

private theorem toll_pay (hv : 0 < v) {a : ℕ} (ha : a ≤ v+e+u+4000) :
    1000*a ≤ toll e u v * (v+2-loss v) := by
  let p := v+2-loss v
  have hp : 2 ≤ p ∧ v ≤ p+1 ∧ (10 ≤ v → 9 ≤ p) := by
    dsimp only [p,loss]
    split <;> omega
  have h1 : 1000*(v+4000) ≤ 2004000*p := by omega
  have h2 : 1000*(e+u) ≤ (if 10 ≤ v then 112*(e+u) else 500*(e+u))*p := by
    split
    · have := Nat.mul_le_mul_left (112*(e+u)) (show 9 ≤ p by omega)
      omega
    · have := Nat.mul_le_mul_left (500*(e+u)) hp.1
      omega
  change 1000*a ≤ toll e u v * p
  rw [toll,Nat.add_mul]
  omega

private theorem Hyp.trim_row (h : Hyp D g r) (room : Room g b e u v)
    (hX : cnt X ≤ r+v+e) (Y : V → Prop) (hy : ∀ x, Y x → X x)
    (hpos : 0 < cnt Y) : ∃ x, Y x ∧ rowCnt D Y x ≤ loss v := by
  obtain ⟨x,hx,hr⟩ := h.order Y (cnt_iff.mp hpos)
  refine ⟨x,hx,?_⟩
  have hm := cnt_mono hy
  have := h.upper
  have := h.large
  unfold Room at room
  by_contra! hbig
  have := Nat.mul_le_mul_left (g-25) (show loss v + 1 ≤ rowCnt D Y x from hbig)
  unfold loss at this
  split at this <;> omega

theorem Hyp.cut (h : Hyp D g r) (P Q M X : V → Prop)
    (room : Room g b e u v) (hne : ∃ z, P z) (hP : cnt P ≤ b*r)
    (hQ : cnt Q ≤ 15*r) (hM : cnt M ≤ 8*r) (hX : cnt X ≤ r+v+e)
    (hXP : ∀ x, X x → P x) (hXM : ∀ x, X x → M x) (hMQ : ∀ x, M x → Q x)
    (hB : ∀ x y, P x → P y → D x y → X y → M x)
    (hC : ∀ x y, P x → P y → D x y → M y → Q x)
    (hplain : ∀ x, P x → ¬ M x → r ≤ rowCnt D P x)
    (hpen : ∀ x, P x → M x → ¬ X x →
      r ≤ rowCnt D P x + u ∨ 4000 ≤ rowCnt D (fun z => P z ∧ ¬ X z) x)
    (htop : ∀ x, X x → v+2 ≤ rowCnt D P x) : False := by
  let C := fun z => P z ∧ ¬ X z
  have hsmall := h.trim_row room hX
  have hpos : 0 < v+2-loss v := by unfold loss; split <;> omega
  have hc : ∃ z, C z := by
    by_contra! hn
    have hh : ∀ z, P z → X z := fun z hz => by
      by_contra he
      exact hn z ⟨hz,he⟩
    obtain ⟨x,hx,hs⟩ := hsmall P hh (cnt_iff.mpr hne)
    have := htop x (hh x hx)
    omega
  have hrow (x : V) (hx : X x) : v+2-loss v+loss v ≤ rowCnt D (fun z => C z ∨ X z) x := by
    rw [Nat.sub_add_cancel (by omega : loss v ≤ v+2)]
    apply (htop x hx).trans
    apply row_mono
    intro z hz
    by_cases h' : X z
    · exact Or.inr h'
    · exact Or.inl ⟨hz,h'⟩
  have hg := h.large
  have hr := h.lower
  have hu := h.upper
  obtain ⟨hb,ht,hbu⟩ := room.bounds hg
  let a := cnt X+u+4000-r
  obtain ⟨U,hU,hcnt,hcover,hkeep⟩ := retain hpos (show a ≤ cnt X by dsimp [a]; omega)
    hsmall hrow
  let R := fun z => C z ∨ U z
  have hrp (z : V) (hz : R z) : P z := hz.elim And.left (fun he => hXP z (hU z he))
  have hrn : ∃ z, R z := hc.imp fun _ h' => Or.inl h'
  have hrb := (cnt_mono hrp).trans hP
  have hum (x : V) (hx : U x) : M x := hXM x (hU x hx)
  have hup (x y : V) (hx : R x) (hy : R y) (f : D x y) (hy' : U y) : M x :=
    hB x y (hrp x hx) (hrp y hy) f (hU y hy')
  have hmp (x y : V) (hx : R x) (hy : R y) (f : D x y) (hy' : M y) : Q x :=
    hC x y (hrp x hx) (hrp y hy) f hy'
  have hplain' (x : V) (hx : R x) (hm : ¬ M x) : r ≤ rowCnt D R x := by
    apply (hplain x (hrp x hx) hm).trans
    exact cnt_mono (fun y hy => ⟨Or.inl ⟨hy.1,fun h' => hm (hB x y (hrp x hx) hy.1 hy.2 h')⟩,hy.2⟩)
  have hpen' (x : V) (hx : R x) (hm : M x) (hn : ¬ U x) : 4000 ≤ rowCnt D R x := by
    have hcx : C x := hx.resolve_right hn
    rcases hpen x hcx.1 hm hcx.2 with h1|h1
    · have hd := cnt_sub X U hU
      have hdel : rowCnt D P x ≤ rowCnt D R x + cnt (fun z => X z ∧ ¬ U z) := by
        apply cnt_cover
        rintro z ⟨hz,f⟩
        by_cases hy : U z
        · exact Or.inl ⟨Or.inr hy,f⟩
        by_cases he : X z
        · exact Or.inr ⟨he,hy⟩
        · exact Or.inl ⟨Or.inl ⟨hz,he⟩,f⟩
      dsimp [a] at hcnt
      omega
    · exact h1.trans (row_mono (fun _ h' => Or.inl h') D x)
  have hmc : 1000*cnt M ≤ 3*g*4000 := by omega
  have ha : cnt U ≤ v+e+u+4000 := by dsimp [a] at hcnt; omega
  by_cases hv : 0 < v
  · exact h.budget R Q M U hrn hb hrb hQ (by decide) hpos hmc (toll_pay hv ha)
      hbu hum hMQ hup hmp hplain' hpen' (fun x _ => hkeep x)
  have hv' : v = 0 := by omega
  subst v
  obtain ⟨W,L,hw,hl,hd,he,_,hpath⟩ := hcover
  have hfee : 1000*cnt W ≤ toll e u 0 * 1 := by
    have := cnt_disjoint_le hw hl hd
    simp only [toll,show ¬10 ≤ (0:ℕ) by decide,ite_false]
    omega
  apply h.reach_budget R Q M U W hrn hb hrb hQ (by decide) (by decide) hmc
    hfee hbu hum hMQ hup hmp hplain' hpen'
  intro x _ hx hp
  rcases hpath x hx with ⟨z,hz,f⟩ | ⟨z,hz,e'|⟨y,hy,f,f'⟩⟩
  · exact (hz.2 (hU z (hp z (Or.inl hz) f))).elim
  · exact cnt_pos (x := z) ⟨Or.inr (hw z hz),hz,Or.inl e'⟩
  · exact cnt_pos (x := z) ⟨Or.inr (hw z hz),hz,Or.inr ⟨y,Or.inr hy,f,f'⟩⟩

end CH.Reverse
