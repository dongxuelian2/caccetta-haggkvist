module

public import CH.SecondStart

/-!
From the first 24 percent of the list there is time to reach all
the exits of a minimum layer. This excludes any immediate return.
-/
@[expose] public section

namespace CH.Reverse
open Finset
open scoped Classical

open Front
variable {V : Type} [Fintype V] {D : V → V → Prop} {F : ℕ → V → Prop}
  {g r j : ℕ} {A P : V → Prop} {x : V} {p : ℕ → ℕ}

def rush (g : ℕ) := 58*g/100

theorem short_prefix (hg : 10000000 ≤ g) (hr : 5*r ≤ 6*g)
    (hj : 100*j ≤ 24*g) {a : ℕ} (ha : a ≤ j*r+10000) :
    2*a < rush g * g ∧ ∀ d, (g-25)*d ≤ a → 100*d ≤ 29*g := by
  have h1 : 500*a ≤ 144*g*g+5000000 := by
    have h' := Nat.mul_le_mul_right r hj
    have h'' := Nat.mul_le_mul_left g hr
    nlinarith only [h',h'',ha]
  have h2 := Nat.mul_le_mul_right g hg
  constructor
  · have h3 : 58*g ≤ 100*rush g + 99 := by unfold rush; omega
    have h4 := Nat.mul_le_mul_right g h3
    nlinarith only [h1,h2,hg,h4]
  intro d hd
  by_contra! hn
  have h3 := Nat.mul_le_mul_left (g-25) hn.le
  have h4 : g-25+25 = g := by omega
  have h5 := congrArg (· * g) h4
  nlinarith only [hd,h3,h5,h1,h2,hg]

theorem Hyp.rush_hit (h : Hyp D g r) (hx : P x)
    (hj : 100*j ≤ 24*g) (hp : cnt P ≤ j*r+10000)
    (hl : ∀ y, P y → (∀ z, D y z → ¬A z) → r ≤ rowCnt D P y + 2*(r-g)+250) :
    Hit D A (rush g) x := by
  by_contra hn
  let R := fun i y => P y ∧ Near D i x y
  obtain ⟨h1,h2⟩ := short_prefix h.large h.upper hj hp
  have hm (i) : cnt (R i) ≤ cnt P := cnt_mono fun _ hy => hy.1
  have hb (i) (hi : i ≤ rush g) : i*g ≤ 2*cnt (R i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨y,hy,ht⟩ := h.order (R i) ⟨x,hx,Near.self D i x⟩
      have hd := h2 _ (ht.trans (hm i))
      have hr := hl y hy.1 fun z e hz => hn ⟨z,hz,(hy.2.step e).mono hi⟩
      have hc : rowCnt D P y ≤ rowCnt D (R i) y +
          cnt (fun z => R (i+1) z ∧ ¬ R i z) := by
        apply cnt_cover
        intro z hz
        by_cases he : R i z
        · exact Or.inl ⟨he,hz.2⟩
        · exact Or.inr ⟨⟨hz.1,hy.2.step hz.2⟩,he⟩
      have := cnt_sub (R (i+1)) (R i) (fun _ hz => ⟨hz.1,hz.2.mono (Nat.le_succ _)⟩)
      have := ih (by omega)
      have := h.large
      have := h.lower
      have := h.upper
      rw [Nat.succ_mul]
      omega
  have := hb (rush g) le_rfl
  have := hm (rush g)
  omega

theorem Hyp.quick (h : Hyp D g r) (f : Front D 2 F)
    (hj : 100*j ≤ 24*g) (hp : cnt (F j) ≤ j*r+10000)
    (hz : cnt (layer F (j+1)) = r-1)
    (hd : cnt (fun y => layer F j y ∧ ¬A y) ≤ 2*(r-g)+250)
    (hx : F j x) : Hit D A (2*(r-g)+250+rush g) x := by
  let W := fun y => F (j-1) y ∨ A y
  have hh : cnt (fun y => F j y ∧ ¬ W y) ≤ 2*(r-g)+250 := by
    apply le_trans _ hd
    exact cnt_mono fun _ hy => ⟨⟨hy.1,fun h' => hy.2 (Or.inl h')⟩,fun h' => hy.2 (Or.inr h')⟩
  have := h.large
  have := h.lower
  have := h.upper
  have hs (y) (hy : F j y) (_ : ¬W y) : 1 ≤ rowCnt D (F j) y := by
    have hr : cnt (D y) ≤ rowCnt D (F j) y + cnt (layer F (j+1)) :=
      row_cover fun _ e => next_layer f hy e
    have := h.deg y
    omega
  obtain ⟨y,hy,w⟩ := small_hit h.girth hx (A := W) (d := 1) hs (by omega)
    (i := 2*(r-g)+250) (by rw [Nat.mul_one]; exact hh)
  rcases hy with hy|hy
  · have he : Hit D A (rush g) y := by
      apply h.rush_hit hy hj ((f.cnt_le (Nat.sub_le _ _)).trans hp)
      intro z hz' hn
      have hr : cnt (D z) ≤ rowCnt D (F (j-1)) z + cnt (fun y => layer F j y ∧ ¬A y) :=
        row_cover fun u e =>
          (Front.cover F j 1 (f.prior (j := j) (k := 0) hz' e)).imp_right
            (fun h' => ⟨h',hn u e⟩)
      have := h.deg z
      omega
    obtain ⟨z,hz',v⟩ := he
    exact ⟨z,hz',w.append v⟩
  · exact ⟨y,hy,w.mono (by omega)⟩

def NoReturn (D : V → V → Prop) (F : ℕ → V → Prop) (j : ℕ) :=
  ∀ x, layer F j x → ∀ y, D x y → ¬ F (j-1) y

theorem Tight.no_return (t : Tight F g r p) (h : Hyp D g r) (f : Front D 2 F)
    (hp : p (span g) ≤ 10000) (hj : 1 ≤ j) (hi : 100*j ≤ 24*g)
    (ht : cnt (layer F j) = r-1) (hz : cnt (layer F (j+1)) = r-1) :
    NoReturn D F (j+1) := by
  have := h.large
  have := h.lower
  have := h.upper
  obtain ⟨hb,hh⟩ := t.bounds f (j := j) (by unfold span back; omega) hp
  obtain ⟨S,hs⟩ := h.piece f (j := j)
    ⟨hj,by omega,by rw [Nat.add_mul]; omega,by omega,by have := hh 3; omega⟩
  have tr := hs.trap f (show cnt (layer F (j+1))+1 = r by omega)
  have hd := tr.few h hs.sub (by omega)
  intro z hz' x e hx
  rw [Nat.add_sub_cancel] at hx
  have hu := h.quick f hi hb hz hd hx
  have ha := hu.avoid h.girth (show 2+(2*(r-g)+250+rush g) < g by unfold rush; omega)
    (Z := layer F (j+1)) (fun _ ha _ hz'' => tr.send h ha hz'')
  exact ha ⟨z,hz',1,by decide,.step e (.nil _)⟩

end CH.Reverse
