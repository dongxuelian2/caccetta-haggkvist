module

public import CH.ShortPaths
public import CH.WideScale
public import CH.Sampler

/-!
A small directed graph with a positive internal degree. Keep the low
rows and a small sample. Shortcuts through high rows protect the other
rows, including the extra unit away from the minimum.
-/
@[expose] public section

namespace CH.Wide
open Finset
open scoped Classical
open Front Reverse

variable {V : Type} [Fintype V] {D R : V → V → Prop} {F : ℕ → V → Prop}
  {m g r d i j k a u b t p : ℕ} {S P Q X : V → Prop}
variable {B Z : V → Prop}

def low (D : V → V → Prop) (S : V → Prop) (m : ℕ) (x : V) :=
  S x ∧ rowCnt D S x ≤ 2*m^19

def atMin (D : V → V → Prop) (S : V → Prop) (d : ℕ) (x : V) :=
  S x ∧ rowCnt D S x = d

structure Little (D : V → V → Prop) (S : V → Prop) (m g r d : ℕ)
    : Prop extends Scale m g r where
  girth : GirthAtLeast D g
  ne : ∃ x, S x
  size : cnt S ≤ 2*r
  pos : 0 < d
  minDeg : ∀ x, S x → d ≤ rowCnt D S x

theorem Little.upper_d (h : Little D S m g r d) : d ≤ 10*m := by
  obtain ⟨x,hx,hs⟩ := h.toScale.tiny_row h.girth h.ne h.size
  exact (h.minDeg x hx).trans hs

theorem Little.ne_low (h : Little D S m g r d) : ∃ x, low D S m x := by
  obtain ⟨x,hx,hs⟩ := h.toScale.tiny_row h.girth h.ne h.size
  exact ⟨x,hx,by have := h.toScale.jump 19 (by decide); omega⟩

structure Thin (D R : V → V → Prop) (S B Z : V → Prop) (m d : ℕ) : Prop where
  sub : ∀ x, B x → S x
  contains : ∀ x, low D S m x → B x
  cover : ∀ x, B x → low D S m x ∨ Z x
  sample : cnt Z ≤ 5000*m^16
  jump : Jump D R Z
  step : ∀ x y, R x y → B y
  keep : ∀ x y, B x → B y → D x y → R x y
  hit : ∀ x, S x → ∃ y, B y ∧ Near D 1 x y
  rows : ∀ x, B x → d ≤ cnt (R x)
  better : ∀ x, B x → ¬atMin D S d x → d+1 ≤ cnt (R x)

theorem Little.thin (h : Little D S m g r d) : ∃ R B Z, Thin D R S B Z m d := by
  let H := fun x => S x ∧ ¬low D S m x
  have hm := h.toScale.mp
  have hr := h.upper
  have hs := h.size
  have hd := h.upper_d
  have he := h.toScale.jump 19 (by decide)
  have hrow (x) (hx : H x) : m^19+(d+1) ≤ rowCnt D S x := by
    have hh : 2*m^19 < rowCnt D S x := lt_of_not_ge (fun e => hx.2 ⟨hx.1,e⟩)
    omega
  have hsize : cnt H < m^34 := by
    have := cnt_mono (P := H) (Q := S) fun _ e => e.1
    have := h.toScale.gap 33 34 (by decide)
    have := pow_pos hm 33
    omega
  have hcost : m*cnt S ≤ m^19*(8*m^15) :=
    calc
      _ ≤ m*(8*m^33) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  obtain ⟨Z,hz,hc,hh⟩ := hit_many D H S hrow (pow_pos hm _) (by positivity) hcost hsize
  let B := fun x => low D S m x ∨ Z x
  have hB (x) (hx : B x) : S x := hx.elim (fun e => e.1) (hz x)
  let R := fun x y => B x ∧ B y ∧ (D x y ∨
    (Z y ∧ ∃ z, D x z ∧ D z y))
  have hR (x) (hx : B x) :
      rowCnt D S x ≤ cnt (R x) ∨ d+1 ≤ cnt (R x) := by
    by_cases hall : ∀ y, S y → D x y → B y
    · exact Or.inl (cnt_mono fun y e => ⟨hx,hall y e.1 e.2,Or.inl e.2⟩)
    push Not at hall
    obtain ⟨z,hzs,e,hn⟩ := hall
    exact Or.inr ((hh z ⟨hzs,fun a => hn (Or.inl a)⟩).trans
      (cnt_mono fun y hy => ⟨hx,Or.inr hy.1,Or.inr ⟨hy.1,z,e,hy.2⟩⟩))
  refine ⟨R,B,Z,hB,fun _ => Or.inl,fun _ hx => hx,?_,fun _ _ e => e.2.2,
    fun _ _ e => e.2.1,fun _ _ hx hy e => ⟨hx,hy,Or.inl e⟩,?_,?_,?_⟩
  · apply hc.trans
    calc
      _ ≤ 11*m*(34*(8*m^15)) := Nat.mul_le_mul_right _ (by omega)
      _ = 2992*m^16 := by ring
      _ ≤ _ := by omega
  · intro x hx
    by_cases hb : B x
    · exact ⟨x,hb,Near.self ..⟩
    have hb' := hh x ⟨hx, fun e => hb (Or.inl e)⟩
    obtain ⟨y,hy,e⟩ := cnt_iff.mp (show 0 < rowCnt D Z x by omega)
    exact ⟨y,Or.inr hy,1,le_rfl,.step e (.nil _)⟩
  · intro x hx
    have := h.minDeg x (hB x hx)
    rcases hR x hx with h1|h1 <;> omega
  intro x hx hn
  have := h.minDeg x (hB x hx)
  have hne : rowCnt D S x ≠ d := fun e => hn ⟨hB x hx,e⟩
  rcases hR x hx with h1|h1 <;> omega

end CH.Wide
