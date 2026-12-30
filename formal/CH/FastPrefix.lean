module

public import CH.Records

/-!
Early prefixes are small. A row not sending to the chosen minimum
rows has many neighbours in the old prefix. This gives a short path
from every vertex of the old prefix.
-/
@[expose] public section

namespace CH.Wide
open Finset
open scoped Classical
open Front Reverse

variable {V : Type} [Fintype V] {D R : V → V → Prop} {F : ℕ → V → Prop}
  {m g r d i j k a u b t p : ℕ} {S P Q X : V → Prop}
variable {n v l h e s : ℕ} {Y Z A B : V → Prop} {x y : V}
variable {E z : ℕ} {C : V → Prop}

theorem thick_target (hg : GirthAtLeast D g) (hl : 10000 ≤ g)
    (hs : 100*cnt P ≤ g*g) (hx : P x)
    (hh : ∀ y, P y → ¬(∃ z, A z ∧ D y z) → 3*g ≤ 4*rowCnt D P y) :
    Hit D A (g/4+1) x := by
  by_contra hn
  let B := fun i y => P y ∧ Near D i x y
  have hsub (i) : cnt (B i) ≤ cnt P := cnt_mono fun _ h => h.1
  have grow (i) (hi : i ≤ g/4) : i*g ≤ 2*cnt (B i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨y,hy,h1⟩ := small_row hg (by omega) (S := B i) ⟨x,hx,Near.self ..⟩
      have hb : 10*rowCnt D (B i) y ≤ g := by
        by_contra! hbad
        have h2 := Nat.mul_le_mul_left (g-25) hbad.le
        rw [Nat.sub_mul g 25 g,mul_left_comm (g-25) 10] at h2
        have h3 := Nat.mul_le_mul_right g hl
        have := hsub i
        omega
      have h2 := hh y hy.1 (by
        rintro ⟨z,hz,e⟩
        exact hn ⟨z,hz,(hy.2.step e).mono (by omega)⟩)
      have ht (z) (hz : B i z) : B (i+1) z :=
        ⟨hz.1,hz.2.mono (by omega)⟩
      have h3 : rowCnt D P y ≤ rowCnt D (B i) y + cnt
          (fun z => B (i+1) z ∧ ¬ B i z) := by
        apply cnt_cover
        intro z hz
        by_cases h : B i z
        · exact Or.inl ⟨h,hz.2⟩
        exact Or.inr ⟨⟨hz.1,hy.2.step hz.2⟩,h⟩
      have := cnt_sub _ _ ht
      have := ih (by omega)
      rw [Nat.succ_mul i g]
      omega
  have ht := (grow _ le_rfl).trans (Nat.mul_le_mul_left 2 (hsub _))
  have he := Nat.mul_le_mul_right g (show g ≤ 5*(g/4) by omega)
  rw [mul_assoc] at he
  have := Nat.mul_pos (show 0 < g by omega) (show 0 < g by omega)
  omega

variable (o : Opt D m g r a d) (f : CloseList D R F m g r a)
include o f

theorem early_cap (hi : i ≤ earlyLimit m) : 100*cnt (F i) ≤ g*g := by
  have c := o.toSetting.toScale
  have hh : 100*((earlyLimit m+1)*(4*m)) ≤ g := by
    have h1 : 100*((earlyLimit m+1)*(4*m)) = 24000000*m^31+400*m := by
      unfold earlyLimit spanLen; ring
    have := c.jump 31 (by decide)
    have := c.gap 31 32 (by decide)
    have := c.lo
    omega
  calc
    _ ≤ 100*((earlyLimit m+1)*(4*(g*m))) := Nat.mul_le_mul_left _
      ((early_size o f hi).trans (Nat.mul_le_mul_left _ c.outside))
    _ = 100*((earlyLimit m+1)*(4*m))*g := by ring
    _ ≤ g*g := Nat.mul_le_mul_right _ hh

abbrev minimumRows (D : V → V → Prop) (F : ℕ → V → Prop) (i d : ℕ) :=
  atMin D (sealed D F i) d

theorem target_size (h : Achieves D F m g r a i) :
    g ≤ cnt (minimumRows D F i d)+2*tol m :=
  (top_little o f.book h).many_min (low_ceiling o f.book h)

theorem old_hit (h : Achieves D F m g r a i) (hi : i ≤ earlyLimit m)
    (hx : F (i-1) x) : Hit D (minimumRows D F i d) (g/4+1) x := by
  have c := o.toSetting.toScale
  have hg := c.large
  have ht := c.short_times
  apply thick_target o.girth (by omega) (early_cap o f (show i-1 ≤ earlyLimit m by omega)) hx
  intro y hy hn
  let A := minimumRows D F i d
  have h1 : cnt (R y) ≤ rowCnt D (F (i-1)) y + cnt (fun z => layer F i z ∧ ¬A z) := by
    apply cnt_cover
    intro z e
    have hz := f.book.front.prior (j := i) (k := 0) hy e
    have he := f.book.sub y z e
    rcases Front.cover F i 1 hz with h'|h'
    · exact Or.inl ⟨h',he⟩
    exact Or.inr ⟨h',fun ha => hn ⟨z,ha,he⟩⟩
  have h2 := cnt_sub (layer F i) A (fun _ ha => sealed_layer ha.1)
  have h3 : g ≤ cnt A + 2*tol m := target_size o f h
  have h4 : cnt (layer F i) ≤ r+fee m := by simpa using h.1.tail 1 (by omega)
  have := f.book.rows y
  unfold tol at h3
  omega

end CH.Wide
