module

public import CH.Pack

/-!
Discard only those exits missed by many low rows. Every vertex that
sends enough arcs to low rows can reach all retained exits in two steps.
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
variable {L : V → Prop}

def retained (D : V → V → Prop) (L Y : V → Prop) (m : ℕ) (y : V) :=
  Y y ∧ cnt (fun x => L x ∧ ¬ D x y) < buffer m

def sends (D : V → V → Prop) (L : V → Prop) (m : ℕ) (x : V) :=
  buffer m ≤ rowCnt D L x

theorem sends_two (hx : sends D L m x) (hy : retained D L Y m y) :
    Short D 2 x y := by
  have hh : ∃ z, L z ∧ D x z ∧ D z y := by
    by_contra! hn
    have he : rowCnt D L x ≤ cnt (fun z => L z ∧ ¬ D z y) :=
      cnt_mono (fun z hz => ⟨hz.1,hn z hz.1 hz.2⟩)
    exact (not_lt_of_ge (le_trans hx he)) hy.2
  obtain ⟨z,_,a,b⟩ := hh
  exact ⟨2,by decide,le_rfl,.step a (.step b (.nil _))⟩

theorem few_discarded (c : Setting D m g r) (hs : cnt S ≤ 2*r) (hy : cnt Y ≤ r)
    (he : ∀ x y, S x → D x y → S y ∨ Y y) :
    cnt Y ≤ cnt (retained D (low D S m) Y m) + width m := by
  let L := low D S m
  let Z := retained D L Y m
  let U := fun y => Y y ∧ ¬ Z y
  have hr (y) (h : U y) : buffer m ≤ cnt (fun x => L x ∧ ¬ D x y) :=
    le_of_not_gt fun h' => h.2 ⟨h.1,h'⟩
  have hcol (x) (hx : L x) : cnt (fun y => U y ∧ ¬ D x y) ≤ 2*m^19 := by
    have hh : cnt (D x) ≤ rowCnt D S x + cnt (fun y => Y y ∧ D x y) := by
      apply cnt_cover
      intro y e
      exact (he x y hx.1 e).imp (fun h => ⟨h,e⟩) (fun h => ⟨h,e⟩)
    have := cnt_split Y (D x)
    have := c.deg x
    have := hx.2
    exact (cnt_mono (Q := fun y => Y y ∧ ¬D x y) (fun _ h => ⟨h.1.1,h.2⟩)).trans (by omega)
  have hh := rectangle (fun y x => ¬D x y) U L hr hcol
  have hl : cnt L ≤ 8*m^33 := by
    have h : cnt L ≤ cnt S := cnt_mono fun _ hx => hx.1
    have := c.upper
    omega
  have hu : cnt U ≤ width m := by
    apply le_of_mul_le_mul_right _ (show 0 < buffer m by unfold buffer; exact pow_pos c.toScale.mp _)
    calc
      _ ≤ _ := hh
      _ ≤ 8*m^33*(2*m^19) := Nat.mul_le_mul_right _ hl
      _ = 16*m^52 := by ring
      _ ≤ 20*m^52 := by omega
      _ = _ := by unfold width buffer; ring
  have hu' : cnt U + cnt Z = cnt Y := cnt_sub _ _ fun _ h => h.1
  change cnt Y ≤ cnt Z + width m
  omega

theorem aim_count (q : Book D R F m r) (c : Setting D m g r)
    (hp : 3 ≤ j) (hl : ∀ y, L y → layer F j y)
    (hx : panel D F j 1 x) :
    r + cnt L ≤ rowCnt D (panel D F j 1) x + cnt (layer F j) + rowCnt D L x := by
  let P := panel D F j 1
  let T := layer F j
  let W := fun z => T z ∧ ¬ L z
  have h1 : cnt (D x) ≤ rowCnt D P x + (cnt W + rowCnt D L x) := by
    apply le_trans _ (Nat.add_le_add_left (cnt_or_le _ _) _)
    apply cnt_cover
    intro y e
    have hh := q.sealed_next (j := j-1) (Or.inl (by omega)) hx e
    rw [Nat.sub_add_cancel (show 1 ≤ j by omega)] at hh
    rcases hh with h|h
    · exact Or.inl ⟨h,e⟩
    by_cases hy : L y
    · exact Or.inr (Or.inr ⟨hy,e⟩)
    exact Or.inr (Or.inl ⟨h,hy⟩)
  have h2 : cnt W + cnt L = cnt T := cnt_sub _ _ hl
  have := c.deg x
  change r+cnt L ≤ rowCnt D P x+cnt T+rowCnt D L x
  omega

end CH.Wide
