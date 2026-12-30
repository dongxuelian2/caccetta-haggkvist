module

public import CH.IntegerCut

/-!
A set of g vertices supporting at least one internal arc at every row
gives exactly one. We only need the resulting positive-ball growth
and the common exits. No uniqueness of the witnessing set is assumed.
-/
@[expose] public section

namespace CH
open Finset
open scoped Classical
variable {V : Type} [Fintype V] {D : V → V → Prop} {g : ℕ}
  {B Z : V → Prop} {x : V}

def CommonExits (D : V → V → Prop) (g : ℕ) (x : V) : Prop :=
  ∃ B Z : V → Prop, B x ∧ cnt B = g ∧ cnt Z = g-1 ∧
    (∀ y, B y → 1 ≤ rowCnt D B y) ∧ ∀ y, B y → ∀ z, Z z → D y z

omit [Fintype V] in
theorem Short.not_self (hg : GirthAtLeast D g) {i : ℕ} (hi : i < g)
    (x : V) : ¬ Short D i x x := by
  rintro ⟨k,hk,hki,h⟩
  exact hg k hk (by omega) x h

theorem gain_inside (hg : GirthAtLeast D g) (hb : cnt B = g)
    (hrow : ∀ y, B y → 1 ≤ rowCnt D B y) (hx : B x)
    {i : ℕ} (hi : 1 ≤ i) (hi' : i < g) :
    rowCnt D B x + i ≤ cnt (fun y => B y ∧ Short D i x y) + 1 := by
  induction i,hi using Nat.le_induction with
  | base => simp only [short_one,rowCnt,le_refl]
  | succ i hi ih =>
    let R := fun j y => B y ∧ Short D j x y
    have hc : cnt (R i) < g := by
      rw [← hb]
      exact cnt_strict (fun _ h => h.1) hx fun h => Short.not_self hg (by omega) x h.2
    have hh : rowCnt D B x + i ≤ cnt (R i)+1 := ih (by omega)
    have hp : 0 < cnt (R i) := by have := hrow x hx; omega
    obtain ⟨y,hy,hs⟩ := small_sink hg (R i) (cnt_iff.mp hp) hc
    obtain ⟨z,hz,he⟩ := cnt_iff.mp (hrow y hy.1)
    have hm : cnt (R i) < cnt (R (i+1)) :=
      cnt_strict (fun _ h => ⟨h.1,h.2.mono (Nat.le_succ _)⟩)
        (x := z) ⟨hz,hy.2.extend he⟩ (fun h => hs z h he)
    change rowCnt D B x + (i+1) ≤ cnt (R (i+1)) + 1
    omega

theorem single_inside (hg : GirthAtLeast D g) (hsize : 2 ≤ g) (hb : cnt B = g)
    (hrow : ∀ y, B y → 1 ≤ rowCnt D B y) (hx : B x) : rowCnt D B x = 1 := by
  have hc : cnt (fun y => B y ∧ Short D (g-1) x y) < cnt B :=
    cnt_strict (fun _ h => h.1) hx (fun h => Short.not_self hg (by omega) x h.2)
  have := gain_inside hg hb hrow hx (show 1 ≤ g-1 by omega) (by omega)
  have := hrow x hx
  omega

theorem common_exits_of_cover (hg : GirthAtLeast D g) (hsize : 2 ≤ g)
    (hdeg : ∀ x, g ≤ cnt (D x)) (hb : cnt B = g) (hz : cnt Z ≤ g-1)
    (hrow : ∀ y, B y → 1 ≤ rowCnt D B y)
    (hc : ∀ y, B y → ∀ z, D y z → B z ∨ Z z) (hx : B x) :
    cnt Z = g-1 ∧ ∀ y, B y → CommonExits D g y := by
  have hl (y : V) (hy : B y) : g ≤ 1 + rowCnt D Z y := by
    have h1 : cnt (D y) ≤ rowCnt D B y + rowCnt D Z y :=
      cnt_cover fun z e => (hc y hy z e).imp (fun h => ⟨h,e⟩) (fun h => ⟨h,e⟩)
    rw [single_inside hg hsize hb hrow hy] at h1
    exact (hdeg y).trans h1
  have hh : rowCnt D Z x ≤ cnt Z := cnt_mono fun _ h => h.1
  have hz' : cnt Z = g-1 := by have := hl x hx; omega
  refine ⟨hz',fun y hy => ⟨B,Z,hy,hb,hz',hrow,?_⟩⟩
  intro a ha z h
  have hcnt : cnt Z ≤ rowCnt D Z a := by have := hl a ha; omega
  exact (cnt_eq_of_subset (P := fun b => Z b ∧ D a b) (fun _ hb' => hb'.1) hcnt h).2

end CH
