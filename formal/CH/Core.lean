module

public import CH.Returns
public import CH.BoundaryMean

/-!
Inside a nonempty set with an internal successor at each vertex,
at least g vertices have at most |S|+1−g internal out-neighbours.
-/
@[expose] public section

namespace CH.Reverse
open Finset
open scoped Classical

variable {V : Type} [Fintype V] {D : V → V → Prop} {S : V → Prop}
  {g i : ℕ} {x : V}

omit [Fintype V] in
theorem backwards {y : V} (h : Walk (fun a b => D b a) i x y) : Walk D i y x := by
  induction h with
  | nil v => exact Walk.nil v
  | step e _ ih => exact ih.append (.step e (.nil _))

omit [Fintype V] in
theorem reverse_girth (hg : GirthAtLeast D g) :
    GirthAtLeast (fun a b => D b a) g :=
  fun k hk hkg v w => hg k hk hkg v (backwards w)

theorem live_core (D : V → V → Prop) (S : V → Prop)
    (hne : ∃ x, S x) (hrow : ∀ x, S x → 1 ≤ rowCnt D S x) :
    ∃ C : V → Prop, (∃ x, C x) ∧ (∀ x, C x → S x) ∧ ∀ x, C x → ∃ y, C y ∧ D y x := by
  suffices ∀ a : ℕ, cnt S = a →
      ∃ C : V → Prop, (∃ x, C x) ∧ (∀ x, C x → S x) ∧ ∀ x, C x → ∃ y, C y ∧ D y x from
    this _ rfl
  intro a
  induction a using Nat.strong_induction_on generalizing S with
  | ind a ih =>
    intro he
    by_cases hb : ∀ x, S x → ∃ y, S y ∧ D y x
    · exact ⟨S,hne,fun _ h => h,hb⟩
    push Not at hb
    obtain ⟨x,hx,hb⟩ := hb
    let T := fun y => S y ∧ y ≠ x
    have ht (y) (hy : S y) : ∃ z, T z ∧ D y z := by
      obtain ⟨z,hz,e⟩ := cnt_iff.mp (hrow y hy)
      exact ⟨z,⟨hz,fun eq => hb y hy (eq ▸ e)⟩,e⟩
    have hlt : cnt T < a := by
      rw [← he]
      exact cnt_strict (fun _ h => h.1) hx fun h => h.2 rfl
    obtain ⟨C,hC,hs,hc⟩ := ih _ hlt T ((ht x hx).imp fun _ h => h.1)
      (fun y hy => cnt_iff.mpr (ht y hy.1)) rfl
    exact ⟨C,hC,fun y hy => (hs y hy).1,hc⟩

theorem pred_count (hg : GirthAtLeast D g) (hx : S x)
    (hpred : ∀ z, S z → ∃ y, S y ∧ D y z) (hi : i < g) :
    i+1 ≤ cnt (fun y => S y ∧ (y = x ∨ Short D i y x)) := by
  let R := fun i y => S y ∧ (y = x ∨ Short D i y x)
  have hm (j) : R j x := ⟨hx,Or.inl rfl⟩
  change i+1 ≤ cnt (R i)
  induction i with
  | zero => exact cnt_pos (hm 0)
  | succ i ih =>
    by_cases hl : cnt (R i) < g
    · obtain ⟨z,hz,hs⟩ := small_sink (reverse_girth hg) (R i) ⟨x,hm i⟩ hl
      obtain ⟨y,hy,e⟩ := hpred z hz.1
      have hp : Short D (i+1) y x := by
        rcases hz.2 with rfl|⟨k,hk,hki,w⟩
        · exact ⟨1,by omega,by omega,.step e (.nil _)⟩
        · exact ⟨k+1,by omega,by omega,.step e w⟩
      have hlt : cnt (R i) < cnt (R (i+1)) :=
        cnt_strict (fun _ h => ⟨h.1,h.2.imp_right (·.mono (Nat.le_succ _))⟩)
          (x := y) ⟨hy,Or.inr hp⟩ (fun hy' => hs y hy' e)
      have := ih (by omega)
      omega
    · have hh : cnt (R i) ≤ cnt (R (i+1)) :=
        cnt_mono (fun _ h => ⟨h.1,h.2.imp_right (·.mono (Nat.le_succ _))⟩)
      omega

theorem many_short_rows (hg : GirthAtLeast D g) (hg2 : 2 ≤ g)
    (hne : ∃ x, S x) (hrow : ∀ x, S x → 1 ≤ rowCnt D S x) :
    g ≤ cnt (fun x => S x ∧ rowCnt D S x + g ≤ cnt S + 1) := by
  obtain ⟨C,hc,hs,hp⟩ := live_core D S hne hrow
  have hc' : g ≤ cnt C := by
    by_contra! h
    obtain ⟨x,hx,hx'⟩ := small_sink (reverse_girth hg) C hc h
    obtain ⟨y,hy,e⟩ := hp x hx
    exact hx' y hy e
  apply hc'.trans
  apply cnt_mono
  intro x hx
  refine ⟨hs x hx,?_⟩
  have hh := pred_count hg hx hp (show g-2 < g by omega)
  have hb : cnt (fun y => C y ∧ (y = x ∨ Short D (g-2) y x)) + rowCnt D S x ≤ cnt S := by
    apply cnt_disjoint_le (fun y h => hs y h.1) (fun _ h => h.1)
    rintro y ⟨_,rfl|hh'⟩ ⟨_,e⟩
    · exact hg 1 (by omega) (by omega) _ (.step e (.nil _))
    · exact complementary hg (show 1+(g-2) < g by omega) ⟨1,by decide,le_rfl,.step e (.nil _)⟩ hh'
  omega

theorem internal_gain (hg : GirthAtLeast D g)
    (hrow : ∀ y, S y → 1 ≤ rowCnt D S y) (hx : S x)
    (hi : 1 ≤ i) (hi' : rowCnt D S x + i ≤ g+1) :
    rowCnt D S x + i ≤ cnt (fun y => S y ∧ Short D i x y) + 1 := by
  induction i,hi using Nat.le_induction with
  | base => simp only [short_one,rowCnt,le_refl]
  | succ i hi ih =>
    let R := fun j y => S y ∧ Short D j x y
    have hh : rowCnt D S x + i ≤ cnt (R i)+1 := ih (by omega)
    have hm (z) (h : R i z) : R (i+1) z := ⟨h.1,h.2.mono (Nat.le_succ _)⟩
    change rowCnt D S x + (i+1) ≤ cnt (R (i+1)) + 1
    by_cases hc : cnt (R i) < g
    · have hp : 0 < cnt (R i) := by have := hrow x hx; omega
      obtain ⟨y,hy,hs⟩ := small_sink hg (R i) (cnt_iff.mp hp) hc
      obtain ⟨z,hz,he⟩ := cnt_iff.mp (hrow y hy.1)
      have := cnt_strict hm (x := z) ⟨hz,hy.2.extend he⟩ (fun h => hs z h he)
      omega
    · have := cnt_mono hm
      omega

end CH.Reverse
