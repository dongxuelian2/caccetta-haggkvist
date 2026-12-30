module

public import CH.CommonExits

/-!
An expanding list may start at the neighbours of a single vertex or
at a common set of g−1 exits. Level zero is empty in both cases.
-/
@[expose] public section

namespace CH
open Finset
open scoped Classical
variable {V : Type} [Fintype V] {D : V → V → Prop} {F : ℕ → V → Prop}
  {g j v : ℕ}

structure Front (D : V → V → Prop) (g : ℕ) (F : ℕ → V → Prop) : Prop where
  zero : ∀ x, ¬ F 0 x
  first : g-1 ≤ cnt (F 1)
  step : ∀ i x, F i x → F (i+1) x
  next : ∀ i x y, F i x → D x y → F (i+1) y

namespace Front

def tailSet (F : ℕ → V → Prop) (j k : ℕ) := fun z => F j z ∧ ¬ F (j-k) z

theorem incl (h : Front D g F) {i j : ℕ} (hij : i ≤ j) {x : V} (hx : F i x) : F j x := by
  induction j,hij using Nat.le_induction with
  | base => exact hx
  | succ j _ ih => exact h.step j _ ih

theorem cnt_le (h : Front D g F) {i j : ℕ} (hij : i ≤ j) : cnt (F i) ≤ cnt (F j) :=
  cnt_mono fun _ hx => h.incl hij hx

theorem size_tail (h : Front D g F) (j k : ℕ) :
    cnt (tailSet F j k) + cnt (F (j-k)) = cnt (F j) :=
  cnt_sub _ _ fun _ hx => h.incl (Nat.sub_le _ _) hx

theorem incl_tail (h : Front D g F) {k : ℕ} (x : V) (hx : tailSet F j k x) :
    tailSet F j (k+1) x :=
  ⟨hx.1,fun he => hx.2 (h.incl (by omega) he)⟩

theorem prev_tail (h : Front D g F) {k : ℕ} (x y : V) (hx : F j x)
    (e : D x y) (hy : tailSet F j k y) : tailSet F j (k+1) x := by
  refine ⟨hx,fun hn => ?_⟩
  by_cases ht : j ≤ k+1
  · rw [Nat.sub_eq_zero_of_le ht] at hn
    exact h.zero _ hn
  exact hy.2 (h.incl (by omega) (h.next _ x y hn e))

omit [Fintype V] in
theorem cover (F : ℕ → V → Prop) (j k : ℕ) {x : V} (hx : F j x) :
    F (j-k) x ∨ tailSet F j k x := or_iff_not_imp_left.mpr fun h => ⟨hx,h⟩

theorem prior (h : Front D g F) {k : ℕ} {x y : V}
    (hx : F (j-(k+1)) x) (e : D x y) : F (j-k) y := by
  by_cases ht : j ≤ k+1
  · rw [Nat.sub_eq_zero_of_le ht] at hx
    exact (h.zero _ hx).elim
  exact h.incl (by omega) (h.next _ _ _ hx e)

/-- If the last level has a viable first vertex then retaining a small
part of it is already impossible. -/
theorem no_seed (h : Front D g F) (hg : GirthAtLeast D g) (hsize : 480 ≤ g)
    (hdeg : ∀ x, g ≤ cnt (D x)) (hj : j ≤ g/2)
    (hF : cnt (F j) ≤ (j+1)*g) (hv : v < g)
    (hb : cnt (tailSet F j 1) ≤ g+v)
    (ha : cnt (tailSet F j 2) ≤ 3*g)
    (hq : cnt (tailSet F j 3) ≤ 4*g)
    (hrow : ∀ y, tailSet F j 1 y →
      v+1 ≤ rowCnt D (fun z => F (j-1) z ∨ tailSet F j 1 z) y) :
    ¬∃ y, tailSet F j 1 y ∧ (v+2)/2 ≤ rowCnt D (F (j-1)) y := by
  intro hfirst
  let C := F (j-1)
  let B := tailSet F j 1
  let A := tailSet F j 2
  let Q := tailSet F j 3
  have hseed := hfirst
  obtain ⟨y,hy,-⟩ := hseed
  have hp : 0 < cnt B := cnt_pos hy
  obtain ⟨U,hU,hu,hkeep⟩ := keep_rows hg hsize hv hb hrow hfirst
    (show 1 ≤ min (v+24) (cnt B) by omega) (min_le_right _ _)
  let P := fun z => C z ∨ U z
  have hP (z : V) (hz : P z) : F j z :=
    hz.elim (fun hz' => h.incl (Nat.sub_le _ _) hz') (fun hz' => (hU z hz').1)
  have hne : ∃ z, P z := by
    obtain ⟨z,hz⟩ := cnt_iff.mp (show 0 < cnt U by omega)
    exact ⟨z,Or.inr hz⟩
  have hmiss := cnt_sub B U hU
  change cnt B ≤ g+v at hb
  change cnt U = min (v+24) (cnt B) at hu
  have hsmall : cnt (fun z => B z ∧ ¬ U z) ≤ g-24 := by omega
  apply integer_cut hg hsize P Q A U hne hj ((cnt_mono hP).trans hF) hq ha
    (show 0 < (v+2)/2 by omega) (by omega)
    (fun z hz => h.incl_tail z (hU z hz)) (h.incl_tail (k := 2))
    (fun x z hx _ e hz => h.prev_tail x z (hP x hx) e (hU z hz))
    (fun x z hx _ e hz => h.prev_tail x z (hP x hx) e hz)
  · intro x hx hn
    have hx' : F (j-2) x := (cover F j 2 (hP x hx)).resolve_right hn
    exact (hdeg x).trans (cnt_mono fun z e => ⟨Or.inl (h.prior (j := j) (k := 1) hx' e),e⟩)
  · intro x hx _ hn
    have hx' : C x := hx.resolve_right hn
    have hh : cnt (D x) ≤ rowCnt D P x + cnt (fun z => B z ∧ ¬ U z) := by
      apply row_cover
      intro z e
      have hz : F j z := h.prior (j := j) (k := 0) hx' e
      rcases cover F j 1 hz with hc|hb'
      · exact Or.inl (Or.inl hc)
      by_cases h' : U z
      · exact Or.inl (Or.inr h')
      · exact Or.inr ⟨hb',h'⟩
    have := hdeg x
    omega
  · exact fun x _ hx => hkeep x hx

end Front
end CH
