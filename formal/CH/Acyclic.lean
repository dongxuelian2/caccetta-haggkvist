module

public import CH.Cycles
public import Mathlib.Combinatorics.Pigeonhole

/-!
Small vertex sets admit a trimming order with no loss. In contrast to a
mass bound this uses the number of vertices, including those of tiny mass.
-/
@[expose] public section

namespace CH
open Finset
open scoped Classical
variable {V : Type} [Fintype V] {D : V → V → Prop} {g : ℕ}

theorem small_sink (hg : GirthAtLeast D g) (P : V → Prop) (hp : ∃ x, P x)
    (hc : (univ.filter P).card < g) :
    ∃ x, P x ∧ ∀ y, P y → ¬ D x y := by
  by_contra! h
  have h' (x : Subtype P) : ∃ y : Subtype P, D x.val y.val := by
    obtain ⟨y,hy,e⟩ := h x.val x.property
    exact ⟨⟨y,hy⟩,e⟩
  choose f hf using h'
  obtain ⟨x,hx⟩ := hp
  let v := fun i : ℕ => (f^[i] ⟨x,hx⟩).val
  have he (i : ℕ) (_ : i < g) : D (v i) (v (i+1)) := by
    unfold v
    rw [Function.iterate_succ_apply']
    exact hf _
  have hm : Set.MapsTo v (range g : Set ℕ) ((univ.filter P : Finset V) : Set V) :=
    fun i _ => mem_filter.mpr ⟨mem_univ _, (f^[i] ⟨x,hx⟩).property⟩
  obtain ⟨i, hi, j, hj, hne, heq⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to (by simpa only [card_range] using hc) hm
  have hbad (a b : ℕ) (hab : a < b) (hb : b < g) (h : v a = v b) : False := by
    have hs := segment he a (b-a) (by omega)
    rw [Nat.add_sub_of_le hab.le, ← h] at hs
    exact hg (b-a) (by omega) (by omega) _ hs
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hbad i j hlt (mem_range.mp hj) heq
  · exact hbad j i hgt (mem_range.mp hi) heq.symm

theorem peelable_small (hg : GirthAtLeast D g) (w : V → ℝ) (P : V → Prop)
    (hc : (univ.filter P).card < g) : Peelable D w P 0 := by
  intro Q hQP hne
  have hsub : univ.filter Q ⊆ univ.filter P := fun v h =>
    mem_filter.mpr ⟨mem_univ _, hQP v (mem_filter.mp h).2⟩
  obtain ⟨x,hx,hs⟩ := small_sink hg Q hne ((card_le_card hsub).trans_lt hc)
  refine ⟨x,hx,?_⟩
  apply le_of_eq
  apply sum_eq_zero
  intro y _
  have hn : ¬ (Q y ∧ D x y) := fun e => hs y e.1 e.2
  simp [hn]

noncomputable def unitWeight (r : ℕ) (_ : V) := (1:ℝ)/(r:ℝ)

theorem unit_mass (r : ℕ) (P : V → Prop) :
    mass (unitWeight r) P = ((univ.filter P).card:ℝ)/(r:ℝ) := by
  unfold mass unitWeight
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  ring

theorem unit_degree {r : ℕ} (hr : 0 < r) (hdeg : ∀ v, r ≤ (univ.filter (D v)).card)
    (v : V) : 1 ≤ mass (unitWeight r) (D v) := by
  rw [unit_mass, le_div_iff₀ (by exact_mod_cast hr : 0 < (r:ℝ)), one_mul]
  exact_mod_cast hdeg v

theorem unit_ball (D : V → V → Prop) (r : ℕ) (i : ℕ) (x : V) :
    massOut D (unitWeight r) i x = ((univ.filter (Short D i x)).card:ℝ)/(r:ℝ) :=
  unit_mass r (Short D i x)

theorem exact_rounding {r : ℕ} (hr : 0 < r) (hrg : r < g) {i : ℕ} {x : V}
    (h : (i:ℝ)-1/(g:ℝ) ≤ massOut D (unitWeight r) i x) :
    (i:ℝ) ≤ massOut D (unitWeight r) i x := by
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast hr
  have hg0 : 0 < (g:ℝ) := by exact_mod_cast hr.trans hrg
  have he : 1/(g:ℝ)*(r:ℝ) < 1 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hg0]
    simpa using (show (r:ℝ) < (g:ℝ) by exact_mod_cast hrg)
  rw [unit_ball, le_div_iff₀ hr0] at h ⊢
  let n := (univ.filter (Short D i x)).card
  have hm : (i:ℝ)*(r:ℝ) < (n:ℝ)+1 := by
    dsimp [n]
    linarith only [he,h]
  have hh : i*r < n+1 := by exact_mod_cast hm
  exact_mod_cast (show i*r ≤ n by omega)

end CH
