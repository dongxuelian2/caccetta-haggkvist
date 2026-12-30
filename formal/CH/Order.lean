module

public import CH.Linear

/-!
A finite, unconditional bound for arbitrary positive weights, and the
corresponding statement in terms of vertex counts and minimum outdegree.
The smaller errors studied later in the paper are not asserted here.
-/

@[expose] public section

namespace CH
open Finset
open scoped Classical

variable {V : Type} [Fintype V] [Nonempty V] {D : V → V → Prop} {g : ℕ} {w : V → ℝ}

theorem unit_order (hg : GirthAtLeast D g) (hsize : 240 ≤ g)
    (hw : ∀ v, 0 < w v) (hdeg : ∀ v, 1 ≤ mass w (D v)) :
    ((g:ℝ)-1)*(1-24/(g:ℝ)) < ∑ v, w v := by
  let m := (g-1)/2
  let n := g/2
  have hmn : m+n+1 = g := by dsimp [m,n]; omega
  have hm : m ≤ g/2 := by dsimp [m]; omega
  have hm' : (m:ℝ)+(n:ℝ)+1 = (g:ℝ) := by exact_mod_cast hmn
  obtain ⟨x, hx⟩ := incoming_witness D w hw m _
    (fun v => linear_growth hg hsize hw hdeg v m hm)
  have hy := linear_growth hg hsize hw hdeg x n le_rfl
  have hd := mass_disjoint hg (show n+m < g by omega) w (fun v => (hw v).le) x
  have he : (g:ℝ)-1 = (m:ℝ)+(n:ℝ) := by linarith only [hm']
  rw [he, add_mul]
  linarith only [hx, hy, hd, hw x]

theorem weighted_order (hg : GirthAtLeast D g) (hsize : 240 ≤ g)
    (hw : ∀ v, 0 < w v) {r : ℝ} (hr : 0 < r) (hdeg : ∀ v, r ≤ mass w (D v)) :
    ((g:ℝ)-1)*(1-24/(g:ℝ))*r < ∑ v, w v := by
  let a := fun v => w v * r⁻¹
  have ha (v : V) : 0 < a v := mul_pos (hw v) (inv_pos.mpr hr)
  have hn (x : V) : 1 ≤ mass a (D x) := by
    have he : mass a (D x) = mass w (D x) * r⁻¹ := by
      unfold mass
      rw [sum_mul]
      apply sum_congr rfl
      intro v _
      by_cases h : D x v <;> simp [h, a]
    rw [he, ← div_eq_mul_inv, le_div_iff₀ hr, one_mul]
    exact hdeg _
  have h := unit_order hg hsize ha hn
  simp only [a, ← sum_mul] at h
  rw [← div_eq_mul_inv] at h
  exact (lt_div_iff₀ hr).mp h

theorem weighted_order_25 (hg : GirthAtLeast D g) (hsize : 240 ≤ g)
    (hw : ∀ v, 0 < w v) {r : ℝ} (hr : 0 < r) (hdeg : ∀ v, r ≤ mass w (D v)) :
    ((g:ℝ)-25)*r < ∑ v, w v := by
  have hg0 : 0 < (g:ℝ) := by exact_mod_cast (show 0 < g by omega)
  have h1 : (g:ℝ)-25 ≤ ((g:ℝ)-1)*(1-24/(g:ℝ)) := by
    have he := div_mul_cancel₀ (24:ℝ) hg0.ne'
    linarith only [he, div_pos (by norm_num : (0:ℝ) < 24) hg0]
  exact (mul_le_mul_of_nonneg_right h1 hr.le).trans_lt (weighted_order hg hsize hw hr hdeg)

/-- Available as an input to further applications of marked_layers. -/
theorem valid_25 (hsize : 240 ≤ g) : Valid g ((g:ℝ)-25) := by
  apply valid_of_rows
  intro W _ _ G a hg ha
  obtain ⟨x, _, hx⟩ := exists_min_image (univ : Finset W)
    (fun v => mass a (G v)) univ_nonempty
  refine ⟨x, ?_⟩
  by_cases h : 0 < mass a (G x)
  · exact (weighted_order_25 hg hsize ha h (fun v => hx v (mem_univ v))).le
  · have h' : mass a (G x) = 0 :=
      le_antisymm (le_of_not_gt h) (mass_nonneg (fun v => (ha v).le) _)
    rw [h', mul_zero]
    exact sum_nonneg fun i _ => (ha i).le

/-- Unweighted specialization. The relation need not be strongly connected.
Loops and opposite arcs are already excluded by the girth hypothesis. -/
theorem order_25 (hg : GirthAtLeast D g) (hsize : 240 ≤ g)
    {r : ℕ} (hr : 0 < r)
    (hdeg : ∀ v, r ≤ (univ.filter (D v)).card) :
    (g-25)*r < Fintype.card V := by
  have hrow (v : V) : (r:ℝ) ≤ mass (fun _ => 1) (D v) := by
    unfold mass
    rw [← sum_filter]
    simpa using (show (r:ℝ) ≤ ((univ.filter (D v)).card:ℝ) by exact_mod_cast hdeg v)
  have h := weighted_order_25 hg hsize (fun _ => zero_lt_one)
    (show 0 < (r:ℝ) by exact_mod_cast hr) hrow
  have hsub : (g:ℝ)-25 = ((g-25:ℕ):ℝ) := by
    rw [Nat.cast_sub (show 25 ≤ g by omega)]
    norm_num
  rw [hsub] at h
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

end CH
