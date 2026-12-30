module

public import CH.SharpGrowth

/-!
Explicit order bound for long directed girth. The loss term is rational
in g. The final two theorems give the simplified form directly for finite
graphs. No fixed point principle or unproved graph estimate is required.
-/
@[expose] public section

namespace CH
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [Nonempty V] {D : V → V → Prop} {g : ℕ} {w : V → ℝ}

theorem sharp_unit_order (hg : GirthAtLeast D g) (hsize : 480 ≤ g)
    (hw : ∀ v, 0 < w v) (hdeg : ∀ v, 1 ≤ mass w (D v)) :
    ((g:ℝ)-1)*(1-loss g) < ∑ v, w v := by
  let m := (g-1)/2
  let n := g/2
  have hmn : m+n+1 = g := by dsimp [m,n]; omega
  have hm : m ≤ g/2 := by dsimp [m]; omega
  have hm' : (m:ℝ)+(n:ℝ)+1 = (g:ℝ) := by exact_mod_cast hmn
  obtain ⟨x, hx⟩ := incoming_witness D w hw m _
    (fun v => sharp_growth hg hsize hw hdeg v m hm)
  have hy := sharp_growth hg hsize hw hdeg x n le_rfl
  have hd := mass_disjoint hg (show n+m < g by omega) w (fun v => (hw v).le) x
  have he : (g:ℝ)-1 = (m:ℝ)+(n:ℝ) := by linarith only [hm']
  rw [he, add_mul]
  linarith only [hx, hy, hd, hw x]

theorem sharp_weighted_order (hg : GirthAtLeast D g) (hsize : 480 ≤ g)
    (hw : ∀ v, 0 < w v) {r : ℝ} (hr : 0 < r) (hdeg : ∀ v, r ≤ mass w (D v)) :
    ((g:ℝ)-1)*(1-loss g)*r < ∑ v, w v := by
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
  have h := sharp_unit_order hg hsize ha hn
  simp only [a, ← sum_mul] at h
  rw [← div_eq_mul_inv] at h
  exact (lt_div_iff₀ hr).mp h


theorem loss_bound (hsize : 480 ≤ g) :
    (g:ℝ)-2-400/(g:ℝ) ≤ ((g:ℝ)-1)*(1-loss g) := by
  let G : ℝ := g
  let K := G-25
  let L := (G-132)/8
  have hG : 480 ≤ G := by dsimp [G]; exact_mod_cast hsize
  have hG0 : 0 < G := by linarith
  have hk : 0 < K := by dsimp [K]; linarith
  have hl : 9*G/100 ≤ L := by dsimp [L]; linarith
  have hl0 : 0 < L := by linarith
  have h1 : 24/K ≤ 27/G := by
    rw [div_le_div_iff₀ hk hG0]
    dsimp only [K]
    linarith
  have h2 : (G-1) * 3/L^2 ≤ 373/G := by
    rw [div_le_div_iff₀ (pow_pos hl0 _) hG0]
    have h3 := mul_self_le_mul_self (show 0 ≤ 9*G/100 by positivity) hl
    nlinarith only [h3, sq_nonneg G, hG0]
  have h3 : (G-1) * (1/K) = 1+24/K := by
    rw [← mul_div_assoc, mul_one]
    apply mul_right_cancel₀ hk.ne'
    rw [add_mul, one_mul, div_mul_cancel₀ _ hk.ne', div_mul_cancel₀ _ hk.ne']
    dsimp only [K]
    ring
  have h4 : (27:ℝ)/G + 373/G = 400/G := by rw [← add_div]; norm_num
  change G-2-400/G ≤ (G-1)*(1-(1/K+3/L^2))
  rw [mul_sub, mul_one, mul_add, h3, ← mul_div_assoc]
  linarith only [h1,h2,h4]

theorem finite_weighted_order (hg : GirthAtLeast D g) (hsize : 480 ≤ g)
    (hw : ∀ v, 0 < w v) {r : ℝ} (hr : 0 < r) (hdeg : ∀ v, r ≤ mass w (D v)) :
    ((g:ℝ)-2-400/(g:ℝ))*r < ∑ v, w v :=
  (mul_le_mul_of_nonneg_right (loss_bound hsize) hr.le).trans_lt
    (sharp_weighted_order hg hsize hw hr hdeg)

/-- The order N of an unweighted graph satisfies N/r > g-2-400/g. -/
theorem finite_order (hg : GirthAtLeast D g) (hsize : 480 ≤ g)
    {r : ℕ} (hr : 0 < r)
    (hdeg : ∀ v, r ≤ (univ.filter (D v)).card) :
    (g:ℝ)-2-400/(g:ℝ) < (Fintype.card V:ℝ) / r := by
  have hrow (v : V) : (r:ℝ) ≤ mass (fun _ => 1) (D v) := by
    unfold mass
    rw [← sum_filter]
    simpa using (show (r:ℝ) ≤ ((univ.filter (D v)).card:ℝ) by exact_mod_cast hdeg v)
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have h := finite_weighted_order hg hsize (fun _ => zero_lt_one) hr' hrow
  rw [lt_div_iff₀ hr']
  simpa using h

/-- Integer form. In particular, when the girth exceeds 400r a
putative failure of the additive-one bound is forced to be an equality. -/
theorem integer_order (hg : GirthAtLeast D g) (hsize : 480 ≤ g)
    {r : ℕ} (hr : 0 < r)
    (hdeg : ∀ v, r ≤ (univ.filter (D v)).card) :
    (g-2) * g * r < Fintype.card V * g + 400 * r := by
  have h := finite_order hg hsize hr hdeg
  have hg' : 0 < (g:ℝ) := by exact_mod_cast (show 0 < g by omega)
  rw [lt_div_iff₀ (show 0 < (r:ℝ) by exact_mod_cast hr)] at h
  have h1 := mul_lt_mul_of_pos_right h hg'
  have h2 := congrArg (fun u => u * (r:ℝ)) (div_mul_cancel₀ (400:ℝ) hg'.ne')
  have hh : ((g:ℝ)-2)*g*r < (Fintype.card V:ℝ)*g + 400*r := by
    linarith only [h1,h2]
  have hsub : (g:ℝ)-2 = ((g-2:ℕ):ℝ) := by
    rw [Nat.cast_sub (show 2 ≤ g by omega)]
    norm_num
  rw [hsub] at hh
  exact_mod_cast hh

end CH
