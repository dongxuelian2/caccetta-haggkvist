module

public import CH.InteriorExterior

/-!
At a slow layer, a vertex sending almost all of its mass out of the
prefix gains at least 1/8 over the ordinary half-radius trial bound.
-/
@[expose] public section

namespace CH
open Finset
open scoped Classical

theorem half_gain {g : ℕ} (hsize : 10000000 ≤ g) :
    let n : ℝ := (g/2 : ℕ)
    let G : ℝ := g
    n*(1-loss g)+1/8 ≤ n*(1-loss g)/(2*G) + (n*(1-outerLoss g)-8/G-1/15) := by
  intro n G
  have hG : 10000000 ≤ G := by dsimp [G]; exact_mod_cast hsize
  have hg : 0 < G := by linarith
  have hn : (G-1)/2 ≤ n := radius_lower g
  have hn' : n ≤ G/2 := half_radius (le_refl (g/2))
  have hn0 : 0 ≤ n := by linarith
  have hr : 9/10 ≤ 1-loss g := by
    have h1 : 400/G ≤ 1 := by rw [div_le_iff₀ hg]; linarith
    have h2 : G-2-400/G ≤ (G-1)*(1-loss g) := loss_bound (by omega)
    apply le_of_mul_le_mul_left _ (show 0 < G-1 by linarith)
    linarith only [hG, h1, h2]
  have hinner : 1/5 ≤ n*(1-loss g)/(2*G) := by
    rw [le_div_iff₀ (by linarith only [hg] : 0 < 2*G)]
    linarith only [hG, hn, mul_le_mul_of_nonneg_left hr hn0]
  have hgap : outerLoss g - loss g ≤ 3/(G/16)^2 := by
    have h : 0 ≤ 3/((G-132)/8)^2 := div_nonneg (by norm_num) (sq_nonneg _)
    unfold outerLoss loss
    dsimp only [G] at *
    linarith only [h]
  have herr : n * (3/(G/16)^2) ≤ 384/G := by
    rw [← mul_div_assoc, div_le_div_iff₀ (pow_pos (by positivity : 0 < G/16) 2) hg]
    linarith only [mul_le_mul_of_nonneg_right hn' hg.le]
  have hsmall : 384/G + 8/G ≤ 1/120 := by
    rw [← add_div, div_le_iff₀ hg]
    linarith only [hG]
  linarith only [hinner, herr, mul_le_mul_of_nonneg_left hgap hn0, hsmall]

variable {V : Type} [Fintype V] {D : V → V → Prop} {g : ℕ} {w : V → ℝ}

/-- High growth is judged at the larger of the two complementary radii. -/
def High (D : V → V → Prop) (w : V → ℝ) (g : ℕ) (y : V) : Prop :=
  (((g/2:ℕ):ℝ)*(1-loss g)+1/8) ≤ massOut D w (g/2) y

theorem high_of_small_inside (hg : GirthAtLeast D g) (hsize : 10000000 ≤ g)
    (hw : ∀ v, 0 < w v) (hdeg : ∀ v, 1 ≤ mass w (D v))
    {F Z : V → Prop} (hp : mass w F ≤ (g:ℝ)/35)
    (hnext : ∀ x v, F x → D x v → ¬ F v → Z v)
    (hz : mass w Z ≤ 1-1/(2*(g:ℝ)))
    {y : V} (hy : F y) (hl : mass w (fun v => D y v ∧ F v) ≤ 1/16) :
    High D w g y := by
  have hg0 : 0 < (g:ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hw0 := fun v => (hw v).le
  have hz1 : mass w Z ≤ 1 := by
    linarith only [hz, show 0 ≤ 1/(2*(g:ℝ)) by positivity]
  have hbound (x : V) (hx : F x) : mass w (fun v => D x v ∧ ¬ F v) ≤ mass w Z :=
    mass_mono hw0 fun v h => hnext _ v hx h.1 h.2
  have hs (x : V) (hx : F x) : 1/(2*(g:ℝ)) ≤ mass w (fun v => F v ∧ D x v) := by
    have hcomm : (fun v => F v ∧ D x v) = (fun v => D x v ∧ F v) := by
      ext v
      exact and_comm
    rw [hcomm]
    linarith only [hbound x hx, hz, mass_pair w (D x) F, hdeg x]
  have he : 15/16 ≤ mass w (fun v => D y v ∧ ¬ F v) := by
    linarith only [hl, mass_pair w (D y) F, hdeg y]
  have hlost (x : V) (hx : F x) : mass w (fun v => D x v ∧ ¬ near D F y 1 v) ≤ 1/16 := by
    let R := fun v => D y v ∧ ¬ F v
    have hdiff : mass w (fun v => D x v ∧ ¬ near D F y 1 v) ≤
        mass w (fun v => Z v ∧ ¬ R v) := by
      apply mass_mono hw0
      rintro v ⟨e,h⟩
      exact ⟨hnext _ v hx e (fun t => h (.inl t)),
        fun hr => h (.inr ((short_one _ _ _).mpr hr.1))⟩
    rw [mass_diff w Z R (fun v h => hnext _ v hy h.1 h.2)] at hdiff
    dsimp only [R] at hdiff
    linarith only [hdiff, hz1, he]
  have hi := interior hg (by omega) hw hy hs (g/2) le_rfl
  have ho := exterior hg (by omega) hw hdeg hp hy he ((hbound y hy).trans hz1) hlost
    (g/2) le_rfl (by omega)
  have heq := mass_pair w (Short D (g/2) y) F
  have hcomm : (fun v => F v ∧ Short D (g/2) y v) =
      (fun v => Short D (g/2) y v ∧ F v) := by ext v; exact and_comm
  rw [hcomm] at hi
  unfold High
  change _ ≤ mass w (Short D (g/2) y)
  rw [← heq]
  exact (half_gain hsize).trans (add_le_add hi ho)

end CH
