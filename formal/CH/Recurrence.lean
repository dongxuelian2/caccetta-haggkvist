module

public import CH.Mass
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
An elementary quadratic majorant for a geometric recurrence. Avoids any
appeal to a limit in the first stage of the distance-ball argument.
-/

@[expose] public section

namespace CH

private noncomputable def quad (K : ℝ) (i : ℕ) : ℝ :=
  K^2 + i * K + (i:ℝ) * ((i:ℝ)-1)/2

theorem geometric_half {u : ℕ → ℝ} {m : ℕ} {K W : ℝ}
    (hK : 1 ≤ K) (h0 : u 0 ≤ W)
    (hu : ∀ i ≤ m, 0 ≤ u i)
    (hstep : ∀ i < m, K * u (i+1) ≤ (K-1) * u i)
    (hm : K^2 ≤ (m:ℝ) * K + (m:ℝ)*((m:ℝ)-1)/2) :
    2 * u m ≤ W := by
  have hkp : 0 < K := by linarith
  have skip (i : ℕ) : (K-1) * quad K (i+1) ≤ K * quad K i := by
    unfold quad
    push_cast
    nlinarith [sq_nonneg (i:ℝ), Nat.cast_nonneg (α := ℝ) i]
  have bound (i : ℕ) (hi : i ≤ m) : u i * quad K i ≤ W * K^2 := by
    induction i with
    | zero =>
      simpa [quad] using mul_le_mul_of_nonneg_right h0 (sq_nonneg K)
    | succ i ih =>
      apply le_trans _ (ih (by omega))
      have hq : 0 ≤ quad K (i+1) := by
        unfold quad
        push_cast
        rw [add_sub_cancel_right]
        exact add_nonneg (add_nonneg (sq_nonneg K)
          (mul_nonneg (by positivity) hkp.le))
          (div_nonneg (mul_nonneg (by positivity) (by positivity)) (by norm_num))
      have h1 := mul_le_mul_of_nonneg_right (hstep i hi) hq
      have h2 := mul_le_mul_of_nonneg_left (skip i) (hu _ (by omega : i ≤ m))
      apply le_of_mul_le_mul_left _ hkp
      linarith only [h1, h2]
  have hq : 2*K^2 ≤ quad K m := by unfold quad; linarith
  have h1 := mul_le_mul_of_nonneg_left hq (hu m le_rfl)
  apply le_of_mul_le_mul_right _ (show 0 < K^2 from pow_pos hkp 2)
  linarith only [bound m le_rfl, h1]

theorem half_parameters {g : ℕ} (hg : 40 ≤ g) :
    let m := (g-1)/2
    let K := 5*(g:ℝ)/8
    K^2 ≤ (m:ℝ) * K + (m:ℝ)*((m:ℝ)-1)/2 := by
  intro m K
  have h : 19 * (g:ℝ) ≤ 40 * (m:ℝ) := by
    exact_mod_cast (show 19*g ≤ 40*m by dsimp [m]; omega)
  have h' : 18*(g:ℝ) + 40 ≤ 40*(m:ℝ) := by
    exact_mod_cast (show 18*g+40 ≤ 40*m by dsimp [m]; omega)
  have h1 := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) g)
  have h2 := mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α := ℝ) m)
  dsimp [K]
  nlinarith only [h1, h2, sq_nonneg (g:ℝ)]

end CH
