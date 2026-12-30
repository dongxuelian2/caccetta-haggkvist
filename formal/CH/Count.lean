module

public import CH.Slow

/-!
An adaptive trial bound. Through the first floor(g/40) transitions from
index 2, a fast layer earns 1/(2g). An equal charge is allowed for
each 1/32 unit of high-growth vertices encountered so far.
-/
@[expose] public section

namespace CH
open Finset
open scoped Classical
variable {V : Type} [Fintype V] {D : V → V → Prop} {g : ℕ} {w : V → ℝ}

noncomputable def quota (g i : ℕ) : ℝ := (min (i-2) (g/40) : ℕ)

noncomputable def credit (D : V → V → Prop) (w : V → ℝ) (g : ℕ) (x : V) (i : ℕ) :=
  (quota g i - 32 * seenHigh D w g x (i-1)) / (2*(g:ℝ))

noncomputable def trial (D : V → V → Prop) (w : V → ℝ) (g : ℕ) (x : V) (i : ℕ) :=
  (i:ℝ)*(1-loss g) + credit D w g x i

theorem quota_step (g i : ℕ) : quota g (i+1) ≤ quota g i + 1 := by
  unfold quota
  exact_mod_cast (show min (i+1-2) (g/40) ≤ min (i-2) (g/40) + 1 by omega)

theorem loss_ge (hsize : 480 ≤ g) : 1/(g:ℝ) ≤ loss g := by
  have hG : 480 ≤ (g:ℝ) := by exact_mod_cast hsize
  have h1 : 1/(g:ℝ) ≤ 1/((g:ℝ)-25) := by
    rw [div_le_div_iff₀ (by linarith : 0 < (g:ℝ)) (by linarith : 0 < (g:ℝ)-25)]
    linarith
  exact h1.trans (le_add_of_nonneg_right (div_nonneg (by norm_num) (sq_nonneg _)))

theorem credit_initial (D : V → V → Prop) (hw : ∀ v, 0 < w v)
    (g : ℕ) (x : V) {i : ℕ} (hi : i ≤ 2) : credit D w g x i ≤ 0 := by
  have hq : quota g i = 0 := by simp [quota, Nat.sub_eq_zero_of_le hi]
  unfold credit
  rw [hq]
  exact div_nonpos_of_nonpos_of_nonneg
    (by linarith only [(seenHigh_bounds D hw g x (i-1)).1]) (by positivity)

theorem trial_step_le (D : V → V → Prop) (hw : ∀ v, 0 < w v)
    (hsize : 480 ≤ g) (x : V) (i : ℕ) :
    trial D w g x (i+1) ≤ trial D w g x i + (1-1/(2*(g:ℝ))) := by
  have hg0 : 0 < (g:ℝ) := by exact_mod_cast (show 0 < g by omega)
  have h : credit D w g x (i+1) - credit D w g x i ≤ 1/(2*(g:ℝ)) := by
    have hseen := seenHigh_mono D hw g x (show i-1 ≤ i+1-1 by omega)
    unfold credit
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [quota_step g i, hseen]) (by positivity)
  have he : 1/(g:ℝ) = 1/(2*(g:ℝ)) + 1/(2*(g:ℝ)) := by
    rw [← add_div, div_eq_div_iff (by positivity) (by positivity)]
    ring
  unfold trial
  push_cast
  linarith only [loss_ge hsize, he, h]

theorem trial_le (D : V → V → Prop) (hw : ∀ v, 0 < w v)
    (hsize : 480 ≤ g) (x : V) (i : ℕ) : trial D w g x i ≤ (i:ℝ) := by
  induction i with
  | zero => simpa [trial] using credit_initial D hw g x (show 0 ≤ 2 by decide)
  | succ i ih =>
    push_cast
    linarith only [ih, trial_step_le D hw hsize x i,
      show 0 ≤ 1/(2*(g:ℝ)) by positivity]

theorem trial_prev (D : V → V → Prop) (hw : ∀ v, 0 < w v)
    (hsize : 480 ≤ g) (x : V) (j k : ℕ) :
    trial D w g x j - (k:ℝ) ≤ trial D w g x (j-k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    by_cases h : k < j
    · have h1 := trial_step_le D hw hsize x (j-(k+1))
      rw [show j-(k+1)+1 = j-k by omega] at h1
      linarith only [h1, ih, show 0 ≤ 1/(2*(g:ℝ)) by positivity]
    · rw [show j-(k+1) = j-k by omega]
      linarith only [ih]

/-- If the proposed increment exceeds the ordinary one then the layer
is fast or the prefix already exceeds the next trial bound. -/
theorem large_increment (hg : GirthAtLeast D g) (hsize : 10000000 ≤ g)
    (hw : ∀ v, 0 < w v) (hdeg : ∀ v, 1 ≤ mass w (D v)) (x : V)
    {j : ℕ} (hj : 2 ≤ j) (hprev : trial D w g x j ≤ massOut D w j x)
    (hgain : trial D w g x j + 1-loss g < trial D w g x (j+1)) :
    trial D w g x (j+1) ≤ massOut D w (j+1) x := by
  have hsize' : 480 ≤ g := by omega
  have hinc : credit D w g x j < credit D w g x (j+1) := by
    unfold trial at hgain
    push_cast at hgain
    linarith only [hgain]
  unfold credit at hinc
  rw [Nat.add_sub_cancel] at hinc
  have hg0 : 0 < (g:ℝ) := by exact_mod_cast (show 0 < g by omega)
  rw [div_lt_div_iff_of_pos_right (by positivity : 0 < 2*(g:ℝ))] at hinc
  have hq : quota g j < quota g (j+1) := by
    linarith only [hinc, seenHigh_mono D hw g x (show j-1 ≤ j by omega)]
  have hj' : j+1 ≤ g/40+2 := by
    unfold quota at hq
    have h : min (j-2) (g/40) < min (j+1-2) (g/40) := by exact_mod_cast hq
    omega
  by_cases hp : massOut D w j x ≤ (g:ℝ)/35
  · have hf : 1-1/(2*(g:ℝ)) < massOut D w (j+1) x - massOut D w j x := by
      by_contra! h
      linarith only [slow_charge hg hsize hw hdeg x hj hp h, hinc, quota_step g j]
    linarith only [hprev, hf, trial_step_le D hw hsize' x j]
  · have h' : (((j+1):ℕ):ℝ) ≤ (g:ℝ)/35 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 35)]
      exact_mod_cast (show (j+1)*35 ≤ g by omega)
    exact (trial_le D hw hsize' x (j+1)).trans
      (h'.trans ((le_of_not_ge hp).trans (massOut_mono (fun v => (hw v).le) D x (Nat.le_succ j))))

end CH
