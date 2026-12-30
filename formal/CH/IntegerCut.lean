module

public import CH.IntegerTrim

/-!
A prefix of small mass cannot support a tiny retained top layer on
which all rows survive. The two integer bounds below are 24 on the
preceding level, and t ≥ 1 on the top.
-/
@[expose] public section

namespace CH
open Finset
open scoped Classical
variable {V : Type} [Fintype V] {D : V → V → Prop} {g j t : ℕ}

theorem integer_cut (hg : GirthAtLeast D g) (hsize : 480 ≤ g)
    (P Q A U : V → Prop) (hne : ∃ y, P y)
    (hj : j ≤ g/2) (hP : cnt P ≤ (j+1)*g)
    (hQ : cnt Q ≤ 4*g) (hA : cnt A ≤ 3*g) (ht : 0 < t) (hU : cnt U ≤ 25*t)
    (hUA : ∀ x, U x → A x) (hAQ : ∀ x, A x → Q x)
    (hB : ∀ x y, P x → P y → D x y → U y → A x)
    (hC : ∀ x y, P x → P y → D x y → A y → Q x)
    (hplain : ∀ x, P x → ¬ A x → g ≤ rowCnt D P x)
    (hpen : ∀ x, P x → A x → ¬ U x → 24 ≤ rowCnt D P x)
    (htop : ∀ x, P x → U x → t ≤ rowCnt D P x) : False := by
  let G : ℝ := g
  let H := ((((g+1)/2 : ℕ)):ℝ)-25
  let w : V → ℝ := unitWeight g
  have hG : 480 ≤ G := by dsimp [G]; exact_mod_cast hsize
  have hG0 : 0 < G := by linarith
  have hw (y : V) : 0 < w y := div_pos zero_lt_one hG0
  have hH : G/2-25 ≤ H := half_lower g
  have hc : 0 < 1/2+1/G := by positivity
  have hθ : 0 < 24/G := by positivity
  have hρ : 0 < (t:ℝ)/G := by positivity
  have h := two_marks_inside hg (fun y => (hw y).le) P Q A U hne (fun y _ => hw y)
    (@valid_25 g (by omega)) (@valid_25 ((g+1)/2) (by omega))
    (by change 1 ≤ G-25; linarith) (by linarith) hc hθ hρ (linear_cost hG)
    hUA hAQ hB hC
    (fun x hx ha => by
      have hh := cnt_uniform (g := g) (hplain x hx ha)
      rwa [div_self hG0.ne'] at hh)
    (fun x hx ha hu => by simpa only [Nat.cast_ofNat] using
      (cnt_uniform (g := g) (hpen x hx ha hu)))
    (fun x hx hu => cnt_uniform (htop x hx hu))
  have hp : mass w P ≤ G/2+1 := by
    rw [cnt_mass]
    apply le_trans _ (add_le_add_left (half_radius hj) 1)
    rw [div_le_iff₀ hG0]
    dsimp only [G]
    exact_mod_cast hP
  have hq : mass w Q ≤ 4 := by
    rw [cnt_mass, div_le_iff₀ hG0]
    dsimp only [G]
    exact_mod_cast hQ
  have ha : mass w A / (24/G) ≤ G/8 := by
    rw [div_le_iff₀ hθ,cnt_mass,div_le_iff₀ hG0]
    change (cnt A:ℝ) ≤ G/8 * (24/G) * G
    rw [mul_assoc,div_mul_cancel₀ _ hG0.ne']
    have h1 : (cnt A:ℝ) ≤ 3*G := by dsimp only [G]; exact_mod_cast hA
    linarith
  have hu : mass w U / ((t:ℝ)/G) ≤ 25 := by
    rw [div_le_iff₀ hρ,cnt_mass,div_le_iff₀ hG0]
    change (cnt U:ℝ) ≤ 25 * ((t:ℝ)/G) * G
    rw [mul_assoc,div_mul_cancel₀ _ hG0.ne']
    exact_mod_cast hU
  have hb := half_charge hG hp
  change H ≤ (1/2+1/G)*mass w P + mass w Q + mass w A/(24/G) + mass w U/((t:ℝ)/G) at h
  linarith only [hG,hH,h,hq,ha,hu,hb]

end CH
