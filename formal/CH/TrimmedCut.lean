module

public import CH.TwoMarks

/-!
A prefix estimate with trimming. Only the first mark is created by
trimming. No vertex or row is required to survive on the final level.
-/

@[expose] public section

namespace CH
open Finset
open scoped Classical
variable {V : Type} [Fintype V] {D : V → V → Prop} {g : ℕ} {w : V → ℝ}

theorem trimmed_cut_local (hg : GirthAtLeast D g) (hw : ∀ v, 0 < w v)
    (P Q A B : V → Prop) (hp : ∃ x, P x ∧ ¬ B x) (hBP : ∀ y, B y → P y)
    {K H c θ ρ δ : ℝ}
    (vld : Valid g K) (vhalf : Valid ((g+1)/2) H)
    (hk : 1 ≤ K) (hh : 0 ≤ H) (hc : 0 < c) (ht : 0 < θ) (ht1 : θ ≤ 1)
    (hr : 0 < ρ) {b : ℝ} (hpq : Peelable D w B b) (hδ : ρ + b ≤ δ)
    (hcost : K ≤ (2*K-1) * c)
    (hBA : ∀ y, B y → A y) (hAQ : ∀ y, A y → Q y)
    (hB : ∀ x y, P x → P y → D x y → B y → A x)
    (hA : ∀ x y, P x → P y → D x y → A y → Q x)
    (hplain : ∀ x, P x → ¬ B x → 1 ≤ mass w (fun y => P y ∧ D x y))
    (htop : ∀ x, P x → B x → δ ≤ mass w (fun y => P y ∧ D x y)) :
    H ≤ c * mass w P + mass w Q + mass w A / θ + max 0 (mass w B - 1 + θ) / ρ := by
  let f := min (mass w B) (1-θ)
  have hf : 0 ≤ f := le_min (mass_nonneg (fun v => (hw v).le) B) (sub_nonneg.mpr ht1)
  obtain ⟨d, hd0, hd, hs, hsum, hrow⟩ :=
    trim w hw B f hf (min_le_left _ _) hpq
  let a := fun v => w v - d v
  let R := fun v => P v ∧ d v < w v
  have hpos (v : V) (hv : R v) : 0 < a v := sub_pos.mpr hv.2
  have hw0 := fun v => (hw v).le
  have ha (v : V) : 0 ≤ a v := sub_nonneg.mpr (hd v)
  have haw (v : V) : a v ≤ w v := sub_le_self _ (hd0 v)
  have hRP : ∃ x, R x := by
    obtain ⟨x, hx, hn⟩ := hp
    exact ⟨x, hx, by rw [hs x hn]; exact hw x⟩
  have he (x : V) : mass a (fun y => R y ∧ D x y) =
      mass w (fun y => P y ∧ D x y) - mass d (D x) := by
    unfold mass
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro y _
    by_cases he : D x y
    · by_cases hy : P y
      · by_cases hl : d y < w y
        · simp [he, hy, hl, R, a]
        · have hdy : d y = w y := le_antisymm (hd y) (le_of_not_gt hl)
          simp [he, hy, R, a, hdy]
      · have hd' := hs y (fun h => hy (hBP y h))
        simp [he, hy, R, hd']
    · simp [he]
  have h1 (x : V) (hx : R x) (h : ¬ A x) :
      1 ≤ mass a (fun y => R y ∧ D x y) := by
    have hd' : mass d (D x) = 0 := by
      apply sum_eq_zero
      intro y _
      by_cases e : D x y
      · have hb : ¬ B y := fun b => h (hB x y hx.1 (hBP y b) e b)
        simp [e, hs y hb]
      · simp [e]
    rw [he, hd', sub_zero]
    exact hplain x hx.1 (fun h' => h (hBA x h'))
  have h2 (x : V) (hx : R x) (_ : A x) (h : ¬ B x) :
      θ ≤ mass a (fun y => R y ∧ D x y) := by
    have hdx : mass d (D x) ≤ 1-θ := by
      apply le_trans _ (min_le_right (mass w B) _)
      change _ ≤ f
      rw [← hsum, ← mass_all]
      exact mass_mono hd0 fun _ _ => trivial
    rw [he]
    linarith only [hdx, hplain _ hx.1 h]
  have h3 (x : V) (hx : R x) (h : B x) :
      ρ ≤ mass a (fun y => R y ∧ D x y) := by
    have hd' : mass d (D x) ≤ b := hrow _ h hx.2
    rw [he]
    linarith only [hd', hδ, htop _ hx.1 h]
  have hb : mass a B ≤ max 0 (mass w B - 1 + θ) := by
    rw [show a = (fun v => w v - d v) from rfl, mass_weight_sub, mass_supported hs, hsum]
    dsimp only [f]
    rcases le_total (mass w B) (1-θ) with h | h
    · rw [min_eq_left h, sub_self]
      exact le_max_left _ _
    · rw [min_eq_right h]
      linarith only [le_max_right (0:ℝ) (mass w B - 1 + θ)]
  have hP : mass a R ≤ mass w P :=
    (mass_mono ha fun _ h => h.1).trans (mass_weight_mono haw P)
  have h := two_marks_inside hg ha R Q A B hRP hpos vld vhalf hk hh hc ht hr hcost
    hBA hAQ (fun x y hx hy => hB x y hx.1 hy.1) (fun x y hx hy => hA x y hx.1 hy.1)
    h1 h2 h3
  exact h.trans (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hP hc.le) (mass_weight_mono haw Q))
    (div_le_div_of_nonneg_right (mass_weight_mono haw A) ht.le))
    (div_le_div_of_nonneg_right hb hr.le))

theorem trimmed_cut (hg : GirthAtLeast D g) (hw : ∀ v, 0 < w v)
    (P Q A B : V → Prop) (hp : ∃ x, P x ∧ ¬ B x) (hBP : ∀ y, B y → P y)
    {K H c θ ρ δ : ℝ}
    (vld : Valid g K) (vhalf : Valid ((g+1)/2) H)
    (hk : 1 ≤ K) (hh : 0 ≤ H) (hc : 0 < c) (ht : 0 < θ) (ht1 : θ ≤ 1)
    (hr : 0 < ρ) (hδ : ρ + mass w B / K ≤ δ)
    (hcost : K ≤ (2*K-1) * c)
    (hBA : ∀ y, B y → A y) (hAQ : ∀ y, A y → Q y)
    (hB : ∀ x y, P x → P y → D x y → B y → A x)
    (hA : ∀ x y, P x → P y → D x y → A y → Q x)
    (hplain : ∀ x, P x → ¬ B x → 1 ≤ mass w (fun y => P y ∧ D x y))
    (htop : ∀ x, P x → B x → δ ≤ mass w (fun y => P y ∧ D x y)) :
    H ≤ c * mass w P + mass w Q + mass w A / θ + max 0 (mass w B - 1 + θ) / ρ := by
  exact trimmed_cut_local hg hw P Q A B hp hBP vld vhalf hk hh hc ht ht1 hr
    (peelable_of_valid hg vld (by linarith) w hw B) hδ hcost hBA hAQ hB hA hplain htop

end CH
