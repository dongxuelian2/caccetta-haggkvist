module

public import CH.TrimmedCut

/-!
One-step control for ordinary balls. The first transition uses the small
row property directly. Later transitions can trim their final layer.
-/
@[expose] public section

namespace CH
open Finset
open scoped Classical
variable {V : Type} [Fintype V] {D : V → V → Prop} {g : ℕ} {w : V → ℝ}

theorem positive_ball_exists (w : V → ℝ) {x : V} (hx : 1 ≤ mass w (D x))
    {i : ℕ} (hi : 1 ≤ i) : ∃ y, Short D i x y := by
  by_contra h
  have hn (y : V) : ¬ D x y :=
    fun e => h ⟨y, 1, by decide, hi, .step e (.nil y)⟩
  simp [mass, hn] at hx
  linarith only [hx]

theorem second_ball (hg : GirthAtLeast D g) (hw : ∀ v, 0 < w v)
    (hdeg : ∀ y, 1 ≤ mass w (D y)) (x : V) {K : ℝ} (hk : 1 ≤ K)
    (vld : Valid g K) : 2-1/K ≤ massOut D w 2 x := by
  have hx := positive_ball_exists w (hdeg x) (le_refl 1)
  obtain ⟨y, hy, hmin⟩ := vld D w hg hw (Short D 1 x) hx
  have hh := short_row hy (fun v => (hw v).le)
  change K * _ ≤ massOut D w 1 x at hmin
  have h1 : 1 ≤ massOut D w 1 x := by rw [mass_out_one]; exact hdeg x
  have hk0 : 0 < K := by linarith
  have h2 := mul_le_mul_of_nonneg_left hh hk0.le
  have h3 := mul_le_mul_of_nonneg_left (hdeg y) hk0.le
  apply le_of_mul_le_mul_right _ hk0
  linarith only [h2, h3, hmin, mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr h1),
    div_mul_cancel₀ (1:ℝ) hk0.ne']

theorem trimmed_prefix_local (hg : GirthAtLeast D g) (hw : ∀ v, 0 < w v)
    (hdeg : ∀ y, 1 ≤ mass w (D y)) (x : V) {j : ℕ} (hj : 2 ≤ j)
    {K H c θ ρ : ℝ} (vld : Valid g K) (vhalf : Valid ((g+1)/2) H)
    (hk : 1 ≤ K) (hh : 0 ≤ H) (hc : 0 < c) (ht : 0 < θ) (ht1 : θ ≤ 1)
    (hr : 0 < ρ)
    (hcost : K ≤ (2*K-1) * c)
    {d : ℝ} (hpq : Peelable D w (fun v => Short D j x v ∧ ¬ Short D (j-1) x v) d)
    (hδ : ρ + d ≤ 1 - (massOut D w (j+1) x - massOut D w j x)) :
    let b := fun i => massOut D w i x
    H ≤ c * b j + (b j - b (j-3)) + (b j - b (j-2)) / θ +
      max 0 (b j - b (j-1) - 1 + θ) / ρ := by
  let P := Short D j x
  let T := fun (k : ℕ) v => P v ∧ ¬ Short D (j-k) x v
  let δ := 1 - (massOut D w (j+1) x - massOut D w j x)
  have hw0 := fun v => (hw v).le
  have hp : ∃ v, P v ∧ ¬ T 1 v := by
    obtain ⟨y, hy⟩ := positive_ball_exists w (hdeg x) (show 1 ≤ j-1 by omega)
    exact ⟨y, hy.mono (by omega), fun h => h.2 hy⟩
  have hsub (k : ℕ) (v : V) (h : T k v) : T (k+1) v :=
    ⟨h.1, fun he => h.2 (he.mono (by omega))⟩
  have hadv (k : ℕ) (y z : V) (hy : P y) (_ : P z) (e : D y z)
      (hz : T k z) : T (k+1) y := by
    refine ⟨hy, ?_⟩
    intro h
    have h2 : k+1 ≤ j := by
      obtain ⟨l, hl, hlj, _⟩ := h
      omega
    exact hz.2 ((h.extend e).mono (by omega))
  have hplain (y : V) (hy : P y) (h : ¬ T 1 y) : 1 ≤ mass w (fun z => P z ∧ D y z) := by
    have hy' : Short D (j-1) x y := Classical.byContradiction fun hn => h ⟨hy, hn⟩
    apply (hdeg y).trans
    exact mass_mono hw0 (fun _ e => ⟨(hy'.extend e).mono (by omega), e⟩)
  have htop (y : V) (hy : P y) (_ : T 1 y) :
      δ ≤ mass w (fun z => P z ∧ D y z) := by
    dsimp only [δ, P]
    linarith only [hdeg y, short_row hy hw0]
  have hx (k : ℕ) : mass w (T k) = massOut D w j x - massOut D w (j-k) x :=
    mass_diff w P _ fun _ h => h.mono (Nat.sub_le _ _)
  have hδ' : ρ + d ≤ δ := hδ
  have h := trimmed_cut_local hg hw P (T 3) (T 2) (T 1) hp (fun _ hv => hv.1)
    vld vhalf hk hh hc ht ht1 hr hpq hδ' hcost (hsub 1) (hsub 2)
    (hadv 1) (hadv 2) hplain htop
  rw [hx 3, hx 2, hx 1] at h
  exact h

theorem trimmed_prefix (hg : GirthAtLeast D g) (hw : ∀ v, 0 < w v)
    (hdeg : ∀ y, 1 ≤ mass w (D y)) (x : V) {j : ℕ} (hj : 2 ≤ j)
    {K H c θ ρ : ℝ} (vld : Valid g K) (vhalf : Valid ((g+1)/2) H)
    (hk : 1 ≤ K) (hh : 0 ≤ H) (hc : 0 < c) (ht : 0 < θ) (ht1 : θ ≤ 1)
    (hr : 0 < ρ)
    (hcost : K ≤ (2*K-1) * c)
    (hδ : ρ + (massOut D w j x - massOut D w (j-1) x) / K ≤
      1 - (massOut D w (j+1) x - massOut D w j x)) :
    let b := fun i => massOut D w i x
    H ≤ c * b j + (b j - b (j-3)) + (b j - b (j-2)) / θ +
      max 0 (b j - b (j-1) - 1 + θ) / ρ := by
  let B := fun v => Short D j x v ∧ ¬ Short D (j-1) x v
  have hb := peelable_of_valid hg vld (by linarith) w hw B
  have he : mass w B = massOut D w j x - massOut D w (j-1) x :=
    mass_diff w _ _ fun _ h => h.mono (Nat.sub_le _ _)
  rw [he] at hb
  exact trimmed_prefix_local hg hw hdeg x hj vld vhalf hk hh hc ht ht1 hr hcost hb hδ

end CH
