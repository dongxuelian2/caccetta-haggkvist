module

public import CH.Trim

/-!
Compress a list with lower bounds θ and ρ on the last two layers.
Use nested predicates B ⊆ A ⊆ Q for the last one, two, and three levels.
-/
@[expose] public section

namespace CH
open Finset
open scoped Classical
variable {V : Type} [Fintype V] {D : V → V → Prop} {g : ℕ} {w : V → ℝ}

/-- At a top vertex without a descending edge, pay for a subset of
vertices accessible in one or two steps. -/
def topReach (D : V → V → Prop) (P W : V → Prop) (x y : V) :=
  W y ∧ (D x y ∨ ∃ z, P z ∧ D x z ∧ D z y)

theorem two_marks_reach [Nonempty V] (hg : GirthAtLeast D g) (hw : ∀ v, 0 < w v)
    (Q A B W : V → Prop) {K H c θ ρ : ℝ}
    (vld : Valid g K) (vhalf : Valid ((g+1)/2) H)
    (hk : 1 ≤ K) (hh : 0 ≤ H) (hc : 0 < c) (ht : 0 < θ) (hr : 0 < ρ)
    (hcost : K ≤ (2*K-1) * c)
    (hBA : ∀ y, B y → A y) (hAQ : ∀ y, A y → Q y)
    (hB : ∀ x y, D x y → B y → A x) (hA : ∀ x y, D x y → A y → Q x)
    (hplain : ∀ x, ¬ A x → 1 ≤ mass w (D x))
    (hpen : ∀ x, A x → ¬ B x → θ ≤ mass w (D x))
    (htop : ∀ x, B x → (∀ y, D x y → B y) →
      ρ ≤ mass w (topReach D (fun _ => True) W x)) :
    H ≤ c * (∑ v, w v) + mass w Q + mass w A / θ + mass w W / ρ := by
  let p : V → ℕ := fun v => if B v then 2 else if A v then 1 else 0
  let m := fun v => c * w v + (if Q v then w v else 0) +
    (if A v then w v else 0) / θ + (if W v then w v else 0) / ρ
  have hw' (v : V) (P : V → Prop) : 0 ≤ (if P v then w v else 0) := by
    split <;> first | exact (hw v).le | exact le_rfl
  have he (v : V) := hw' v Q
  have ha (v : V) := div_nonneg (hw' v A) ht.le
  have hb (v : V) := div_nonneg (hw' v W) hr.le
  have hm₁ (v : V) : c * w v ≤ m v := by
    unfold m
    linarith only [he v, ha v, hb v]
  have hm (v : V) : 0 < m v := (mul_pos hc (hw v)).trans_le (hm₁ v)
  have hmb (v : V) (h : W v) : w v ≤ ρ * m v := by
    rw [mul_comm, ← div_le_iff₀ hr]
    dsimp only [m]
    rw [ite_eq_left h]
    linarith only [he v, ha v, mul_pos hc (hw v)]
  have hma (v : V) (h : A v) : w v ≤ θ * m v := by
    rw [mul_comm, ← div_le_iff₀ ht]
    dsimp only [m]
    rw [ite_eq_left h]
    linarith only [he v, hb v, mul_pos hc (hw v)]
  have hs : (∑ v, m v) = c * (∑ v, w v) + mass w Q + mass w A / θ + mass w W / ρ := by
    simp only [m, mass, sum_add_distrib, mul_sum, div_eq_mul_inv, sum_mul]
  rw [← hs]
  apply compression_aux hg hk hh vld vhalf w m hw hm p (fun y => ¬ Q y)
  · intro v
    calc
      _ ≤ (2*K-1) * c * w v := mul_le_mul_of_nonneg_right hcost (hw v).le
      _ = (2*K-1) * (c * w v) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hm₁ v) (by linarith)
  · intro v hv
    dsimp only [m]
    rw [ite_eq_left (not_not.mp hv)]
    linarith only [mul_pos hc (hw v), ha v, hb v]
  · intro x y e
    by_cases hy : B y
    · have hx := hB _ _ e hy
      simp only [p, ite_eq_left hy, ite_eq_left hx]
      split <;> omega
    · simp only [p, ite_eq_right hy]
      split <;> omega
  · intro x y z _ hyz hl
    have hn : ¬ A z := fun hz => hl (hA _ _ hyz hz)
    have hn' : ¬ B z := fun hz => hn (hBA z hz)
    simp [p, hn, hn']
  · exact fun y h => hplain _ (fun e => h (hAQ _ e))
  · intro y hy
    by_cases h : B y
    · right
      have hB' : ∀ z, D y z → B z := by
        intro z e
        by_contra hn
        have h' := hy z e
        simp only [p, ite_eq_left h, ite_eq_right hn] at h'
        split at h' <;> omega
      refine le_trans (direct_rescale (D := topReach D (fun _ => True) W)
        hr (htop y h hB') (fun z hz => hmb z hz.1)) ?_
      apply mass_mono (fun z => (hm z).le)
      rintro z ⟨-, hz|⟨u,-,e,f⟩⟩
      · exact shortcut_of_step hz (by simp [p,h,hB' z hz])
      · exact shortcut_of_two e f (by simp only [p, ite_eq_left h]; split_ifs <;> omega)
    by_cases h' : A y
    · right
      refine le_trans (direct_rescale (m := m) ht (hpen y h' h) ?_) ?_
      swap
      · apply mass_mono (fun z => (hm z).le)
        intro z e
        apply shortcut_of_step e
        simp only [p,ite_eq_left h',ite_eq_right h]
        split_ifs <;> omega
      intro z e
      apply hma
      by_contra hn
      have hn' : ¬ B z := fun hz => hn (hBA z hz)
      have h'' := hy z e
      simp [p, h, h', hn, hn'] at h''
    · exact .inl (hplain _ h')

theorem two_marks [Nonempty V] (hg : GirthAtLeast D g) (hw : ∀ v, 0 < w v)
    (Q A B : V → Prop) {K H c θ ρ : ℝ}
    (vld : Valid g K) (vhalf : Valid ((g+1)/2) H)
    (hk : 1 ≤ K) (hh : 0 ≤ H) (hc : 0 < c) (ht : 0 < θ) (hr : 0 < ρ)
    (hcost : K ≤ (2*K-1) * c)
    (hBA : ∀ y, B y → A y) (hAQ : ∀ y, A y → Q y)
    (hB : ∀ x y, D x y → B y → A x) (hA : ∀ x y, D x y → A y → Q x)
    (hplain : ∀ x, ¬ A x → 1 ≤ mass w (D x))
    (hpen : ∀ x, A x → ¬ B x → θ ≤ mass w (D x))
    (htop : ∀ x, B x → ρ ≤ mass w (D x)) :
    H ≤ c * (∑ v, w v) + mass w Q + mass w A / θ + mass w B / ρ := by
  apply two_marks_reach hg hw Q A B B vld vhalf hk hh hc ht hr hcost
    hBA hAQ hB hA hplain hpen
  intro x hx hx'
  exact (htop x hx).trans
    (mass_mono (fun z => (hw z).le) fun z e => ⟨hx' z e,Or.inl e⟩)

/-- Restriction to a positive support inside an ambient set with possibly
zero vertex masses. The extra costs may be overestimated outside P. -/
theorem two_marks_reach_inside (hg : GirthAtLeast D g) (hw : ∀ v, 0 ≤ w v)
    (P Q A B W : V → Prop) (hp : ∃ x, P x) (hpos : ∀ v, P v → 0 < w v)
    {K H c θ ρ : ℝ}
    (vld : Valid g K) (vhalf : Valid ((g+1)/2) H)
    (hk : 1 ≤ K) (hh : 0 ≤ H) (hc : 0 < c) (ht : 0 < θ) (hr : 0 < ρ)
    (hcost : K ≤ (2*K-1) * c)
    (hBA : ∀ y, B y → A y) (hAQ : ∀ y, A y → Q y)
    (hB : ∀ x y, P x → P y → D x y → B y → A x)
    (hA : ∀ x y, P x → P y → D x y → A y → Q x)
    (hplain : ∀ x, P x → ¬ A x → 1 ≤ mass w (fun y => P y ∧ D x y))
    (hpen : ∀ x, P x → A x → ¬ B x → θ ≤ mass w (fun y => P y ∧ D x y))
    (htop : ∀ x, P x → B x → (∀ y, P y → D x y → B y) →
      ρ ≤ mass w (fun y => P y ∧ topReach D P W x y)) :
    H ≤ c * mass w P + mass w Q + mass w A / θ + mass w W / ρ := by
  let _ : Nonempty (Subtype P) := nonempty_subtype.mpr hp
  have h1 (x : Subtype P) (h : ¬ A x) :
      1 ≤ mass (fun v : Subtype P => w v.val) (fun y => D x y) := by
    rw [mass_restrict w P (D x)]
    exact hplain x x.property h
  have h2 (x : Subtype P) (h : A x) (h' : ¬ B x) :
      θ ≤ mass (fun v : Subtype P => w v.val) (fun y => D x y) := by
    rw [mass_restrict w P (D x)]
    exact hpen x x.property h h'
  have h3 (x : Subtype P) (h : B x) (h' : ∀ y : Subtype P, D x y → B y) :
      ρ ≤ mass (fun v : Subtype P => w v.val)
        (topReach (fun a b : Subtype P => D a b) (fun _ => True) (fun v => W v.val) x) := by
    have he := htop x x.property h (fun y hy => h' ⟨y,hy⟩)
    rw [← mass_restrict w P (topReach D P W x.val)] at he
    apply he.trans
    apply mass_mono (fun v : Subtype P => hw v.val)
    rintro y ⟨hy,e|⟨z,hz,e,f⟩⟩
    · exact ⟨hy,Or.inl e⟩
    · exact ⟨hy,Or.inr ⟨⟨z,hz⟩,trivial,e,f⟩⟩
  have h := two_marks_reach (hg.induced P) (fun x => hpos x.val x.property)
    (fun x => Q x.val) (fun x => A x.val) (fun x => B x.val) (fun x => W x.val)
    vld vhalf hk hh hc ht hr hcost (fun x => hBA x.val) (fun x => hAQ x.val)
    (fun x y => hB _ _ x.property y.property)
    (fun x y => hA _ _ x.property y.property) h1 h2 h3
  rw [← mass_subtype w P, mass_restrict w P Q, mass_restrict w P A,
    mass_restrict w P W] at h
  have hcut (R : V → Prop) : mass w (fun v => P v ∧ R v) ≤ mass w R :=
    mass_mono hw fun _ hv => hv.2
  exact h.trans (add_le_add (add_le_add (add_le_add le_rfl (hcut Q))
    (div_le_div_of_nonneg_right (hcut A) ht.le))
      (div_le_div_of_nonneg_right (hcut W) hr.le))

theorem two_marks_inside (hg : GirthAtLeast D g) (hw : ∀ v, 0 ≤ w v)
    (P Q A B : V → Prop) (hp : ∃ x, P x) (hpos : ∀ v, P v → 0 < w v)
    {K H c θ ρ : ℝ}
    (vld : Valid g K) (vhalf : Valid ((g+1)/2) H)
    (hk : 1 ≤ K) (hh : 0 ≤ H) (hc : 0 < c) (ht : 0 < θ) (hr : 0 < ρ)
    (hcost : K ≤ (2*K-1) * c)
    (hBA : ∀ y, B y → A y) (hAQ : ∀ y, A y → Q y)
    (hB : ∀ x y, P x → P y → D x y → B y → A x)
    (hA : ∀ x y, P x → P y → D x y → A y → Q x)
    (hplain : ∀ x, P x → ¬ A x → 1 ≤ mass w (fun y => P y ∧ D x y))
    (hpen : ∀ x, P x → A x → ¬ B x → θ ≤ mass w (fun y => P y ∧ D x y))
    (htop : ∀ x, P x → B x → ρ ≤ mass w (fun y => P y ∧ D x y)) :
    H ≤ c * mass w P + mass w Q + mass w A / θ + mass w B / ρ := by
  apply two_marks_reach_inside hg hw P Q A B B hp hpos vld vhalf hk hh hc ht hr hcost
    hBA hAQ hB hA hplain hpen
  intro x hx hb hx'
  exact (htop x hx hb).trans
    (mass_mono hw fun z e => ⟨e.1,hx' z e.1 e.2,Or.inl e.2⟩)

end CH
