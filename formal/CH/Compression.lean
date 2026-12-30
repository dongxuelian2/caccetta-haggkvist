module

public import CH.Shortcuts
public import CH.Mass

/-!
Layer compression with arbitrary integer potentials. The weight m at a
light vertex can be as small as w/(2-1/K). Other weights are at least w.
All arcs raise the potential by at most one, and passing through a light
vertex in two steps cannot increase it. These are the only features of
the layer arrangement that enter the proof below.
-/

@[expose] public section

namespace CH
open Finset
open scoped Classical
variable {V : Type} [Fintype V]

/-- Count the union of the light direct neighbours and a second row at
the light rate. Direct neighbours outside that set earn an extra K−1. -/
private theorem two_rates {w m : V → ℝ} {K : ℝ}
    (hk : 1 ≤ K) (hw : ∀ v, 0 ≤ w v) (hm : ∀ v, 0 ≤ m v)
    (hbase : ∀ v, K * w v ≤ (2*K-1) * m v)
    (H A B T : V → Prop) (hA : ∀ v, A v → T v)
    (hT : ∀ v, T v → H v) (hB : ∀ v, B v → H v)
    (hfull : ∀ v, T v → ¬ A v → w v ≤ m v) :
    K * mass w (fun v => A v ∨ B v) + (K-1) * (mass w T - mass w A) ≤
    (2*K-1) * mass m H := by
  unfold mass
  rw [← sum_sub_distrib, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro v _
  have h₁ : 0 ≤ (2*K-1) * m v := mul_nonneg (by linarith) (hm v)
  have h₂ : 0 ≤ K * w v := mul_nonneg (by linarith) (hw v)
  by_cases ha : A v
  · simp only [ha, hA v ha, hT v (hA v ha), true_or, ite_true, sub_self, mul_zero, add_zero]
    exact hbase v
  by_cases ht : T v
  · have h₃ := mul_le_mul_of_nonneg_left (hfull v ht ha) (show 0 ≤ 2*K-1 by linarith)
    by_cases hb : B v
    · simp [ha, hb, ht, hT v ht]
      linarith
    · simp [ha, hb, ht, hT v ht]
      linarith
  by_cases hb : B v
  · simpa [ha, hb, ht, hB v hb] using hbase v
  by_cases hh : H v
  · simpa [ha, hb, ht, hh] using h₁
  · simp [ha, hb, ht, hh]

/-- The row bound for one original vertex reaching only full-rate
neighbours or reaching a light vertex whose internal row is small. -/
theorem compressed_row {g : ℕ} {K : ℝ} {D : V → V → Prop} {p : V → ℕ}
    (hg : GirthAtLeast D g) (hk : 1 ≤ K) (vld : Valid g K)
    (w m : V → ℝ) (hw : ∀ v, 0 < w v) (hm : ∀ v, 0 < m v)
    (light : V → Prop)
    (hbase : ∀ v, K * w v ≤ (2*K-1) * m v)
    (hfull : ∀ v, ¬ light v → w v ≤ m v)
    (hrise : ∀ x y, D x y → p y ≤ p x + 1)
    (hpass : ∀ x y z, D x y → D y z → light y → p z ≤ p x)
    (hlight : ∀ y, light y → 1 ≤ mass w (D y))
    (x : V) (hx : 1 ≤ mass w (D x)) :
    1 ≤ mass m (shortcut D p x) := by
  have hT : ∀ v, D x v → shortcut D p x v :=
    fun v h => shortcut_of_step h (hrise x v h)
  let X : V → Prop := fun v => D x v ∧ light v
  by_cases hex : ∃ v, X v
  · obtain ⟨y, hy, hmin⟩ := vld D w hg hw X hex
    have hY : ∀ v, D y v → shortcut D p x v :=
      fun v hv => shortcut_of_two hy.1 hv (hpass _ _ _ hy.1 hv hy.2)
    have hb := two_rates hk (fun v => (hw v).le) (fun v => (hm v).le)
      hbase _ X (D y) (D x) (fun v hv => hv.1) hT hY
      (fun v hv hn => hfull v (fun hl => hn ⟨hv, hl⟩))
    have hu := congrArg (fun t : ℝ => K * t) (mass_add (w := w) X (D y))
    have h1 := mul_le_mul_of_nonneg_left (hlight y hy.2) (show 0 ≤ K by linarith)
    have h2 := mul_le_mul_of_nonneg_left hx (show 0 ≤ K-1 by linarith)
    apply le_of_mul_le_mul_left _ (show 0 < 2*K-1 by linarith)
    linarith only [hu, hmin, hb, h1, h2]
  · apply hx.trans
    apply sum_le_sum
    intro v _
    by_cases hv : D x v
    · have hn : ¬ light v := fun hl => hex ⟨v, hv, hl⟩
      simpa [hv, hT v hv] using hfull v hn
    · by_cases h : shortcut D p x v
      · simpa [h, hv] using (hm v).le
      · simp [h, hv]

/-- A general version of the marked-layer inequality. At rows with
no decreasing edge, either the unscaled unit lower bound holds or
the auxiliary outgoing mass after scaling already suffices. -/
theorem compression_aux [Nonempty V] {g : ℕ} {K H : ℝ} {D : V → V → Prop}
    (hg : GirthAtLeast D g) (hk : 1 ≤ K) (hh : 0 ≤ H)
    (vld : Valid g K) (vhalf : Valid ((g+1)/2) H)
    (w m : V → ℝ) (hw : ∀ v, 0 < w v) (hm : ∀ v, 0 < m v)
    (p : V → ℕ) (light : V → Prop)
    (hbase : ∀ v, K * w v ≤ (2*K-1) * m v)
    (hfull : ∀ v, ¬ light v → w v ≤ m v)
    (hrise : ∀ x y, D x y → p y ≤ p x + 1)
    (hpass : ∀ x y z, D x y → D y z → light y → p z ≤ p x)
    (hlight : ∀ y, light y → 1 ≤ mass w (D y))
    (hrow : ∀ y, (∀ z, D y z → p y ≤ p z) →
      1 ≤ mass w (D y) ∨ 1 ≤ mass m (shortcut D p y)) :
    H ≤ ∑ v, m v := by
  have hpos := fun v => (hm v).le
  have haux (x : V) : 1 ≤ mass m (shortcut D p x) := by
    obtain ⟨y, hy, hinc⟩ := stationary_row D p x
    apply le_trans _ (mass_mono hpos hinc)
    rcases hrow y hy with h | h
    · exact compressed_row hg hk vld w m hw hm light hbase hfull hrise hpass hlight y h
    · exact h
  simpa only [mul_one] using vhalf.lower hh _ m (girth_shortcut hg p) hm haux

/-- A general version of the marked-layer inequality. At rows with
no decreasing edge, either the unscaled unit lower bound holds or
the direct outgoing mass after scaling already suffices. -/
theorem compression [Nonempty V] {g : ℕ} {K H : ℝ} {D : V → V → Prop}
    (hg : GirthAtLeast D g) (hk : 1 ≤ K) (hh : 0 ≤ H)
    (vld : Valid g K) (vhalf : Valid ((g+1)/2) H)
    (w m : V → ℝ) (hw : ∀ v, 0 < w v) (hm : ∀ v, 0 < m v)
    (p : V → ℕ) (light : V → Prop)
    (hbase : ∀ v, K * w v ≤ (2*K-1) * m v)
    (hfull : ∀ v, ¬ light v → w v ≤ m v)
    (hrise : ∀ x y, D x y → p y ≤ p x + 1)
    (hpass : ∀ x y z, D x y → D y z → light y → p z ≤ p x)
    (hlight : ∀ y, light y → 1 ≤ mass w (D y))
    (hrow : ∀ y, (∀ z, D y z → p y ≤ p z) →
      1 ≤ mass w (D y) ∨ 1 ≤ mass m (D y)) :
    H ≤ ∑ v, m v := by
  apply compression_aux hg hk hh vld vhalf w m hw hm p light hbase hfull hrise hpass hlight
  intro y hy
  exact (hrow y hy).imp_right (fun h => h.trans
    (mass_mono (fun v => (hm v).le) fun v e => shortcut_of_step e (hrise _ v e)))

end CH
