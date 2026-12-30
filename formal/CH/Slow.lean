module

public import CH.Gain

/-!
On a slow transition with a short prefix at least 1/32 unit of the
current layer consists of high-growth vertices. Measure their mass in
successive balls, so all gains can be charged only once.
-/
@[expose] public section

namespace CH
open Finset
open scoped Classical
variable {V : Type} [Fintype V] {D : V → V → Prop} {g : ℕ} {w : V → ℝ}

noncomputable def seenHigh (D : V → V → Prop) (w : V → ℝ) (g : ℕ) (x : V) (i : ℕ) :=
  mass w (fun v => High D w g v ∧ Short D i x v)

theorem seenHigh_mono (D : V → V → Prop) (hw : ∀ v, 0 < w v)
    (g : ℕ) (x : V) {i j : ℕ} (h : i ≤ j) :
    seenHigh D w g x i ≤ seenHigh D w g x j :=
  mass_mono (fun v => (hw v).le) (fun _ hv => ⟨hv.1, hv.2.mono h⟩)

theorem seenHigh_bounds (D : V → V → Prop) (hw : ∀ v, 0 < w v)
    (g : ℕ) (x : V) (i : ℕ) :
    0 ≤ seenHigh D w g x i ∧ seenHigh D w g x i ≤ mass w (High D w g) :=
  ⟨mass_nonneg (fun v => (hw v).le) _, mass_mono (fun v => (hw v).le) fun _ h => h.1⟩

theorem many_small_inside (hg : GirthAtLeast D g) (hsize : 10000000 ≤ g)
    (hw : ∀ v, 0 < w v) {F : V → Prop} (hp : mass w F ≤ (g:ℝ)/35)
    (hex : ∃ v, F v ∧ 1 ≤ mass w (fun z => D v z ∧ F z)) :
    1/32 ≤ mass w (fun v => F v ∧ mass w (fun z => D v z ∧ F z) ≤ 1/16) := by
  let U := fun v => F v ∧ mass w (fun z => D v z ∧ F z) ≤ 1/16
  let T := fun v => F v ∧ ¬ U v
  have hw0 := fun v => (hw v).le
  have ht : ∃ v, T v := by
    obtain ⟨v,hv,h⟩ := hex
    exact ⟨v,hv,fun e => by linarith only [h,e.2]⟩
  obtain ⟨y, hy, hrow⟩ := valid_25 (by omega : 240 ≤ g) D w hg hw T ht
  have hy' : 1/16 < mass w (fun v => D y v ∧ F v) :=
    lt_of_not_ge fun h => hy.2 ⟨hy.1,h⟩
  have hsub : mass w (fun v => D y v ∧ F v) ≤
      mass w (fun v => T v ∧ D y v) + mass w U := by
    have h₁ : mass w (fun v => D y v ∧ F v) ≤
        mass w (fun v => (T v ∧ D y v) ∨ U v) := by
      apply mass_mono hw0
      rintro v ⟨e, hv⟩
      by_cases hu : U v
      · exact .inr hu
      · exact .inl ⟨⟨hv,hu⟩,e⟩
    linarith only [h₁, mass_add (w := w) (fun v => T v ∧ D y v) U,
      mass_nonneg hw0 (fun v => (T v ∧ D y v) ∧ U v)]
  have hT : mass w T ≤ mass w F := mass_mono hw0 fun _ h => h.1
  have hG : 10000000 ≤ (g:ℝ) := by exact_mod_cast hsize
  have hb : mass w (fun v => T v ∧ D y v) ≤ 1/32 := by
    apply le_of_mul_le_mul_left _ (show 0 < (g:ℝ)-25 by linarith)
    linarith only [hG, hp, hT, hrow]
  change _ ≤ mass w U
  linarith only [hy', hsub, hb]

theorem slow_charge (hg : GirthAtLeast D g) (hsize : 10000000 ≤ g)
    (hw : ∀ v, 0 < w v) (hdeg : ∀ v, 1 ≤ mass w (D v)) (x : V)
    {j : ℕ} (hj : 2 ≤ j) (hp : massOut D w j x ≤ (g:ℝ)/35)
    (hz : massOut D w (j+1) x - massOut D w j x ≤ 1-1/(2*(g:ℝ))) :
    1/32 ≤ seenHigh D w g x j - seenHigh D w g x (j-1) := by
  let F := Short D j x
  let Z := fun v => Short D (j+1) x v ∧ ¬ F v
  let U := fun v => F v ∧ mass w (fun z => D v z ∧ F z) ≤ 1/16
  let X := fun k v => High D w g v ∧ Short D k x v
  have hw0 := fun v => (hw v).le
  have hnext (u v : V) (h : F u) (e : D u v) (hn : ¬ F v) : Z v :=
    ⟨h.extend e, hn⟩
  have hz' : mass w Z ≤ 1-1/(2*(g:ℝ)) := by
    rw [show mass w Z = mass w (Short D (j+1) x) - mass w F from
      mass_diff w _ _ (fun _ h => h.mono (Nat.le_succ j))]
    exact hz
  have hprev (v : V) (h : Short D (j-1) x v) : 1 ≤ mass w (fun z => D v z ∧ F z) :=
    (hdeg v).trans (mass_mono hw0 fun _ e => ⟨e, (h.extend e).mono (by omega)⟩)
  obtain ⟨v,hv⟩ := positive_ball_exists w (hdeg x) (show 1 ≤ j-1 by omega)
  have hU : 1/32 ≤ mass w U :=
    many_small_inside hg hsize hw hp ⟨v,hv.mono (by omega),hprev v hv⟩
  change _ ≤ mass w (X j) - mass w (X (j-1))
  rw [← mass_diff w _ _ (fun v h => ⟨h.1,h.2.mono (by omega)⟩)]
  apply hU.trans
  apply mass_mono hw0
  intro y hy
  have hh := high_of_small_inside hg hsize hw hdeg hp hnext hz' hy.1 hy.2
  exact ⟨⟨hh, hy.1⟩, fun he => by linarith only [hprev y he.2, hy.2]⟩

end CH
