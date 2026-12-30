module

public import CH.Cut

/-!
Apply the exceptional top set estimate to a positive ball. Only the last
two layers need full weight. Vertices at distance zero are not counted.
-/

@[expose] public section

namespace CH
open Finset
open scoped Classical
variable {V : Type} [Fintype V] {D : V → V → Prop} {g : ℕ} {w : V → ℝ}

theorem mass_diff (w : V → ℝ) (P Q : V → Prop) (h : ∀ v, Q v → P v) :
    mass w (fun v => P v ∧ ¬ Q v) = mass w P - mass w Q := by
  unfold mass
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro v _
  by_cases hq : Q v
  · simp [hq, h v hq]
  · simp [hq]

theorem prefix_cut (hg : GirthAtLeast D g) (hw : ∀ v, 0 < w v)
    (hdeg : ∀ y, 1 ≤ mass w (D y)) (x : V) {j : ℕ} (hj : 1 ≤ j)
    {K H c : ℝ} (vld : Valid g K) (vhalf : Valid ((g+1)/2) H)
    (hk : 1 ≤ K) (hh : 0 ≤ H) (hc : 0 < c)
    (hcost : K ≤ (2*K-1) * c)
    (hloss : massOut D w (j+1) x - massOut D w j x < 1) :
    let b := fun i => massOut D w i x
    H ≤ c * b j + (b j - b (j-2)) + (b j - b (j-1)) / (1 - (b (j+1) - b j)) := by
  let P := Short D j x
  let B := fun v => P v ∧ ¬ Short D (j-1) x v
  let A := fun v => P v ∧ ¬ Short D (j-2) x v
  let δ := 1 - (massOut D w (j+1) x - massOut D w j x)
  have hw0 := fun v => (hw v).le
  have hp : ∃ v, P v := by
    by_contra h
    have hn (v : V) : ¬ D x v :=
      fun e => h ⟨v, 1, by decide, hj, .step e (.nil v)⟩
    have h1 := hdeg x
    simp [mass, hn] at h1
    linarith only [h1]
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδ1 : δ ≤ 1 := by
    dsimp [δ]
    linarith [massOut_mono hw0 D x (Nat.le_succ j)]
  have hadv (y z : V) (hy : P y) (_ : P z) (e : D y z) (hz : B z) :
      A y ∨ B y := by
    left
    refine ⟨hy, ?_⟩
    intro h
    have h2 : 2 ≤ j := by
      obtain ⟨k, hk, hkj, _⟩ := h
      omega
    exact hz.2 ((h.extend e).mono (by omega))
  have hplain (y : V) (hy : P y) (h : ¬ B y) : 1 ≤ mass w (fun z => P z ∧ D y z) := by
    have hy' : Short D (j-1) x y := Classical.byContradiction fun hn => h ⟨hy, hn⟩
    apply (hdeg y).trans
    exact mass_mono hw0 (fun _ e => ⟨(hy'.extend e).mono (by omega), e⟩)
  have htop (y : V) (hy : P y) (_ : B y) :
      δ ≤ mass w (fun z => P z ∧ D y z) := by
    dsimp only [δ, P]
    linarith only [hdeg y, short_row hy hw0]
  have ha := top_cut_inside hg hw P A B hp vld vhalf hk hh hc hδ hδ1 hcost hadv hplain htop
  have hx (k : ℕ) : mass w (fun v => P v ∧ ¬ Short D (j-k) x v) =
      massOut D w j x - massOut D w (j-k) x :=
    mass_diff w P _ fun _ h => h.mono (Nat.sub_le _ _)
  dsimp only [A, B] at ha
  rw [hx 2, hx 1] at ha
  exact ha

end CH
