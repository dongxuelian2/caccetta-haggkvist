module

public import CH.Balls

/-!
Mass of a predicate in a finite directed graph. Validity of a lower bound
is expressed using the equivalent small-row condition on every nonempty
induced subgraph. No instance of this condition is postulated as an axiom.
-/

@[expose] public section

namespace CH
open Finset
open scoped Classical
variable {V : Type*} [Fintype V]

noncomputable def mass (w : V → ℝ) (P : V → Prop) :=
  ∑ v, if P v then w v else 0

@[simp] theorem mass_all (w : V → ℝ) : mass w (fun _ => True) = ∑ v, w v := by
  simp [mass]

theorem mass_nonneg {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (P : V → Prop) :
    0 ≤ mass w P := by
  apply sum_nonneg
  intro i _
  split
  · exact hw _
  · exact le_rfl

theorem mass_mono {w : V → ℝ} {P Q : V → Prop} (hw : ∀ v, 0 ≤ w v)
    (h : ∀ v, P v → Q v) : mass w P ≤ mass w Q := by
  apply sum_le_sum
  intro v _
  by_cases hv : P v
  · simp [hv, h v hv]
  · by_cases hq : Q v
    · simpa [hv, hq] using hw v
    · simp [hv, hq]

theorem mass_add {w : V → ℝ} (P Q : V → Prop) :
    mass w (fun v => P v ∨ Q v) + mass w (fun v => P v ∧ Q v) =
      mass w P + mass w Q := by
  unfold mass
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  by_cases hp : P v <;> by_cases hq : Q v <;> simp [hp, hq]

theorem mass_out_one (D : V → V → Prop) (w : V → ℝ) (x : V) :
    massOut D w 1 x = mass w (D x) := by
  have h (v : V) : Short D 1 x v ↔ D x v := by
    constructor
    · rintro ⟨k, hk, h1, e⟩
      have he : k = 1 := by omega
      subst k
      cases e with
      | step f t => cases t; exact f
    · exact fun e => ⟨1, by decide, le_rfl, .step e (.nil _)⟩
  simp only [massOut, mass, h]

/-- A universal order coefficient at a given girth, in induced-subgraph form. -/
def Valid (g : ℕ) (K : ℝ) : Prop :=
  ∀ {W : Type} [Fintype W] (D : W → W → Prop) (w : W → ℝ),
    GirthAtLeast D g → (∀ v, 0 < w v) → ∀ P : W → Prop, (∃ x, P x) →
    ∃ x, P x ∧ K * mass w (fun v => P v ∧ D x v) ≤ mass w P

theorem Valid.lower {W : Type} [Fintype W] [Nonempty W]
    {g : ℕ} {K a : ℝ} (vld : Valid g K) (hK : 0 ≤ K)
    (D : W → W → Prop) (w : W → ℝ)
    (hg : GirthAtLeast D g) (hw : ∀ v, 0 < w v)
    (h : ∀ v, a ≤ mass w (D v)) :
    K * a ≤ ∑ v, w v := by
  obtain ⟨x⟩ := ‹Nonempty W›
  obtain ⟨y, _, hy⟩ := vld D w hg hw (fun _ => True) ⟨x, trivial⟩
  simp only [true_and, mass_all] at hy
  exact (mul_le_mul_of_nonneg_left (h y) hK).trans hy

end CH
