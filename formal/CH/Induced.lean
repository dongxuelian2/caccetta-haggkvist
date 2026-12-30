module

public import CH.Mass

/-!
Restriction to nonempty induced subgraphs, and a minimal-counterexample
principle for weighted order coefficients.
-/
@[expose] public section

namespace CH
open Finset
open scoped Classical
variable {V : Type} {D : V → V → Prop} {g : ℕ} {K : ℝ}

theorem Walk.map {W : Type} {G : W → W → Prop}
    (f : V → W) (hf : ∀ x y, D x y → G (f x) (f y))
    {n : ℕ} {u v : V} (h : Walk D n u v) : Walk G n (f u) (f v) := by
  induction h with
  | nil => exact .nil _
  | step e _ ih => exact .step (hf _ _ e) ih

theorem GirthAtLeast.induced (hg : GirthAtLeast D g) (P : V → Prop) :
    GirthAtLeast (fun x y : Subtype P => D x.val y.val) g := by
  intro k hk hk' v h
  exact hg k hk hk' v.val (h.map Subtype.val (fun _ _ e => e))

variable [Fintype V]

theorem mass_subtype (w : V → ℝ) (P : V → Prop) :
    mass w P = ∑ i : Subtype P, w i.val := by
  unfold mass
  rw [← sum_filter]
  exact sum_subtype _ (by simp) _

theorem mass_restrict (w : V → ℝ) (P Q : V → Prop) :
    mass (fun i : Subtype P => w i.val) (fun i => Q i.val) =
    mass w (fun i => P i ∧ Q i) := by
  have h := mass_subtype (fun i => if Q i then w i else 0) P
  conv_lhs => unfold mass
  rw [← h]
  unfold mass
  apply sum_congr rfl
  intro i _
  by_cases hi : P i <;> simp [hi]

def SmallRow (D : V → V → Prop) (w : V → ℝ) (K : ℝ) : Prop :=
  ∃ x, K * mass w (D x) ≤ ∑ v, w v

def SmallInside (D : V → V → Prop) (w : V → ℝ) (K : ℝ) (P : V → Prop) : Prop :=
  ∃ x, P x ∧ K * mass w (fun v => P v ∧ D x v) ≤ mass w P

theorem inside_of_small {w : V → ℝ} (P : V → Prop)
    (h : SmallRow (fun x y : Subtype P => D x.val y.val) (fun x => w x.val) K) :
    SmallInside D w K P := by
  obtain ⟨x, hx⟩ := h
  refine ⟨x.val, x.property, ?_⟩
  rw [mass_subtype w P, ← mass_restrict w P (D x.val)]
  exact hx

theorem valid_of_rows (h : ∀ {W : Type} [Fintype W] [Nonempty W]
    (G : W → W → Prop) (m : W → ℝ), GirthAtLeast G g → (∀ v, 0 < m v) →
      SmallRow G m K) : Valid g K := by
  intro W _ G m hg hw P hp
  let _ : Nonempty (Subtype P) := nonempty_subtype.mpr hp
  exact inside_of_small P (h _ _ (hg.induced P) fun v => hw _)

/-- Induct on the order of the graph. A strictly larger row everywhere
gives a contradiction when smaller graphs already have a small row. -/
theorem valid_of_descent (h : ∀ {W : Type} [Fintype W] [Nonempty W]
    (G : W → W → Prop) (m : W → ℝ), GirthAtLeast G g → (∀ v, 0 < m v) →
    (∀ P : W → Prop, (∃ x, P x) → (∃ x, ¬ P x) → SmallInside G m K P) →
    (∀ x, (∑ v, m v) < K * mass m (G x)) → False) : Valid g K := by
  have hcard (n : ℕ) : ∀ {W : Type} [Fintype W] [Nonempty W]
      (G : W → W → Prop) (m : W → ℝ), Fintype.card W = n →
      GirthAtLeast G g → (∀ v, 0 < m v) → SmallRow G m K := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro W _ _ G m hn hg hw
      by_contra hbad
      apply h G m hg hw
      · intro P hp hproper
        obtain ⟨x, hx⟩ := hproper
        let _ : Nonempty (Subtype P) := nonempty_subtype.mpr hp
        apply inside_of_small
        exact ih _ ((Fintype.card_subtype_lt hx).trans_eq hn) _ _ rfl
          (hg.induced P) (fun v => hw _)
      · intro x
        exact lt_of_not_ge fun hx => hbad ⟨x, hx⟩
  apply valid_of_rows
  intro W _ _ G m
  exact hcard _ G m rfl

end CH
