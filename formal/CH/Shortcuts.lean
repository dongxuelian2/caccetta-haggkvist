module

public import CH.Balls

/-!
An alternative construction for the layer compression. Work on the original
vertex set. Each edge has a budget of two steps, corrected by a potential.
This avoids choosing hosts or pushing weights forward to a quotient.
-/

@[expose] public section

namespace CH
variable {V : Type*} {D : V → V → Prop}

/-- Allow a walk to use more than two steps when it drops the potential. -/
def shortcut (D : V → V → Prop) (p : V → ℕ) (x y : V) : Prop :=
  ∃ k, 0 < k ∧ k + p y ≤ 2 + p x ∧ Walk D k x y

theorem lift_shortcut_walk {p : V → ℕ} {n : ℕ} {x y : V}
    (h : Walk (shortcut D p) n x y) :
    ∃ k, n ≤ k ∧ k + p y ≤ 2 * n + p x ∧ Walk D k x y := by
  induction h with
  | nil v => exact ⟨0, le_rfl, by omega, .nil v⟩
  | step e _ ih =>
    obtain ⟨a, ha, hpa, ea⟩ := e
    obtain ⟨b, hb, hpb, eb⟩ := ih
    exact ⟨a+b, by omega, by omega, ea.append eb⟩

theorem girth_shortcut {g : ℕ} (hg : GirthAtLeast D g) (p : V → ℕ) :
    GirthAtLeast (shortcut D p) ((g+1)/2) := by
  intro n hn hng v h
  obtain ⟨k, hk, hp, hw⟩ := lift_shortcut_walk h
  exact hg k (by omega) (by omega) v hw

theorem shortcut_of_step {p : V → ℕ} {x y : V}
    (e : D x y) (h : p y ≤ p x + 1) : shortcut D p x y :=
  ⟨1, by decide, by omega, .step e (.nil y)⟩

theorem shortcut_of_two {p : V → ℕ} {x y z : V}
    (e : D x y) (f : D y z) (h : p z ≤ p x) : shortcut D p x z :=
  ⟨2, by decide, by omega, .step e (.step f (.nil z))⟩

theorem shortcut_of_drop {p : V → ℕ} {x y z : V}
    (e : D x y) (h : p y < p x) (f : shortcut D p y z) : shortcut D p x z := by
  obtain ⟨k, _, hpk, hw⟩ := f
  exact ⟨k+1, by omega, by omega, .step e hw⟩

/-- Every row inherits all shortcuts of some row with no decreasing edge. -/
theorem stationary_row (D : V → V → Prop) (p : V → ℕ) (x : V) :
    ∃ y, (∀ z, D y z → p y ≤ p z) ∧ (∀ z, shortcut D p y z → shortcut D p x z) := by
  induction x using (measure p).wf.induction with
  | h x ih =>
    by_cases h : ∀ z, D x z → p x ≤ p z
    · exact ⟨x, h, fun _ e => e⟩
    · push Not at h
      obtain ⟨v, hv, hlt⟩ := h
      obtain ⟨y, hy, hy'⟩ := ih v hlt
      exact ⟨y, hy, fun z e => shortcut_of_drop hv hlt (hy' z e)⟩

end CH
