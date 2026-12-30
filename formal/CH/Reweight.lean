module

public import CH.Appended

/-!
A change of measure for the old set F and the first new layer. Only
arcs from F going beyond that first layer are suppressed.
-/
@[expose] public section

namespace CH
open Finset
open scoped Classical
variable {V : Type} [Fintype V] {D : V → V → Prop} {g : ℕ} {w : V → ℝ}

omit [Fintype V] in
theorem short_one (D : V → V → Prop) (x y : V) : Short D 1 x y ↔ D x y := by
  constructor
  · rintro ⟨n, hn, hn', h⟩
    have h1 : n = 1 := by omega
    subst n
    cases h with
    | step e t => cases t; exact e
  · exact fun e => ⟨1, by decide, le_rfl, .step e (.nil y)⟩

theorem mass_pair (w : V → ℝ) (P Q : V → Prop) :
    mass w (fun v => P v ∧ Q v) + mass w (fun v => P v ∧ ¬ Q v) = mass w P := by
  unfold mass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  by_cases h : Q v <;> simp [h]

theorem mass_union_diff (w : V → ℝ) (P Q : V → Prop) :
    mass w (fun v => P v ∨ Q v) = mass w P + mass w (fun v => Q v ∧ ¬ P v) := by
  unfold mass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  by_cases h : P v <;> simp [h]

noncomputable def boost (w : V → ℝ) (S : V → Prop) (v : V) :=
  w v + (if S v then w v else 0) * (1/15)

omit [Fintype V] in
theorem boost_ge (hw : ∀ v, 0 < w v) (S : V → Prop) (v : V) : w v ≤ boost w S v := by
  unfold boost
  by_cases h : S v
  · rw [ite_eq_left h]
    linarith only [hw v]
  · simp [h]

theorem boost_sub {P S : V → Prop} (w : V → ℝ) (h : ∀ v, P v → S v) :
    mass (boost w S) P = mass w P * (16/15) := by
  unfold mass
  rw [sum_mul]
  apply sum_congr rfl
  intro v _
  by_cases hv : P v
  · simp only [ite_eq_left hv, boost, ite_eq_left (h _ hv)]
    ring
  · simp [hv]

theorem boost_sup {P S : V → Prop} (w : V → ℝ) (h : ∀ v, S v → P v) :
    mass (boost w S) P = mass w P + mass w S * (1/15) := by
  unfold mass
  rw [sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  by_cases hv : P v
  · simp only [ite_eq_left hv, boost]
  · have h' : ¬ S v := fun hs => hv (h _ hs)
    simp [hv, h']

def near (D : V → V → Prop) (F : V → Prop) (y : V) (j : ℕ) (v : V) :=
  F v ∨ Short D j y v

def restrictFirst (D : V → V → Prop) (F : V → Prop) (y : V) (u v : V) :=
  D u v ∧ (F u → near D F y 1 v)

omit [Fintype V] in
theorem restrict_girth (hg : GirthAtLeast D g) (F : V → Prop) (y : V) :
    GirthAtLeast (restrictFirst D F y) g := by
  intro n hn hng u h
  exact hg n hn hng u (h.map id (fun _ _ e => e.1))

theorem mass_near_zero (D : V → V → Prop) (w : V → ℝ) (F : V → Prop) (y : V) :
    mass w (near D F y 0) = mass w F := by
  have h (v : V) : ¬ Short D 0 y v := by rintro ⟨k,hk,hi,_⟩; omega
  simp [mass, near, h]

theorem mass_near_one (D : V → V → Prop) (w : V → ℝ) (F : V → Prop) (y : V) :
    mass w (near D F y 1) = mass w F + mass w (fun v => D y v ∧ ¬ F v) := by
  unfold near
  simp only [short_one, mass_union_diff]

/-- Build a chain under a single hypothesis on the mass of the exits
that are missed by the new root. -/
theorem near_chain (hw : ∀ v, 0 < w v) (hdeg : ∀ v, 1 ≤ mass w (D v))
    {F : V → Prop} {y : V} (hy : F y)
    (hlost : ∀ x, F x → mass w (fun v => D x v ∧ ¬ near D F y 1 v) ≤ 1/16) :
    Chain (restrictFirst D F y) (boost w (near D F y 1)) (near D F y) := by
  refine ⟨⟨y, Or.inl hy⟩, ?_, ?_, ?_⟩
  · intro i v h
    exact h.imp_right (fun e => e.mono (Nat.le_succ i))
  · intro i x v h e
    rcases h with h | h
    · exact (e.2 h).imp_right (fun t => t.mono (by omega))
    · exact .inr (h.extend e.1)
  · intro i x _
    by_cases hx : F x
    · have h1 : 15/16 ≤ mass w (fun v => D x v ∧ near D F y 1 v) := by
        linarith only [hdeg x, hlost x hx, mass_pair w (D x) (near D F y 1)]
      have h2 : 1 ≤ mass (boost w (near D F y 1)) (fun v => D x v ∧ near D F y 1 v) := by
        rw [boost_sub w (fun _ hv => hv.2)]
        linarith only [h1]
      exact h2.trans (mass_mono (fun v => (hw v).le.trans (boost_ge hw _ _))
        (fun _ hv => ⟨hv.1, fun _ => hv.2⟩))
    · apply (hdeg x).trans
      apply (mass_weight_mono (boost_ge hw _) (D x)).trans
      exact mass_mono (fun v => (hw v).le.trans (boost_ge hw _ _))
        (fun _ hv => ⟨hv, fun h => False.elim (hx h)⟩)

end CH
