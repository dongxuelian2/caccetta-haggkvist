module

public import CH.Induced
public import CH.Prefix

/-!
A finite trimming argument. Keep a prefix of the order obtained by
repeatedly choosing a small row. A fraction of the final vertex may be kept.
The loss is bounded in terms of the old mass of the entire level.
-/
@[expose] public section

namespace CH
open Finset
open scoped Classical
variable {V : Type} [Fintype V] {D : V → V → Prop} {g : ℕ} {K : ℝ}

theorem mass_weight_mono {w a : V → ℝ} (h : ∀ v, a v ≤ w v) (P : V → Prop) :
    mass a P ≤ mass w P := by
  apply sum_le_sum
  intro x _
  split
  · exact h _
  · exact le_rfl

theorem mass_weight_sub (w a : V → ℝ) (P : V → Prop) :
    mass (fun v => w v - a v) P = mass w P - mass a P := by
  unfold mass
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro v _
  by_cases h : P v <;> simp [h]

theorem mass_supported {d : V → ℝ} {P : V → Prop} (h : ∀ v, ¬ P v → d v = 0) :
    mass d P = ∑ v, d v := by
  apply sum_congr rfl
  intro v _
  by_cases hv : P v
  · simp [hv]
  · simp [hv, h v hv]

private noncomputable def pop (P : V → Prop) := (univ.filter P).card

private theorem pop_lt {P Q : V → Prop} {x : V} (hx : P x) (hx' : ¬ Q x)
    (h : ∀ v, Q v → P v) : pop Q < pop P := by
  unfold pop
  apply card_lt_card
  constructor
  · exact fun v hv => mem_filter.mpr ⟨mem_univ _, h v (mem_filter.mp hv).2⟩
  · intro hs
    exact hx' (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ x, hx⟩))).2

def Peelable (D : V → V → Prop) (w : V → ℝ) (P : V → Prop) (b : ℝ) : Prop :=
  ∀ Q : V → Prop, (∀ v, Q v → P v) → (∃ v, Q v) →
    ∃ x, Q x ∧ mass w (fun v => Q v ∧ D x v) ≤ b

theorem peelable_of_valid (hg : GirthAtLeast D g) (vld : Valid g K) (hk : 0 < K)
    (w : V → ℝ) (hw : ∀ v, 0 < w v) (P : V → Prop) : Peelable D w P (mass w P / K) := by
  intro Q hQ hne
  obtain ⟨x,hx,hrow⟩ := vld D w hg hw Q hne
  refine ⟨x,hx,?_⟩
  rw [le_div_iff₀ hk, mul_comm]
  exact hrow.trans (mass_mono (fun v => (hw v).le) hQ)

theorem trim (w : V → ℝ) (hw : ∀ v, 0 < w v) {b : ℝ}
    (P : V → Prop) (f : ℝ) (hf : 0 ≤ f) (hfp : f ≤ mass w P)
    (hpq : Peelable D w P b) :
    ∃ d : V → ℝ, (∀ v, 0 ≤ d v) ∧ (∀ v, d v ≤ w v) ∧
      (∀ v, ¬ P v → d v = 0) ∧ (∑ v, d v) = f ∧
      ∀ x, P x → d x < w x → mass d (D x) ≤ b := by
  induction P using (measure (pop (V := V))).wf.induction with
  | h P ih =>
    by_cases hp : ∃ v, P v
    · obtain ⟨x, hx, hx'⟩ := hpq P (fun _ h => h) hp
      let Q : V → Prop := fun v => P v ∧ v ≠ x
      have hq : mass w Q = mass w P - w x := by
        have h := mass_diff w P (fun v => v = x) (by rintro v rfl; exact hx)
        have hs : mass w (fun v => v = x) = w x := by simp [mass]
        rw [hs] at h
        exact h
      have he (d : V → ℝ) (hd : ∀ v, d v ≤ w v) (hs : ∀ v, ¬ P v → d v = 0) :
          mass d (D x) ≤ b := by
        apply le_trans _ hx'
        apply sum_le_sum
        intro v _
        by_cases hv : P v
        · by_cases h : D x v
          · simpa [h, hv] using hd v
          · simp [h]
        · simp [hv, hs v hv]
      by_cases hqp : f ≤ mass w Q
      · have hlt : pop Q < pop P := pop_lt hx (fun h => h.2 rfl) (fun _ h => h.1)
        obtain ⟨d, hd0, hd, hs, hsum, hr⟩ := ih Q hlt hqp
          (fun U hu => hpq U (fun v hv => (hu v hv).1))
        have hs' (v : V) (hv : ¬ P v) : d v = 0 := hs v fun h => hv h.1
        refine ⟨d, hd0, hd, hs', hsum, ?_⟩
        intro y hy hy'
        by_cases h : y = x
        · subst y
          exact he d hd hs'
        · exact hr y ⟨hy,h⟩ hy'
      · let d := fun v => (@ite ℝ (Q v) (Classical.propDecidable _) (w v) 0) +
          (if v = x then f - mass w Q else 0)
        have hd0 (v : V) : 0 ≤ d v := by
          apply add_nonneg
          · split <;> first | exact (hw v).le | exact le_rfl
          · split
            · exact sub_nonneg.mpr (le_of_not_ge hqp)
            · exact le_rfl
        have hd (v : V) : d v ≤ w v := by
          by_cases hv : v = x
          · subst v
            simp [d, Q]
            dsimp [Q] at hq
            linarith only [hfp, hq]
          · by_cases h : Q v
            · simp [d, h, hv]
            · simpa [d, h, hv] using (hw v).le
        have hs (v : V) (hv : ¬ P v) : d v = 0 := by
          have h : v ≠ x := fun e => hv (e.symm ▸ hx)
          simp [d, Q, hv, h]
        refine ⟨d, hd0, hd, hs, ?_, ?_⟩
        · dsimp [d]
          rw [sum_add_distrib]
          have h : (∑ v : V, if v = x then f - mass w Q else 0) = f - mass w Q := by simp
          rw [h]
          change mass w Q + _ = _
          ring
        · intro y hy hy'
          by_cases h : y = x
          · subst y
            exact he d hd hs
          · have hh : d y = w y := by simp [d, Q, hy, h]
            exact False.elim (hy'.ne hh)
    · have h (v : V) : ¬ P v := fun h => hp ⟨v, h⟩
      have hp0 : mass w P = 0 := by simp [mass, h]
      have hf0 : f = 0 := by linarith
      exact ⟨fun _ => 0, fun _ => le_rfl, fun v => (hw v).le, fun _ _ => rfl,
        by simp [hf0], fun x hx => False.elim (h x hx)⟩

end CH
