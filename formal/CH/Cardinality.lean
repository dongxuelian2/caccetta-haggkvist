module

public import CH.DiscreteGrowth

/-!
Natural sizes of predicates. These lemmas keep the integer steps in the
boundary case separate from the real-valued compression estimates.
-/
@[expose] public section

namespace CH
open Finset
open scoped Classical
variable {V : Type} [Fintype V] {P Q R : V → Prop} {x : V}

noncomputable def cnt (P : V → Prop) : ℕ := (univ.filter P).card

theorem cnt_mono (h : ∀ v, P v → Q v) : cnt P ≤ cnt Q :=
  card_le_card fun v hv => mem_filter.mpr ⟨mem_univ _, h v (mem_filter.mp hv).2⟩

theorem cnt_iff : 0 < cnt P ↔ ∃ v, P v := by
  simp [cnt, card_pos, Finset.Nonempty]

theorem cnt_pos (h : P x) : 0 < cnt P := cnt_iff.mpr ⟨x,h⟩

theorem cnt_empty (h : ∀ v, ¬ P v) : cnt P = 0 := by
  by_contra! h'
  obtain ⟨v,hv⟩ := cnt_iff.mp (Nat.pos_of_ne_zero h')
  exact h v hv

theorem cnt_sub (P Q : V → Prop) (h : ∀ v, Q v → P v) :
    cnt (fun v => P v ∧ ¬Q v) + cnt Q = cnt P := by
  have hs : univ.filter Q ⊆ univ.filter P :=
    fun v hv => mem_filter.mpr ⟨mem_univ _, h v (mem_filter.mp hv).2⟩
  have he : cnt (fun v => P v ∧ ¬Q v) = (univ.filter P \ univ.filter Q).card := by
    unfold cnt
    congr 1
    ext v
    simp
  rw [he]
  exact card_sdiff_add_card_eq_card hs

theorem cnt_strict (h : ∀ v, P v → Q v) (hx : Q x) (hn : ¬ P x) :
    cnt P < cnt Q := by
  have hp := cnt_pos (P := fun v => Q v ∧ ¬P v) ⟨hx,hn⟩
  have := cnt_sub Q P h
  omega

theorem cnt_eq_of_subset (h : ∀ v, P v → Q v) (hc : cnt Q ≤ cnt P)
    (hx : Q x) : P x := by
  by_contra hn
  exact (not_lt_of_ge hc) (cnt_strict h hx hn)

theorem cnt_disjoint (P Q : V → Prop) (h : ∀ v, P v → ¬Q v) :
    cnt (fun v => P v ∨ Q v) = cnt P + cnt Q := by
  have hh := cnt_sub (fun v => P v ∨ Q v) Q fun _ hv => Or.inr hv
  have he : (fun v => (P v ∨ Q v) ∧ ¬ Q v) = P := by
    ext v
    exact ⟨fun hv => hv.1.resolve_right hv.2, fun hv => ⟨Or.inl hv,h v hv⟩⟩
  rw [he] at hh
  exact hh.symm

theorem cnt_disjoint_le (hp : ∀ v, P v → R v) (hq : ∀ v, Q v → R v)
    (h : ∀ v, P v → ¬ Q v) : cnt P + cnt Q ≤ cnt R := by
  rw [← cnt_disjoint P Q h]
  exact cnt_mono (fun v hv => hv.elim (hp v) (hq v))

theorem cnt_split (P Q : V → Prop) :
    cnt (fun v => P v ∧ Q v) + cnt (fun v => P v ∧ ¬ Q v) = cnt P := by
  have hh := cnt_sub P (fun v => P v ∧ Q v) fun _ hv => hv.1
  have he : (fun v => P v ∧ ¬ (P v ∧ Q v)) = fun v => P v ∧ ¬ Q v := by
    ext v
    exact ⟨fun h => ⟨h.1, fun k => h.2 ⟨h.1,k⟩⟩,
      fun h => ⟨h.1, fun k => h.2 k.2⟩⟩
  rw [he] at hh
  exact (Nat.add_comm ..).trans hh

theorem cnt_or_le (P Q : V → Prop) : cnt (fun v => P v ∨ Q v) ≤ cnt P + cnt Q := by
  have hh := cnt_sub (fun v => P v ∨ Q v) Q fun _ hv => Or.inr hv
  have h := cnt_mono (P := fun v => (P v ∨ Q v) ∧ ¬Q v) (Q := P)
    (fun v hv => hv.1.resolve_right hv.2)
  omega

theorem cnt_insert (hn : ¬P x) : cnt (fun v => P v ∨ v = x) = cnt P + 1 := by
  rw [cnt_disjoint P (fun v => v = x) (fun v hv he => hn (he ▸ hv))]
  have he : cnt (fun v => v = x) = ({x} : Finset V).card := by
    unfold cnt
    congr 1
    ext v
    simp
  rw [he, card_singleton]

theorem cnt_cover (h : ∀ v, R v → P v ∨ Q v) : cnt R ≤ cnt P + cnt Q :=
  (cnt_mono h).trans (cnt_or_le _ _)

theorem cnt_mass (g : ℕ) (P : V → Prop) :
    mass (unitWeight g) P = (cnt P:ℝ)/(g:ℝ) := unit_mass g P

theorem cnt_real (P : V → Prop) : mass (fun _ => (1:ℝ)) P = (cnt P:ℝ) := by
  simp only [cnt, mass, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

theorem cnt_uniform {g d : ℕ} (h : d ≤ cnt P) :
    (d:ℝ)/(g:ℝ) ≤ mass (unitWeight g) P := by
  rw [cnt_mass]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

end CH
