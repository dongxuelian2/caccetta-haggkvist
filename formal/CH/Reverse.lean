module

public import CH.Last
public import CH.Sparse

/-!
Caccetta–Häggkvist in the range 5r ≤ 6g, g ≥ 10^7.
Here g is a lower bound on the directed girth. For a cycle of
length at most q it is enough to use g=q+1.
-/
@[expose] public section

namespace CH
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [Nonempty V] {D : V → V → Prop} {g r q : ℕ}

theorem reverse_order (hg : GirthAtLeast D g) (hsize : 10000000 ≤ g)
    (hr : 0 < r) (hrg : 5*r ≤ 6*g) (hdeg : ∀ v, r ≤ (univ.filter (D v)).card) :
    (g-1)*r < Fintype.card V := by
  rcases le_total r g with h|h
  · exact exact_order hg (by omega) hr h hdeg
  · exact (show Reverse.Hyp D g r from ⟨hg,hsize,h,hrg,hdeg⟩).exact

theorem reverse_cycle (hq : 9999999 ≤ q) (hr : 0 < r) (hrq : 5*r ≤ 6*(q+1))
    (hdeg : ∀ v, r ≤ (univ.filter (D v)).card) (hN : Fintype.card V ≤ q*r) :
    ∃ k, k ≤ q ∧ Cycle D k := by
  have hn : ¬ GirthAtLeast D (q+1) := by
    intro hg
    have h := reverse_order hg (by omega) hr hrq hdeg
    rw [Nat.add_sub_cancel] at h
    exact (not_lt_of_ge hN) h
  obtain ⟨k,hk,hc⟩ := short_cycle hn
  exact ⟨k,Nat.le_of_lt_succ hk,hc⟩

/-- The sharp ceiling under the exact ratio condition on the ceiling. -/
theorem reverse_ceiling (hr : 0 < r)
    (hdeg : ∀ v, r ≤ (univ.filter (D v)).card)
    (hsize : 9999998*r < Fintype.card V)
    (hquad : 5*r ≤ 6*((Fintype.card V+r-1)/r+1)) :
    ∃ k, k ≤ (Fintype.card V+r-1)/r ∧ Cycle D k := by
  let q := (Fintype.card V+r-1)/r
  have hq : Fintype.card V ≤ q*r := by
    have h := Nat.mod_add_div (Fintype.card V+r-1) r
    have h' := Nat.mod_lt (Fintype.card V+r-1) hr
    unfold q
    rw [Nat.mul_comm]
    omega
  have h1 : 9999998 < q := lt_of_mul_lt_mul_right (hsize.trans_le hq) (Nat.zero_le _)
  exact reverse_cycle h1 hr hquad hdeg hq

/-- In particular, the quadratic threshold has leading coefficient 5/6. -/
theorem quadratic_ceiling (hr : 0 < r)
    (hdeg : ∀ v, r ≤ (univ.filter (D v)).card)
    (hsize : 9999998*r < Fintype.card V)
    (hquad : (5*r-7)*r < 6*Fintype.card V) :
    ∃ k, k ≤ (Fintype.card V+r-1)/r ∧ Cycle D k := by
  apply reverse_ceiling hr hdeg hsize
  let q := (Fintype.card V+r-1)/r
  have hq : Fintype.card V ≤ q*r := by
    have h := Nat.mod_add_div (Fintype.card V+r-1) r
    have h' := Nat.mod_lt (Fintype.card V+r-1) hr
    unfold q
    rw [Nat.mul_comm]
    omega
  have hh := hquad.trans_le (Nat.mul_le_mul_left 6 hq)
  rw [← Nat.mul_assoc] at hh
  have := lt_of_mul_lt_mul_right hh (Nat.zero_le _)
  change 5*r ≤ 6*(q+1)
  omega

end CH
