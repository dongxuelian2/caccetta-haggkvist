module

public import CH.PowerScale

/-!
Caccetta–Häggkvist for g ≥ 10^384 and r^32 ≤ 3^32 g^33.
In terms of the order N a sufficient condition at large ceiling is
r^65 ≤ 3^32 N^33. The exponent 65/33 is strictly below two.
-/
@[expose] public section

namespace CH
open Finset
open scoped Classical
set_option exponentiation.threshold 500

variable {V : Type} [Fintype V] [Nonempty V] {D : V → V → Prop} {g r q : ℕ}

theorem polynomial_order (hg : GirthAtLeast D g) (hsize : 10^384 ≤ g)
    (hr : 0 < r) (hrg : r^32 ≤ 3^32*g^33)
    (hdeg : ∀ v, r ≤ (univ.filter (D v)).card) :
    (g-1)*r < Fintype.card V := by
  rcases le_total r g with h|h
  · exact exact_order hg (by omega) hr h hdeg
  obtain ⟨m,hm⟩ := Wide.power_scale hsize h hrg
  exact (show Wide.Setting D m g r from ⟨hm,hg,hdeg⟩).order

theorem polynomial_cycle (hq : 10^384 ≤ q+1) (hr : 0 < r)
    (hrq : r^32 ≤ 3^32*(q+1)^33)
    (hdeg : ∀ v, r ≤ (univ.filter (D v)).card) (hN : Fintype.card V ≤ q*r) :
    ∃ k, k ≤ q ∧ Cycle D k := by
  have hn : ¬ GirthAtLeast D (q+1) := by
    intro hg
    have h := polynomial_order hg hq hr hrq hdeg
    rw [Nat.add_sub_cancel] at h
    exact (not_lt_of_ge hN) h
  obtain ⟨k,hk,hc⟩ := short_cycle hn
  exact ⟨k,Nat.le_of_lt_succ hk,hc⟩

theorem polynomial_ceiling (hr : 0 < r)
    (hdeg : ∀ v, r ≤ (univ.filter (D v)).card)
    (hq : 10^384 ≤ (Fintype.card V+r-1)/r+1)
    (hrq : r^32 ≤ 3^32*((Fintype.card V+r-1)/r+1)^33) :
    ∃ k, k ≤ (Fintype.card V+r-1)/r ∧ Cycle D k := by
  apply polynomial_cycle hq hr hrq hdeg
  have h := Nat.mod_add_div (Fintype.card V+r-1) r
  have h' := Nat.mod_lt (Fintype.card V+r-1) hr
  rw [Nat.mul_comm]
  omega

theorem subquadratic_ceiling (hr : 0 < r)
    (hdeg : ∀ v, r ≤ (univ.filter (D v)).card)
    (hq : 10^384 ≤ (Fintype.card V+r-1)/r+1)
    (hsize : r^65 ≤ 3^32*(Fintype.card V)^33) :
    ∃ k, k ≤ (Fintype.card V+r-1)/r ∧ Cycle D k := by
  apply polynomial_ceiling hr hdeg hq
  let q := (Fintype.card V+r-1)/r
  have hN : Fintype.card V ≤ (q+1)*r := by
    have h := Nat.mod_add_div (Fintype.card V+r-1) r
    have h' := Nat.mod_lt (Fintype.card V+r-1) hr
    unfold q
    rw [Nat.succ_mul,Nat.mul_comm _ r]
    omega
  have hh := hsize.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN 33))
  rw [show 65 = 32+33 by decide,pow_add,mul_pow,← mul_assoc] at hh
  exact le_of_mul_le_mul_right hh (pow_pos hr _)

end CH
