module

public import CH.WideExact

/-!
Elementary rounding inequalities for the 32nd root used in the
order theorem. No real roots or transcendental estimates are needed.
-/
@[expose] public section

namespace CH.Wide
open Finset
open scoped Classical
open Front Reverse

private theorem round_power {m i : ℕ} (hm : 10^12 ≤ m) (hi : i ≤ 33) :
    3*(m+1)^i ≤ 4*m^i := by
  have hc : 3*(1001:ℕ)^33 ≤ 4*1000^33 := by decide
  have hh : (1000*(m+1))^i ≤ (1001*m)^i :=
    Nat.pow_le_pow_left (by omega) _
  rw [mul_pow,mul_pow] at hh
  have ht : 3*1001^i ≤ 4*1000^i := by
    apply le_of_mul_le_mul_right _ (show 0 < 1000^(33-i) by positivity)
    rw [mul_assoc,mul_assoc,← pow_add 1000,Nat.add_sub_of_le hi]
    exact le_trans (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (show 1000 ≤ 1001 by decide) _))) (by
        rw [← pow_add,Nat.add_sub_of_le hi]; exact hc)
  apply le_of_mul_le_mul_left _ (show 0 < 1000^i by positivity)
  calc
    _ = 3*(1000^i*(m+1)^i) := by ac_rfl
    _ ≤ 3*(1001^i*m^i) := Nat.mul_le_mul_left 3 hh
    _ = 3*1001^i*m^i := by rw [mul_assoc]
    _ ≤ 4*1000^i*m^i := Nat.mul_le_mul_right _ ht
    _ = _ := by ac_rfl

set_option exponentiation.threshold 500 in
theorem power_scale {g r : ℕ} (hg : 10^384 ≤ g) (hr : g ≤ r)
    (hd : r^32 ≤ 3^32*g^33) : ∃ m, Scale m g r := by
  have hp : ∃ n : ℕ, g < (n+1)^32 :=
    ⟨g,lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_self_pow (by decide) _)⟩
  let m := Nat.find hp
  have h1 : g < (m+1)^32 := Nat.find_spec hp
  have hm : 10^12 ≤ m := by
    by_contra! hn
    have h2 := Nat.pow_le_pow_left (show m+1 ≤ 10^12 by omega) 32
    rw [← pow_mul] at h2
    exact (not_lt_of_ge hg) (lt_of_lt_of_le h1 h2)
  have h2 : m^32 ≤ g := by
    have hh := Nat.find_min hp (show m-1 < m by omega)
    rw [Nat.sub_add_cancel (show 1 ≤ m by omega)] at hh
    exact le_of_not_gt hh
  have h3 := round_power hm (show 32 ≤ 33 by decide)
  refine ⟨m,hm,h2,by omega,hr,?_⟩
  apply le_trans _ (round_power hm (show 33 ≤ 33 by decide))
  by_contra! hn
  have hh := Nat.pow_lt_pow_left hn (show 32 ≠ 0 by decide)
  rw [mul_pow,← pow_mul,mul_comm 33 32,pow_mul] at hh
  exact (not_lt_of_ge (hd.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left h1.le 33)))) hh

end CH.Wide
