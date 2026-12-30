module

public import CH.AdditiveOne

/-!
From closed walks to cycles with distinct vertices. The last theorem
gives the exact conjectured ceiling in a specified interval of ratios.
-/
@[expose] public section

namespace CH
open Finset
open scoped Classical
variable {V : Type} {D : V → V → Prop}

/-- Only the values at indices 0 through n are used. -/
def Cycle (D : V → V → Prop) (n : ℕ) : Prop :=
  0 < n ∧ ∃ v : ℕ → V, v n = v 0 ∧ (∀ i < n, D (v i) (v (i+1))) ∧
    ∀ i j, i < j → j < n → v i ≠ v j

theorem Walk.vertices {x y : V} {n : ℕ} (h : Walk D n x y) :
    ∃ v : ℕ → V, v 0 = x ∧ v n = y ∧ ∀ i < n, D (v i) (v (i+1)) := by
  induction h with
  | nil x => exact ⟨fun _ => x, rfl, rfl, by intros; omega⟩
  | @step n x y z e _ ih =>
    obtain ⟨v,h0,hn,he⟩ := ih
    let u : ℕ → V := fun i => match i with
      | 0 => x
      | j+1 => v j
    refine ⟨u, rfl, hn, ?_⟩
    intro i hi
    cases i with
    | zero =>
      change D x (v 0)
      rw [h0]
      exact e
    | succ i => exact he i (by omega)

theorem segment {n : ℕ} {v : ℕ → V} (he : ∀ i < n, D (v i) (v (i+1)))
    (i k : ℕ) (hik : i+k ≤ n) : Walk D k (v i) (v (i+k)) := by
  induction k generalizing i with
  | zero => exact .nil _
  | succ k ih =>
    rw [show i+(k+1) = i+1+k by omega]
    exact .step (he i (by omega)) (ih (i+1) (by omega))

theorem short_cycle {g : ℕ} (h : ¬ GirthAtLeast D g) : ∃ k, k < g ∧ Cycle D k := by
  unfold GirthAtLeast at h
  push Not at h
  let P := fun n => 0 < n ∧ n < g ∧ ∃ x, Walk D n x x
  have hp : ∃ n, P n := h
  let n := Nat.find hp
  obtain ⟨hn, hng, x, hw⟩ := (show P n from Nat.find_spec hp)
  obtain ⟨v,h0,hend,he⟩ := hw.vertices
  refine ⟨n,hng,hn,v,hend.trans h0.symm,he,?_⟩
  intro i j hij hj heq
  have hseg := segment he i (j-i) (by omega)
  rw [Nat.add_sub_of_le hij.le, ← heq] at hseg
  exact Nat.find_min hp (show j-i < n by omega)
    ⟨by omega,by omega,v i,hseg⟩

variable [Fintype V] [Nonempty V]

/-- For positive r, (N+r−1)/r in natural-number arithmetic is ceil(N/r). -/
theorem cycle_within_one {r : ℕ} (hr : 0 < r)
    (hdeg : ∀ v, r ≤ (univ.filter (D v)).card)
    (hsize : 9999998 ≤ (Fintype.card V+r-1)/r) :
    ∃ k, k ≤ (Fintype.card V+r-1)/r+1 ∧ Cycle D k := by
  let n := Fintype.card V
  let q := (n+r-1)/r
  have hq : n ≤ q*r := by
    have h := Nat.mod_add_div (n+r-1) r
    have h' := Nat.mod_lt (n+r-1) hr
    unfold q
    rw [Nat.mul_comm]
    omega
  have hn : ¬ GirthAtLeast D (q+2) := by
    intro hg
    have h := additive_one hg (by change 9999998 ≤ q at hsize; omega) hr hdeg
    rw [Nat.add_sub_cancel] at h
    exact (not_lt_of_ge hq) h
  obtain ⟨k,hk,hc⟩ := short_cycle hn
  exact ⟨k, Nat.le_of_lt_succ hk, hc⟩

/-- If the ratio is slightly above an integer, the strict margin suffices
for the conjectured ceiling itself. The positive remainder is essential. -/
theorem cycle_at_ceiling {r : ℕ} (hr : 0 < r)
    (hdeg : ∀ v, r ≤ (univ.filter (D v)).card)
    (hsize : 9999998 ≤ Fintype.card V / r)
    (hrem : 0 < Fintype.card V % r) (hsmall : 32000 * (Fintype.card V % r) ≤ r) :
    ∃ k, k ≤ (Fintype.card V+r-1)/r ∧ Cycle D k := by
  let n := Fintype.card V
  let q := n/r
  have he : n % r + q*r = n := by rw [Nat.mul_comm q r]; exact Nat.mod_add_div n r
  have hceil : q+1 ≤ (n+r-1)/r := by
    rw [Nat.le_div_iff_mul_le hr, Nat.add_mul, Nat.one_mul]
    change 0 < n % r at hrem
    omega
  have hn : ¬ GirthAtLeast D (q+2) := by
    intro hg
    have h := additive_one_margin hg (by change 9999998 ≤ q at hsize; omega) hr hdeg
    rw [Nat.add_sub_cancel, add_mul, mul_assoc, one_mul] at h
    change 32000*(q*r)+r < 32000*n at h
    change 32000*(n%r) ≤ r at hsmall
    omega
  obtain ⟨k,hk,hc⟩ := short_cycle hn
  exact ⟨k, (Nat.le_of_lt_succ hk).trans hceil, hc⟩

end CH
