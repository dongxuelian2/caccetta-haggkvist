module

public import CH.WideCut

/-!
Integer scales used in the polynomial range. The auxiliary integer m
will be the floor of the 32nd root of g. The factor four in the bound
on r absorbs rounding.
-/
@[expose] public section

namespace CH.Wide
open Finset
open scoped Classical
open Front Reverse

variable {V : Type} [Fintype V] {D R : V → V → Prop} {F : ℕ → V → Prop}
  {m g r d i j k a u b t p : ℕ} {S P Q X : V → Prop}

structure Scale (m g r : ℕ) : Prop where
  big : 10^12 ≤ m
  lo : m^32 ≤ g
  hi : g ≤ 2*m^32
  lower : g ≤ r
  upper : r ≤ 4*m^33

structure Setting (D : V → V → Prop) (m g r : ℕ) : Prop extends Scale m g r where
  girth : GirthAtLeast D g
  deg : ∀ x, r ≤ cnt (D x)

namespace Scale

theorem mp (c : Scale m g r) : 0 < m := by have := c.big; omega

theorem gap (c : Scale m g r) (i j : ℕ) (h : i < j) : 10^12*m^i ≤ m^j :=
  calc
    _ ≤ m * m^i := Nat.mul_le_mul_right _ c.big
    _ = m^(i+1) := (pow_succ' _ _).symm
    _ ≤ m^j := Nat.pow_le_pow_right c.mp h

theorem jump (c : Scale m g r) (i : ℕ) (hi : 2 ≤ i) : 10^12*m ≤ m^i := by
  simpa using c.gap 1 i hi

theorem base (c : Scale m g r) : 10^12*m ≤ g := (c.jump 32 (by decide)).trans c.lo

theorem large (c : Scale m g r) : 10^12 ≤ g := by
  have := c.mp
  have := c.base
  omega

theorem rp (c : Scale m g r) : 0 < r := by
  have := c.large
  have := c.lower
  omega

theorem split (c : Scale m g r) (i j : ℕ) (h : i+j = 33) :
    r ≤ 4*(m^i*m^j) := by rw [← pow_add,h]; exact c.upper

theorem low (c : Scale m g r) (i j : ℕ) (h : i+j ≤ 32) :
    m^i*m^j ≤ g := by
  rw [← pow_add]
  exact (Nat.pow_le_pow_right c.mp h).trans c.lo

theorem outside (c : Scale m g r) : r ≤ 4*(g*m) := by
  have h := Nat.mul_le_mul_right m c.lo
  rw [← pow_succ] at h
  exact c.upper.trans (Nat.mul_le_mul_left _ h)

theorem bound (c : Scale m g r) (h : (g-25)*d ≤ 2*r) : d ≤ 10*m := by
  have := c.outside
  have := c.base
  have := c.mp
  have ht : (g-25)*m = g*m-25*m := Nat.sub_mul _ _ _
  have hg : 10^12*m ≤ g*m := by
    have := c.large
    exact Nat.mul_le_mul_right m this
  by_contra! hh
  have he := Nat.mul_le_mul_left (g-25) hh.le
  rw [mul_left_comm,ht] at he
  omega

theorem tiny_row (c : Scale m g r) (hg : GirthAtLeast D g)
    (hne : ∃ v, S v) (hS : cnt S ≤ 2*r) : ∃ x, S x ∧ rowCnt D S x ≤ 10*m := by
  obtain ⟨x,hx,he⟩ := small_row hg (by have := c.large; omega) hne
  exact ⟨x,hx,c.bound (he.trans hS)⟩

end Scale

end CH.Wide
