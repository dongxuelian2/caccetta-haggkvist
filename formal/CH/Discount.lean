module

public import CH.Copies

/-!
One greedy pass with a bound on the number of unhit rows.
A two-step edge ending in the sample compensates an entire lost row.
-/
@[expose] public section

namespace CH.Half
open Finset
open scoped Classical
open Front Reverse Wide

variable {V : Type} [Fintype V] {D R : V → V → Prop} {F : ℕ → V → Prop}
  {m g r d i j k a u b t p : ℕ} {S P Q X : V → Prop}
variable {n v l h e s : ℕ} {Y Z A B : V → Prop} {x y : V}
variable {w z c f' τ H L E : ℕ} {M T U W : V → Prop} {o : V}

theorem partial_sample (D : V → V → Prop) (P Q : V → Prop)
    (ha : 0 < a) (ht : 0 < t) (hr : ∀ x, P x → a ≤ rowCnt D Q x) :
    ∃ Z, (∀ y, Z y → Q y) ∧ cnt Z ≤ t ∧
      a*t*cnt (miss D P Z) ≤ 2*(cnt P*cnt Q) := by
  by_cases hn : cnt Q = 0
  · have hz : cnt P = 0 := cnt_empty fun x hx => by
      have he : a ≤ cnt Q := (hr x hx).trans (cnt_mono fun _ h => h.1)
      omega
    refine ⟨fun _ => False,by simp,by simp [cnt],?_⟩
    have : cnt (miss D P (fun _ => False)) ≤ cnt P := cnt_mono fun _ h => h.1
    rw [show cnt (miss D P (fun _ => False)) = 0 by omega,mul_zero]
    omega
  let k := a*t/cnt Q
  obtain ⟨Z,hz,hc,he⟩ := one_round D P Q hr ha ht (Nat.div_mul_le_self (a*t) (cnt Q))
  let X := miss D P Z
  have h1 : a*t ≤ (k+1)*cnt Q :=
    le_of_lt (Nat.lt_mul_div_succ (a*t) (show 0 < cnt Q by omega) |>.trans_eq (mul_comm ..))
  have h2 : (k+1)*cnt X ≤ 2*cnt P := by
    rw [Nat.succ_mul]
    change k*cnt X ≤ cnt P at he
    have : cnt X ≤ cnt P := cnt_mono fun _ h => h.1
    omega
  refine ⟨Z,hz,hc,(Nat.mul_le_mul_right (cnt X) h1).trans ?_⟩
  rw [mul_right_comm, ← mul_assoc 2]
  exact Nat.mul_le_mul_right _ h2

def bypass (D : V → V → Prop) (Z : V → Prop) (x y : V) :=
  D x y ∨ (Z y ∧ ∃ w, D x w ∧ D w y)

omit [Fintype V] in
theorem bypass_jump (D : V → V → Prop) (Z : V → Prop) :
    Jump D (bypass D Z) Z := fun _ _ e => e

structure Keeps (D : V → V → Prop) (P T Z : V → Prop) : Prop where
  incl : ∀ y, T y → P y
  keep : ∀ y, Z y → T y
  cover : ∀ y, P y → T y ∨ ∃ z, Z z ∧ D y z

omit [Fintype V] in
theorem Keeps.ne (h : Keeps D P T Z) (hne : ∃ x, P x) : ∃ x, T x := by
  obtain ⟨x,hx⟩ := hne
  rcases h.cover x hx with hh|⟨z,hz,_⟩
  · exact ⟨x,hh⟩
  exact ⟨z,h.keep z hz⟩

theorem Keeps.row (h : Keeps D P T Z) (hd : a ≤ d) (hr : a ≤ rowCnt D P x) :
    a ≤ units d Z (fun y => T y ∧ bypass D Z x y) := by
  by_cases ht : ∀ y, P y → D x y → T y
  · apply hr.trans
    apply le_trans _ (units_ge ..)
    exact cnt_mono fun y e => ⟨ht y e.1 e.2,Or.inl e.2⟩
  push Not at ht
  obtain ⟨y,hy,e,hn⟩ := ht
  obtain ⟨z,hz,ez⟩ := (h.cover y hy).resolve_left hn
  exact hd.trans (units_hit d (x := z) ⟨h.keep z hz,Or.inr ⟨hz,y,e,ez⟩⟩ hz)

def light (D : V → V → Prop) (S : V → Prop) (k : ℕ) (x : V) :=
  S x ∧ cnt (D x) ≤ k

structure Rows (D : V → V → Prop) (S : V → Prop) (g d : ℕ) : Prop where
  girth : GirthAtLeast D g
  large : 100000 ≤ g
  pos : 1 ≤ d
  ne : ∃ x, S x
  deg : ∀ x, S x → d ≤ cnt (D x)
  stay : ∀ x y, S x → D x y → S y

theorem Rows.size (c : Rows D S g d) : (g-25)*d ≤ cnt S := by
  obtain ⟨x,hx,hr⟩ := small_row c.girth (by have := c.large; omega) c.ne
  exact (Nat.mul_le_mul_left _ ((c.deg x hx).trans
    (cnt_mono fun y e => ⟨c.stay x y hx e,e⟩))).trans hr

theorem Rows.long (c : Rows D S g d) : g*d ≤ 2*cnt S ∧ g ≤ 2*cnt S := by
  have := c.large
  have ht := Nat.mul_le_mul_right d (show g ≤ 2*(g-25) by omega)
  rw [mul_assoc] at ht
  have := c.size
  have := Nat.mul_le_mul_left g c.pos
  omega

theorem Rows.sample (c : Rows D S g d) (ht : 0 < t) (k : ℕ) :
    ∃ Z U : V → Prop, (∀ y, Z y → S y) ∧ cnt Z ≤ t ∧
      (k+1)*t*cnt U ≤ 2*(cnt S*cnt S) ∧
      ∀ y, S y → light D S k y ∨ U y ∨ ∃ z, Z z ∧ D y z := by
  let P := fun y => S y ∧ k < cnt (D y)
  have h (x) (hx : P x) : k+1 ≤ rowCnt D S x :=
    (show k+1 ≤ cnt (D x) from hx.2).trans (cnt_mono fun y e => ⟨c.stay x y hx.1 e,e⟩)
  obtain ⟨Z,hs,hz,he⟩ := partial_sample D P S (by omega) ht h
  refine ⟨Z,miss D P Z,hs,hz,he.trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (cnt_mono fun _ e => e.1))),?_⟩
  intro y hy
  by_cases hh : cnt (D y) ≤ k
  · exact Or.inl ⟨hy,hh⟩
  by_cases hp : ∃ z, Z z ∧ D y z
  · exact Or.inr (Or.inr hp)
  push Not at hp
  exact Or.inr (Or.inl ⟨⟨hy,by omega⟩,hp⟩)

structure Sweep (D : V → V → Prop) (S Z U : V → Prop) (g d k : ℕ) : Prop extends
    Rows D S g d where
  inSet : ∀ y, Z y → S y
  few : 10000*cnt Z ≤ g
  cost : 10000*cnt U ≤ g*d
  hit : ∀ y, S y → light D S k y ∨ U y ∨ ∃ z, Z z ∧ D y z

theorem Rows.sweep (c : Rows D S g d)
    (hk : 1000000000*(cnt S*cnt S) ≤ (k+1)*g*(g*d)) :
    ∃ Z U : V → Prop, Sweep D S Z U g d k := by
  have hg := c.large
  obtain ⟨Z,U,hz,hf,hb,hh⟩ := c.sample (show 0 < g/10000 by omega) k
  refine ⟨Z,U,c,hz,by omega,?_,hh⟩
  have hp : 0 < (k+1)*g := Nat.mul_pos (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_left _ hp
  have he : (k+1)*g*(10000*cnt U) ≤ 400000000*(cnt S*cnt S) := calc
    _ ≤ (k+1)*(20000*(g/10000))*(10000*cnt U) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = 200000000*((k+1)*(g/10000)*cnt U) := by ring
    _ ≤ 200000000*(2*(cnt S*cnt S)) := Nat.mul_le_mul_left _ hb
    _ = _ := by ring
  omega

theorem Sweep.dcost (c : Sweep D S Z U g d k) :
    10000*(d*cnt Z) ≤ g*d ∧ 10000*cnt Z ≤ g*d := by
  have h := Nat.mul_le_mul_right d c.few
  rw [mul_assoc, mul_comm (cnt Z) d] at h
  have := c.few
  have := Nat.mul_le_mul_left g c.pos
  omega

theorem Sweep.low (c : Sweep D S Z U g d k) :
    g*d ≤ 2*cnt (light D S k) := by
  let T := fun y => S y ∧ (light D S k y ∨ U y ∨ Z y)
  have hs : Keeps D S T Z := by
    refine ⟨fun _ h => h.1,fun y h => ⟨c.inSet y h,Or.inr (Or.inr h)⟩,?_⟩
    intro y hy
    rcases c.hit y hy with h|h|h
    · exact Or.inl ⟨hy,Or.inl h⟩
    · exact Or.inl ⟨hy,Or.inr (Or.inl h)⟩
    · exact Or.inr h
  have ht : cnt T ≤ cnt (light D S k) + (cnt U + cnt Z) :=
    (cnt_mono (Q := fun y => light D S k y ∨ U y ∨ Z y) fun _ h => h.2).trans
      ((cnt_or_le ..).trans (Nat.add_le_add_left (cnt_or_le U Z) _))
  have hg := c.large
  have hf := c.few
  have hrow (x) (hx : T x) : d ≤ units d Z (fun y => T y ∧ bypass D Z x y) :=
    hs.row le_rfl ((c.deg x hx.1).trans (cnt_mono fun y e => ⟨c.stay x y hx.1 e,e⟩))
  have h := (units_order ((bypass_jump D Z).girth c.girth) (by omega)
    (hs.ne c.ne) hrow).trans (units_le ..)
  rw [Nat.sub_sub,Nat.sub_mul,add_mul,mul_comm (cnt Z)] at h
  have := c.dcost
  have := c.cost
  have := Nat.mul_le_mul_right d hg
  omega

end CH.Half
