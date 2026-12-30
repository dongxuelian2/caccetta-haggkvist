module

public import CH.Core

/-!
Sending to a common exit set. Adding weight at the successors of the
rows of internal degree one bounds the number of other rows.
-/
@[expose] public section

namespace CH.Reverse
open Finset
open scoped Classical

variable {V : Type} [Fintype V] {D : V → V → Prop} {F : ℕ → V → Prop}
  {g r j : ℕ} {S Z : V → Prop}

structure Trap (D : V → V → Prop) (r : ℕ) (S Z : V → Prop) : Prop where
  ne : ∃ x, S x
  size : cnt Z + 1 = r
  stay : ∀ x, S x → ∀ y, D x y → S y ∨ Z y

theorem Piece.trap (p : Piece D F j S) (f : Front D 2 F)
    (hz : cnt (layer F (j+1)) + 1 = r) : Trap D r S (layer F (j+1)) := by
  refine ⟨p.ne,hz,?_⟩
  intro x hx y e
  exact (next_layer f (p.sub x hx).1 e).imp_left (p.stay x y hx e)

def full (D : V → V → Prop) (S : V → Prop) (x : V) := S x ∧ rowCnt D S x = 1

theorem Trap.inside (t : Trap D r S Z) (h : Hyp D g r) :
    ∀ x, S x → 1 ≤ rowCnt D S x := by
  intro x hx
  have := t.size
  have := (h.deg x).trans (row_cover (t.stay x hx))
  omega

theorem Trap.send (t : Trap D r S Z) (h : Hyp D g r) {x z : V}
    (hx : full D S x) (hz : Z z) : D x z := by
  have ht : cnt (D x) ≤ rowCnt D S x + rowCnt D Z x :=
    cnt_cover fun y e => (t.stay x hx.1 y e).imp (fun a => ⟨a,e⟩) (fun a => ⟨a,e⟩)
  have hb : cnt Z ≤ rowCnt D Z x := by
    have := hx.2
    have := h.deg x
    have := t.size
    omega
  exact (cnt_eq_of_subset (P := fun y => Z y ∧ D x y) (fun _ hy => hy.1) hb hz).2

theorem sum_indicator (P : V → Prop) :
    (∑ x, if P x then 1 else 0) = cnt P := by
  simp only [cnt, ← sum_filter, sum_const, smul_eq_mul, mul_one]

def marked (D : V → V → Prop) (S : V → Prop) (y : V) :=
  ∃ x, full D S x ∧ S y ∧ D x y

theorem marked_le (D : V → V → Prop) (S : V → Prop) : cnt (marked D S) ≤ cnt (full D S) := by
  let P := fun x y => full D S x ∧ S y ∧ D x y
  have hrow (x) : cnt (P x) ≤ if full D S x then 1 else 0 := by
    split
    next hx =>
      exact (show cnt (P x) ≤ rowCnt D S x from cnt_mono fun _ h => h.2).trans_eq hx.2
    next hx => exact le_of_eq (cnt_empty fun _ h => hx h.1)
  have hcol (y) : (if marked D S y then 1 else 0) ≤ cnt (fun x => P x y) := by
    split
    next hy => exact cnt_iff.mpr hy
    next => omega
  have hs := sum_le_sum (s := univ) fun x _ => hrow x
  have ht := sum_le_sum (s := univ) fun y _ => hcol y
  rw [count_pairs P,sum_indicator] at hs
  rw [sum_indicator] at ht
  exact ht.trans hs

theorem Trap.many (t : Trap D r S Z) (h : Hyp D g r) :
    2*g ≤ cnt S + cnt (full D S) + 50 := by
  let w := fun y => (1:ℝ) + if marked D S y then 1 else 0
  have hw (y) : 0 < w y := by unfold w; split <;> norm_num
  have he (P : V → Prop) :
      mass w P = (cnt P:ℝ) + (cnt (fun y => P y ∧ marked D S y):ℝ) := by
    rw [← cnt_real,← cnt_real]
    unfold mass
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    by_cases hy : P y <;> simp [hy,w]
  have hl := h.large
  obtain ⟨x,hx,hs⟩ := valid_25 (g := g) (by omega) D w h.girth hw S t.ne
  rw [he,he] at hs
  let R := fun y => S y ∧ D x y
  have hr : 2 ≤ cnt R + cnt (fun y => R y ∧ marked D S y) := by
    have hd : 1 ≤ cnt R := t.inside h x hx
    by_cases hd' : cnt R = 1
    · obtain ⟨y,hy⟩ := cnt_iff.mp hd
      have : 0 < cnt (fun y => R y ∧ marked D S y) :=
        cnt_pos (x := y) ⟨hy,x,⟨hx,hd'⟩,hy⟩
      omega
    · omega
  have hm : cnt (fun y => S y ∧ marked D S y) ≤ cnt (full D S) :=
    (cnt_mono fun _ hy => hy.2).trans (marked_le D S)
  have hmr : (cnt (fun y => S y ∧ marked D S y):ℝ) ≤ (cnt (full D S):ℝ) :=
    by exact_mod_cast hm
  have hrr : (2:ℝ) ≤ (cnt R:ℝ) + (cnt (fun y => R y ∧ marked D S y):ℝ) :=
    by exact_mod_cast hr
  have hg : (25:ℝ) ≤ g := by exact_mod_cast (show 25 ≤ g by omega)
  have hh := mul_le_mul_of_nonneg_left hrr (sub_nonneg.mpr hg)
  dsimp [R] at hh
  have hc : (2:ℝ)*g ≤ (cnt S:ℝ) + cnt (full D S) + 50 := by linarith
  exact_mod_cast hc

theorem Trap.few (t : Trap D r S Z) (h : Hyp D g r)
    {T : V → Prop} (hs : ∀ x, S x → T x) (ht : cnt T ≤ r+100) :
    cnt (fun x => T x ∧ ¬full D S x) ≤ 2*(r-g)+250 := by
  have := cnt_sub T (full D S) (fun _ hx => hs _ hx.1)
  have := cnt_mono hs
  have := t.many h
  omega

end CH.Reverse
