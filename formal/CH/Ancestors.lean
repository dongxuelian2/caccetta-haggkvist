module

public import CH.Site

/-!
Bounded paths from the earlier levels into the set A. The cost of
exceptional vertices of the last earlier level is counted only once
for each of their two possible roles.
-/
@[expose] public section

namespace CH.Reverse
open Finset
open scoped Classical

open Front
variable {V : Type} {D : V → V → Prop} {F : ℕ → V → Prop}
  {A : V → Prop} {j i k : ℕ} {x y : V}

def up (D : V → V → Prop) (F : ℕ → V → Prop) (j : ℕ) (A : V → Prop) :
    ℕ → V → Prop
  | 0 => fun _ => False
  | i+1 => fun x => F (j-1) x ∧ ∃ y, D x y ∧ (A y ∨ up D F j A i y)

abbrev shell (D : V → V → Prop) (F : ℕ → V → Prop) (j : ℕ)
    (A : V → Prop) (i : ℕ) :=
  fun x => up D F j A (i+1) x ∧ ¬ up D F j A i x

abbrev clash (D : V → V → Prop) (F : ℕ → V → Prop) (j : ℕ)
    (A : V → Prop) (i : ℕ) :=
  fun x => layer F (j-1) x ∧ shell D F j A i x

local notation "U" => up D F j A
local notation "B" => layer F (j-1)

theorem up_zero (hx : U 0 x) : False := hx

theorem up_sub (hx : U i x) : F (j-1) x := by
  cases i
  · exact (up_zero hx).elim
  · exact hx.1

theorem up_first (hx : F (j-1) x) (e : D x y) (hy : A y) : U 1 x :=
  ⟨hx,y,e,Or.inl hy⟩

theorem up_prev (hx : F (j-1) x) (e : D x y) (hy : U i y) : U (i+1) x :=
  ⟨hx,y,e,Or.inr hy⟩

theorem up_step (hx : U i x) : U (i+1) x := by
  induction i generalizing x with
  | zero => exact (up_zero hx).elim
  | succ i ih =>
    obtain ⟨hp,y,e,hy⟩ := hx
    exact ⟨hp,y,e,hy.imp_right ih⟩

theorem up_mono (hik : i ≤ k) (hx : U i x) : U k x := by
  induction k,hik using Nat.le_induction with
  | base => exact hx
  | succ k hk ih => exact up_step ih

theorem up_hit (hx : U i x) : Hit D A i x := by
  induction i generalizing x with
  | zero => exact (up_zero hx).elim
  | succ i ih =>
    obtain ⟨_,y,e,hy|hy⟩ := hx
    · exact ⟨y,hy,Near.pre e (Near.self D _ y)⟩
    · obtain ⟨z,hz,w⟩ := ih hy
      exact ⟨z,hz,Near.pre e w⟩

variable [Fintype V]

theorem up_tail (f : Front D 2 F) (ha : ∀ x, A x → layer F j x) (hx : U i x) :
    tailSet F (j-1) i x := by
  induction i generalizing x with
  | zero => exact (up_zero hx).elim
  | succ i ih =>
    obtain ⟨hp,y,e,hy|hy⟩ := hx
    · exact ⟨hp,fun hn => (ha y hy).2 (f.prior (j := j) (k := 1)
        (f.incl (by omega) hn) e)⟩
    · exact f.prev_tail x y hp e (ih hy)

theorem up_base (f : Front D 2 F) (ha : ∀ x, A x → layer F j x) (x) (hx : U 1 x) :
    B x := up_tail f ha hx

theorem up_diff (D : V → V → Prop) (F : ℕ → V → Prop) (j : ℕ) (A : V → Prop) (i : ℕ) :
    cnt (shell D F j A i) + cnt (up D F j A i) = cnt (up D F j A (i+1)) :=
  cnt_sub _ _ fun _ hx => up_step hx

noncomputable def missed (D : V → V → Prop) (F : ℕ → V → Prop) (j : ℕ) (A : V → Prop) :=
  cnt (fun x => layer F (j-1) x ∧ ¬up D F j A 2 x)

noncomputable def billed (D : V → V → Prop) (F : ℕ → V → Prop) (j : ℕ) (A : V → Prop)
    (i : ℕ) :=
  cnt (fun x => (layer F (j-1) x ∧ ¬up D F j A 2 x) ∧ up D F j A i x)

noncomputable def feeAt (D : V → V → Prop) (F : ℕ → V → Prop) (j : ℕ) (A : V → Prop)
    (i : ℕ) :=
  billed D F j A (i+1) + 10*billed D F j A (i+2)

theorem billed_bound (i : ℕ) : billed D F j A i ≤ missed D F j A :=
  cnt_mono fun _ h => h.1

theorem fee_bound (i : ℕ) : feeAt D F j A i ≤ 11*missed D F j A := by
  have := billed_bound (D := D) (F := F) (j := j) (A := A) (i+1)
  have := billed_bound (D := D) (F := F) (j := j) (A := A) (i+2)
  unfold feeAt
  omega

theorem bill_step (hi : 2 ≤ i) :
    billed D F j A i + cnt (clash D F j A i) ≤ billed D F j A (i+1) := by
  apply cnt_disjoint_le
  · exact fun _ h => ⟨h.1,up_step h.2⟩
  · exact fun _ h => ⟨⟨h.1,fun he => h.2.2 (up_mono hi he)⟩,h.2.1⟩
  · exact fun _ h h' => h'.2.2 h.2

theorem fee_step (hi : 2 ≤ i) :
    feeAt D F j A (i-1) + cnt (clash D F j A i) + 10*cnt (clash D F j A (i+1)) ≤
      feeAt D F j A i := by
  have := bill_step (D := D) (F := F) (j := j) (A := A) hi
  have h2 := bill_step (D := D) (F := F) (j := j) (A := A) (i := i+1) (by omega)
  rw [show i+1+1 = i+2 by omega] at h2
  unfold feeAt
  rw [show i-1+1 = i by omega,show i-1+2=i+1 by omega]
  omega

end CH.Reverse
