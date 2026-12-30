module

public import CH.Runs

/-!
The excess over i(r−1) cannot decrease on a list ending with
small excess. We record the consequences for individual layers.
-/
@[expose] public section

namespace CH.Reverse
open Finset
open scoped Classical

open Front
variable {V : Type} [Fintype V] {D : V → V → Prop} {F : ℕ → V → Prop}
  {g r j k s : ℕ} {p : ℕ → ℕ}

structure Tight (F : ℕ → V → Prop) (g r : ℕ) (p : ℕ → ℕ) : Prop where
  eq : ∀ i, i ≤ span g → cnt (F i) = i*(r-1)+p i
  mono : ∀ i k, i ≤ k → k ≤ span g → p i ≤ p k

theorem Hyp.tight (h : Hyp D g r) (f : Front D 2 F)
    (hf : r-1 ≤ cnt (F 1)) (hs : s ≤ slack g r)
    (hend : cnt (F (span g)) ≤ span g*(r-1)+s) :
    ∃ p, Tight F g r p ∧ p (span g) ≤ s := by
  let p := fun i => cnt (F i)-i*(r-1)
  have he (i) (hi : i ≤ span g) : cnt (F i) = i*(r-1)+p i :=
    (Nat.add_sub_of_le (h.grow f hf hi)).symm
  have hb (i) (hi : i ≤ span g) : p i ≤ s := by
    by_cases hz : i = 0
    · subst i
      simp [p,cnt_empty f.zero]
    by_contra! hn
    have hh := h.grow_from (e := s+1) f hf (by omega) (show 1 ≤ i by omega)
      (by rw [he _ hi]; omega) hi le_rfl
    omega
  refine ⟨p,⟨he,?_⟩,hb _ le_rfl⟩
  intro i k ik hk
  by_cases hz : i = 0
  · subst i
    simp [p,cnt_empty f.zero]
  have h1 := h.grow_from (e := p i) f hf ((hb i (by omega)).trans (by omega))
    (show 1 ≤ i by omega) (he _ (by omega)).ge ik hk
  rw [he _ hk] at h1
  omega

theorem Tight.tail (ht : Tight F g r p) (f : Front D 2 F) (hj : j ≤ span g) (k : ℕ) :
    cnt (tailSet F j k) + p (j-k) ≤ k*r+p j := by
  have he := f.size_tail j k
  rw [ht.eq j hj,ht.eq _ (by omega)] at he
  have := mul_tail j k (r-1)
  have := Nat.mul_le_mul_left k (Nat.sub_le r 1)
  omega

theorem Tight.layer_eq (ht : Tight F g r p) (f : Front D 2 F)
    (hj : 1 ≤ j) (hj' : j ≤ span g) :
    cnt (layer F j) + p (j-1) = r-1 + p j := by
  have he := f.size_tail j 1
  rw [ht.eq j hj',ht.eq _ (by omega)] at he
  have hm : j*(r-1) = (j-1)*(r-1)+(r-1) := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hj]
  unfold layer
  omega

theorem Tight.flat (ht : Tight F g r p) (f : Front D 2 F)
    (hk : k ≤ j-1) (hj : 1 ≤ j) (hjs : j ≤ s) (hs : s ≤ span g)
    (he : p s = p k) : cnt (layer F j) = r-1 := by
  have := ht.mono _ _ hk (by omega)
  have := ht.mono (j-1) j (by omega) (by omega)
  have := ht.mono _ _ hjs hs
  have := ht.layer_eq f hj (by omega)
  omega

theorem Tight.bounds (ht : Tight F g r p) (f : Front D 2 F) (hj : j ≤ span g)
    (hs : p (span g) ≤ s) :
    cnt (F j) ≤ j*r+s ∧ ∀ k, cnt (tailSet F j k) ≤ k*r+s := by
  have := ht.mono _ _ hj le_rfl
  constructor
  · rw [ht.eq _ hj]
    have := Nat.mul_le_mul_left j (Nat.sub_le r 1)
    omega
  intro k
  have := ht.tail f hj k
  omega

end CH.Reverse
