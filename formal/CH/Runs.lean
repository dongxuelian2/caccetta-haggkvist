module

public import CH.ForwardStep

/-!
Find two consecutive zero increments early, or four once the total
excess has dropped. A large increment may be charged twice.
-/
@[expose] public section

namespace CH.Reverse
open Finset
open scoped Classical

variable {g : ℕ} {p : ℕ → ℕ} {a s : ℕ}

def PairAt (p : ℕ → ℕ) (j : ℕ) :=
  p (j+1) = p (j-1) ∧ p (j-1) ≤ p (j-2)+100

theorem before_pair (ha : 2 ≤ a)
    (hm : ∀ i k, i ≤ k → k ≤ s → p i ≤ p k)
    (hno : ∀ j, a ≤ j → j < s → ¬ PairAt p j) :
    s ≤ a + 2*p s ∧ (100 + p (s-1) < p s → s+2 ≤ a + 2*p s) := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    by_cases h : s ≤ a
    · omega
    have hr := ih (s-2) (by omega) (fun i k ik hk => hm i k ik (by omega))
      (fun j h1 h2 => hno j h1 (by omega))
    have hlt := hm (s-2) (s-1) (by omega) (by omega)
    have he := hm (s-1) s (by omega) le_rfl
    have hbad := hno (s-1) (by omega) (by omega)
    unfold PairAt at hbad
    rw [show s-1+1 = s by omega,show s-1-1 = s-2 by omega,show s-1-2 = s-2-1 by omega] at hbad
    omega

theorem find_pair (hg : 10000000 ≤ g) (hm : ∀ i k, i ≤ k → k ≤ span g → p i ≤ p k)
    (hp : 1000*p (span g) ≤ 201*g) :
    ∃ j, late g ≤ j ∧ 100*j ≤ 64*g ∧ j+1 ≤ span g ∧ PairAt p j ∧
      ∀ i, i < j → i ≤ late g + 2*p i := by
  have ha : 2 ≤ late g := by unfold late; omega
  have hs : 64*g/100 ≤ span g := by unfold span back; omega
  let T := fun j => late g ≤ j ∧ j < 64*g/100 ∧ PairAt p j
  have hh : ∃ j, T j := by
    by_contra! hn
    have H := before_pair (s := 64*g/100) ha (fun i k h1 h2 => hm i k h1 (by omega))
      (fun j h1 h2 h3 => hn j ⟨h1,h2,h3⟩)
    have := hm _ _ hs le_rfl
    unfold late at H
    omega
  let j := Nat.find hh
  obtain ⟨hl,hj,ht⟩ := (show T j from Nat.find_spec hh)
  refine ⟨j,hl,by omega,by omega,ht,?_⟩
  intro i hi
  apply (before_pair ha (fun x y h1 h2 => hm x y h1 (by omega : y ≤ span g)) ?_).1
  intro k h1 h2 h3
  have h4 : j ≤ k := Nat.find_min' hh ⟨h1,by omega,h3⟩
  omega

theorem find_four (hg : 10000000 ≤ g) (hm : ∀ i k, i ≤ k → k ≤ span g → p i ≤ p k)
    (hp : p (span g) ≤ 10000) :
    ∃ j, late g ≤ j ∧ 100*j ≤ 24*g ∧ j+1 ≤ span g ∧ p (j+1) = p (j-3) := by
  have hl : 10 ≤ late g := by unfold late; omega
  have hs : 24*g/100 ≤ span g := by unfold span back; omega
  by_contra! hn
  have hi (s : ℕ) (hs' : s ≤ 24*g/100) : s ≤ late g + 4*p s := by
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      by_cases h : s ≤ late g
      · omega
      have := ih (s-4) (by omega) (by omega)
      have hh := hn (s-1) (by omega) (by omega) (by omega)
      rw [show s-1+1 = s by omega,show s-1-3 = s-4 by omega] at hh
      have := hm (s-4) s (by omega) (by omega)
      omega
  have hh := hi _ le_rfl
  have := hm _ _ hs le_rfl
  unfold late at hh
  omega

end CH.Reverse
