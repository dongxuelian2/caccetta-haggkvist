module

public import CH.Direct

/-!
Allowing one extra step per path makes the reverse reachability
count gain at least g/4 at every level until the entire nonreturning
set is reached. Extra time at the first layer has the same effect.
-/
@[expose] public section

namespace CH.Wide
open Finset
open scoped Classical
open Front Reverse

variable {V : Type} [Fintype V] {D R : V → V → Prop} {F : ℕ → V → Prop}
  {m g r d i j k a u b t p : ℕ} {S P Q X : V → Prop}
variable {n v l h e s : ℕ} {Y Z A B : V → Prop} {x y : V}
variable {E z : ℕ} {C : V → Prop}
namespace Band

variable (w : Band D R F m g r j l u b e E)
include w

theorem first_steps (p : Aim D F j A g r z)
    (hn : ∃ x, panel D F j 1 x ∧ ¬reach D F j A 1 k x) :
    k*g ≤ 4*cnt (reach D F j A 1 k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsub (x) (hx : reach D F j A 1 k x) : reach D F j A 1 (k+1) x :=
      ⟨hx.1,target_mono hx.2 (by omega)⟩
    have hg := w.first_gain p hsub (fun x y e h => target_step h.2 e (by omega)) hn
    have hp := ih (hn.imp fun x hx => ⟨hx.1,fun hy => hx.2 (hsub x hy)⟩)
    have := p.high
    have := w.toScale.base
    rw [Nat.succ_mul k g]
    omega

theorem reach_steps (p : Aim D F j A g r z) (hs : 1 ≤ s) (hs' : s ≤ l)
    (hk : 1 ≤ k) (hn : ∃ x, panel D F j s x ∧ ¬reach D F j A s k x) :
    (s-1+k)*g ≤ 4*cnt (reach D F j A s k) := by
  induction s,hs using Nat.le_induction with
  | base => simpa using w.first_steps p hn
  | succ s hs ih =>
    have hsub (x) (hx : reach D F j A (s+1) 0 x) : reach D F j A (s+1) k x :=
      ⟨hx.1,target_mono hx.2 (by omega)⟩
    have hg := w.advance hs hs' hsub (fun x y e h => target_step h.2 e (by omega)) hn
    have hcap := w.cap (show s ≤ l by omega)
    have h0 := (w.reach_many p (by omega) hs').2
    have hl := w.small
    have he := w.fees
    by_cases hh : ∃ x, panel D F j s x ∧ ¬ reach D F j A s k x
    · have hp := ih (by omega) hh
      rw [show s+1-1+k = (s-1+k)+1 by omega,Nat.succ_mul (s-1+k) g]
      omega
    push Not at hh
    have := cnt_mono hh
    have := (w.size (show s ≤ l by omega)).2
    have h2 : cnt (reach D F j A (s+1) k) ≤ cnt (layer F (j-(s+1))) :=
      cnt_mono (fun _ h => sealed_layer h.1)
    have := w.cap hs'
    have := w.toScale.large
    omega

theorem all_hit (p : Aim D F j A g r z) (hs : 1 ≤ s) (hs' : s ≤ l)
    (hn : s ≤ n) (hl : 40*m ≤ n) (hx : panel D F j s x) :
    Hit D A n x := by
  let k := n-(s-1)
  have hk : 1 ≤ k := by unfold k; omega
  have ht : s-1+k = n := by unfold k; omega
  by_contra hb
  have hg := w.reach_steps p hs hs' hk
    ⟨x,hx,fun h => hb (ht ▸ h.2)⟩
  rw [ht] at hg
  have hh : cnt (reach D F j A s k) ≤ 2*r :=
    (cnt_mono (fun _ h => h.1)).trans (w.size hs').1
  have h1 := Nat.mul_le_mul_right g hl
  rw [mul_assoc,mul_comm m g] at h1
  have := w.toScale.outside
  have := w.toScale.rp
  omega

end Band

end CH.Wide
