module

public import CH.NoBack

/-!
A prefix bound with no allowance. A record minimum at the start
controls suffixes crossing that start. An initial collection of exact
bounds plays the same role in the final restart.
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

theorem exact_tail (c : Setting D m g r) (safe : Safe D m g r a) (ha : a ≤ r)
    (q : Book D R F m r) (hji : j ≤ i)
    (hsize : cnt (F j)+(i-j)*a+buffer m*r ≤ g*r)
    (slope : ∀ k ≤ j, cnt (tailSet F j k) ≤ k*r)
    (base : ∀ k, j ≤ k → k ≤ window m+6 → cnt (F j)+(k-j)*a ≤ cnt (F k)) :
    cnt (F j)+(i-j)*a ≤ cnt (F i) := by
  suffices ∀ l ≤ i, j ≤ l → cnt (F j)+(l-j)*a ≤ cnt (F l) from this i le_rfl hji
  intro l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro hl hj
    by_cases h0 : l ≤ window m+6
    · exact base l hj h0
    by_cases hj' : j = l
    · subst l; simp
    obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
    change l = t+1 at ht
    subst l
    by_contra! hn
    rw [show t+1-j = (t-j)+1 by omega,Nat.succ_mul (t-j) a] at hn
    have hprev := ih t (by omega) (by omega) (by omega)
    have hnext := size_next q.front t
    let v := cnt (F t)-(cnt (F j)+(t-j)*a)
    have he : v+(cnt (F j)+(t-j)*a) = cnt (F t) := Nat.sub_add_cancel hprev
    have hp : cnt (F t)+buffer m*r ≤ g*r := by
      have hle := Nat.mul_le_mul_right a (show (t-j)+1 ≤ i-j by omega)
      rw [Nat.succ_mul (t-j) a] at hle
      omega
    apply q.no_fail c safe (by omega) hp _ ha (show cnt (layer F (t+1)) + v < a by omega)
    intro k hk
    have h1 := q.front.size_tail t k
    have h2 := Nat.mul_le_mul_left k ha
    by_cases hk' : j ≤ t-k
    · have hh := ih (t-k) (by omega) (by omega) hk'
      have h3 : (t-j)*a ≤ (t-k-j)*a+k*a := by
        rw [← add_mul]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    have h3 : (j-(t-k)) ≤ j := Nat.sub_le _ _
    have hh := slope _ h3
    have h4 := q.front.size_tail j (j-(t-k))
    rw [show j-(j-(t-k)) = t-k by omega] at h4
    have h5 : (t-j)*a + (j-(t-k))*r ≤ k*r := by
      apply le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left (t-j) ha) _)
      rw [← add_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    omega

theorem selected_tail (o : Opt D m g r a d) (f : CloseList D R F m g r a)
    (h : Selected D F m g r a j) (hji : j ≤ i) (hi : i ≤ earlyLimit m) :
    cnt (F j)+(i-j)*a ≤ cnt (F i) := by
  have ht := o.toSetting.toScale.early_time
  have hl := h.lo
  have hr := o.split
  apply exact_tail o.toSetting o.safe (by omega) f.book hji _ h.slope
  · intro k hk hk'
    unfold initLen at ht
    omega
  have hh : cnt (F j)+(i-j)*a ≤ (earlyLimit m+1+(i-j))*r := by
    rw [add_mul]
    exact Nat.add_le_add (early_size o f (by omega)) (Nat.mul_le_mul_left _ (by omega))
  exact (Nat.add_le_add_right hh _).trans (by rw [← add_mul]; exact Nat.mul_le_mul_right _ (by omega))

theorem final_start (o : Opt D m g r a d) (f : CloseList D R F m g r a)
    (h : Selected D F m g r a j) (hn : n+buffer m ≤ g) :
    n*a ≤ cnt (seed D (layer F j) n) := by
  have ht := o.toSetting.toScale.early_time
  have hl := h.lo
  have hr := o.split
  have hp : 1 ≤ j := by omega
  have he : cnt (layer F j) = a := by
    have hh := h.left.2
    rwa [Nat.sub_add_cancel hp] at hh
  have hne : 0 < cnt (layer F j) := by
    have := o.du
    have := o.lower
    have := o.toSetting.toScale.base
    have := o.toSetting.toScale.mp
    omega
  let W := seed D (layer F j)
  have hw : Front D 2 W := seed_front D hne
  have hzero := cnt_empty hw.zero
  have hb (k) (_ : 0 ≤ k) (hk : k ≤ window m+6) :
      cnt (W 0)+(k-0)*a ≤ cnt (W k) := by
    rw [hzero,zero_add,Nat.sub_zero]
    by_cases h0 : k = 0
    · simp [h0]
    have hstep : cnt (F j)+(j+(k-1)-j)*a ≤ cnt (F (j+(k-1))) := by
      apply exact_tail o.toSetting o.safe (by omega) f.book (by omega) _ h.slope
      · intro t h1 h2; unfold initLen at ht; omega
      have hle : cnt (F j) + (j+(k-1)-j)*a ≤ (earlyLimit m+1+(k-1))*r := by
        rw [add_mul,Nat.add_sub_cancel_left]
        exact Nat.add_le_add (early_size o f (by have := h.hi; omega))
          (Nat.mul_le_mul_left _ (by omega))
      exact (Nat.add_le_add_right hle _).trans (by
        rw [← add_mul]; exact Nat.mul_le_mul_right _ (by unfold initLen earlyLimit at ht; unfold earlyLimit; omega))
    have hf (t) (ht' : j ≤ t) (ht'' : t ≤ j+(k-1)) (x) (hx : layer F t x) : W k x := by
      obtain ⟨y,hy,u,hu,w⟩ := pull_to f.consec (by omega) ht' hx
      exact ⟨y,hy,u,by omega,w⟩
    have hsub (t) (ht' : j ≤ t) (ht'' : t ≤ j+(k-1)) :
        ∀ x, F t x → F (j-1) x ∨ W k x := by
      induction t,ht' using Nat.le_induction with
      | base => exact fun x hx => (Front.cover F j 1 hx).imp_right (hf j le_rfl ht'' x)
      | succ t ht' ih =>
        intro x hx
        rcases Front.cover F (t+1) 1 hx with h1|h1
        · rw [Nat.add_sub_cancel] at h1
          exact ih (by omega) x h1
        exact Or.inr (hf (t+1) (by omega) ht'' _ h1)
    have hh := cnt_cover (hsub (j+(k-1)) (by omega) le_rfl)
    have hj := f.book.front.size_tail j 1
    change cnt (tailSet F j 1) = a at he
    rw [Nat.add_sub_cancel_left,Nat.sub_mul,one_mul] at hstep
    omega
  have hcap : cnt (W 0)+(n-0)*a + buffer m*r ≤ g*r := by
    rw [hzero,zero_add,Nat.sub_zero]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left n (show a ≤ r by omega)) _).trans
      (by rw [← add_mul]; exact Nat.mul_le_mul_right _ hn)
  have hh := exact_tail o.toSetting o.safe (by omega) (o.toSetting.ordinary hw)
    (Nat.zero_le n) hcap (by
      intro k hk
      have := hw.size_tail 0 k
      omega) hb
  rwa [hzero,zero_add,Nat.sub_zero] at hh

end CH.Wide
