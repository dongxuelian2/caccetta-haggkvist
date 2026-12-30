module

public import CH.WideCut

/-!
A deterministic hitting set for large rows. One round reduces the
number of missed rows by a prescribed factor. Iteration only needs an
integer exponent bound on the number of rows.
-/
@[expose] public section

namespace CH.Wide
open Finset
open scoped Classical
open Front Reverse

variable {V : Type} [Fintype V] {D R : V → V → Prop} {F : ℕ → V → Prop}
  {m g r d i j k a u b t p : ℕ} {S P Q X : V → Prop}

theorem rectangle (D : V → V → Prop) (P Q : V → Prop)
    (hrow : ∀ x, P x → a ≤ rowCnt D Q x)
    (hcol : ∀ y, Q y → cnt (fun x => P x ∧ D x y) ≤ b) :
    cnt P*a ≤ cnt Q*b := by
  let B := fun x y => P x ∧ Q y ∧ D x y
  have hr (x) : (if P x then 1 else 0)*a ≤ cnt (B x) := by
    split
    next hx =>
      rw [one_mul]
      exact (hrow x hx).trans (cnt_mono (fun _ e => ⟨hx,e⟩))
    next => simp
  have hc (y) : cnt (fun x => B x y) ≤ (if Q y then 1 else 0)*b := by
    split
    next hy =>
      rw [one_mul]
      exact (cnt_mono (fun x e => ⟨e.1,e.2.2⟩)).trans (hcol y hy)
    next hy => rw [cnt_empty (fun _ e => hy e.2.1),zero_mul]
  have hs := sum_le_sum (s := univ) fun x _ => hr x
  have ht := sum_le_sum (s := univ) fun y _ => hc y
  rw [count_pairs B, ← sum_mul,sum_indicator] at hs
  rw [← sum_mul,sum_indicator] at ht
  exact hs.trans ht

def miss (D : V → V → Prop) (P Z : V → Prop) (x : V) :=
  P x ∧ ∀ y, Z y → ¬ D x y

theorem empty_size : cnt (fun _ : V => False) = 0 := by simp [cnt]

theorem thinner (D : V → V → Prop) (P Q : V → Prop)
    (hrow : ∀ x, X x → a ≤ rowCnt D Q x)
    (hQ : 0 < cnt Q) (ht : 0 < t) (hcost : m*cnt Q ≤ a*t)
    (hbig : cnt P < m*cnt X) :
    ∃ y, Q y ∧ cnt P < cnt (fun x => X x ∧ D x y)*t := by
  by_contra! hn
  have hh := rectangle D X Q hrow (b := cnt P / t)
    fun y hy => (Nat.le_div_iff_mul_le ht).mpr (hn y hy)
  have hh' := Nat.mul_le_mul_right t hh
  rw [mul_assoc,mul_assoc] at hh'
  have h1 := hh'.trans (Nat.mul_le_mul_left (cnt Q) (Nat.div_mul_le_self _ _))
  have h2 := (Nat.mul_le_mul_left (cnt X) hcost).trans h1
  rw [← mul_assoc, mul_comm (cnt X) m, mul_comm (cnt Q)] at h2
  exact (not_lt_of_ge (le_of_mul_le_mul_right h2 hQ)) hbig

theorem one_round (D : V → V → Prop) (P Q : V → Prop)
    (hrow : ∀ x, P x → a ≤ rowCnt D Q x)
    (ha : 0 < a) (ht : 0 < t) (hcost : m*cnt Q ≤ a*t) :
    ∃ Z, (∀ y, Z y → Q y) ∧ cnt Z ≤ t ∧ m*cnt (miss D P Z) ≤ cnt P := by
  have main (i : ℕ) : ∃ Z, (∀ y, Z y → Q y) ∧ cnt Z ≤ i ∧
      (m*cnt (miss D P Z) ≤ cnt P ∨
       cnt (miss D P Z)*t + cnt P*i ≤ cnt P*t) := by
    induction i with
    | zero =>
      refine ⟨fun _ => False, by simp, by simp [cnt], Or.inr ?_⟩
      rw [mul_zero,add_zero]
      exact Nat.mul_le_mul_right _ (cnt_mono fun _ h => h.1)
    | succ i ih =>
      obtain ⟨Z,hsub,hZ,hz⟩ := ih
      by_cases hs : m*cnt (miss D P Z) ≤ cnt P
      · exact ⟨Z,hsub,by omega,Or.inl hs⟩
      have hprev := hz.resolve_left hs
      have hQ : 0 < cnt Q := by
        have hpos : 0 < cnt (miss D P Z) := by
          by_contra! h
          rw [show cnt (miss D P Z) = 0 by omega, mul_zero] at hs
          omega
        obtain ⟨x,hx⟩ := cnt_iff.mp hpos
        exact ha.trans_le ((hrow x hx.1).trans (cnt_mono fun _ h => h.1))
      obtain ⟨y,hy,hb⟩ := thinner D P Q (X := miss D P Z)
        (fun x h => hrow x h.1) hQ ht hcost (lt_of_not_ge hs)
      let W := fun z => Z z ∨ z = y
      have hW : cnt W ≤ i+1 := by
        have := cnt_or_le Z (fun z => z = y)
        have he : cnt (fun z => z = y) = 1 := by
          unfold cnt
          have hx : univ.filter (fun z => z = y) = ({y} : Finset V) := by ext; simp
          rw [hx,card_singleton]
        unfold W
        omega
      refine ⟨W,fun z hz => hz.elim (hsub z) (fun h => h.symm ▸ hy),hW,Or.inr ?_⟩
      have hsum : cnt (miss D P W) + cnt (fun x => miss D P Z x ∧ D x y) ≤
          cnt (miss D P Z) :=
        cnt_disjoint_le (fun _ h => ⟨h.1,fun z hz => h.2 z (Or.inl hz)⟩)
          (fun _ h => h.1) (fun _ h e => h.2 y (Or.inr rfl) e.2)
      have hh := Nat.mul_le_mul_right t hsum
      rw [add_mul] at hh
      rw [Nat.mul_succ]
      omega
  obtain ⟨Z,hz,hz',hz''⟩ := main t
  refine ⟨Z,hz,hz',hz''.elim id ?_⟩
  intro he
  have h0 := Nat.le_of_mul_le_mul_right
    (show cnt (miss D P Z)*t ≤ 0*t by omega) ht
  rw [show cnt (miss D P Z) = 0 by omega,mul_zero]
  omega

theorem hit_once (D : V → V → Prop) (P Q : V → Prop)
    (hrow : ∀ x, P x → a ≤ rowCnt D Q x)
    (ha : 0 < a) (ht : 0 < t) (hcost : m*cnt Q ≤ a*t) (hsize : cnt P < m^i) :
    ∃ Z, (∀ y, Z y → Q y) ∧ cnt Z ≤ i*t ∧ ∀ x, P x → ∃ y, Z y ∧ D x y := by
  induction i generalizing P with
  | zero =>
    refine ⟨fun _ => False, by simp, by simp [cnt],fun x hx => ?_⟩
    rw [pow_zero] at hsize
    have := cnt_pos hx
    omega
  | succ i ih =>
    obtain ⟨Z,hs,hz,hc⟩ := one_round D P Q hrow ha ht hcost
    have hh : cnt (miss D P Z) < m^i := by
      rw [pow_succ'] at hsize
      exact lt_of_mul_lt_mul_left (hc.trans_lt hsize) (Nat.zero_le _)
    obtain ⟨W,hs',hw,hg⟩ := ih (P := miss D P Z) (fun x h => hrow x h.1) hh
    refine ⟨fun y => Z y ∨ W y,fun y hy => hy.elim (hs y) (hs' y),?_,?_⟩
    · rw [Nat.succ_mul]
      have := cnt_or_le Z W
      omega
    intro x hx
    by_cases hb : ∃ y, Z y ∧ D x y
    · exact hb.imp fun _ h => ⟨Or.inl h.1,h.2⟩
    push Not at hb
    exact (hg x ⟨hx,hb⟩).imp fun _ h => ⟨Or.inr h.1,h.2⟩

theorem hit_many (D : V → V → Prop) (P Q : V → Prop)
    (hrow : ∀ x, P x → a+k ≤ rowCnt D Q x)
    (ha : 0 < a) (ht : 0 < t) (hcost : m*cnt Q ≤ a*t) (hsize : cnt P < m^i) :
    ∃ Z, (∀ y, Z y → Q y) ∧ cnt Z ≤ k*(i*t) ∧ ∀ x, P x → k ≤ rowCnt D Z x := by
  induction k with
  | zero => exact ⟨fun _ => False,by simp,by simp [cnt],by simp⟩
  | succ k ih =>
    obtain ⟨Z,hs,hz,hc⟩ := ih (fun x h => le_trans (by omega) (hrow x h))
    let B := fun x => P x ∧ rowCnt D Z x = k
    let A := fun y => Q y ∧ ¬ Z y
    have hr (x) (hx : B x) : a ≤ rowCnt D A x := by
      have h : rowCnt D Q x ≤ rowCnt D A x + rowCnt D Z x := by
        apply cnt_cover
        intro y hy
        by_cases hb : Z y
        · exact Or.inr ⟨hb,hy.2⟩
        exact Or.inl ⟨⟨hy.1,hb⟩,hy.2⟩
      have := hrow x hx.1
      have := hx.2
      omega
    obtain ⟨W,hs',hw,hg⟩ := hit_once D B A hr ha ht
      ((Nat.mul_le_mul_left m (cnt_mono fun _ h => h.1)).trans hcost)
      ((cnt_mono fun _ h => h.1).trans_lt hsize)
    let U := fun y => Z y ∨ W y
    refine ⟨U,fun y hy => hy.elim (hs y) (fun h => (hs' y h).1),?_,?_⟩
    · rw [Nat.succ_mul]
      exact (cnt_or_le Z W).trans (Nat.add_le_add hz hw)
    intro x hx
    have hle (y) (h : Z y ∧ D x y) : U y ∧ D x y := ⟨Or.inl h.1,h.2⟩
    rcases (hc x hx).eq_or_lt with he|he
    · obtain ⟨y,hy,hd⟩ := hg x ⟨hx,he.symm⟩
      rw [he]
      exact cnt_strict hle (x := y) ⟨Or.inr hy,hd⟩ (fun h => (hs' y hy).2 h.1)
    exact he.trans_le (cnt_mono hle)

end CH.Wide
