module

public import CH.ForcedLoss

/-!
Charge each actual shortfall to a complete preceding layer of g vertices
with common exits. Charges are along one list at a time.
-/
@[expose] public section

namespace CH
open Finset
open scoped Classical
variable {V : Type} [Fintype V] {D : V → V → Prop} {F : ℕ → V → Prop}
  {g i : ℕ}

namespace Front

theorem with_allowance (h : Front D g F) (hg : GirthAtLeast D g)
    (hsize : 480 ≤ g) (hdeg : ∀ x, g ≤ cnt (D x)) (e : ℕ → ℕ) (he : Monotone e)
    (hfirst : g ≤ cnt (F 1) + e 1)
    (hpay : ∀ j, 1 ≤ j → cnt (tailSet F j 1) = g →
      (∀ y, tailSet F j 1 y → CommonExits D g y) → e j + 1 ≤ e (j+1))
    (hi : i ≤ g/2+1) : i*g ≤ cnt (F i) + e i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => simp
    | succ j =>
      by_cases hz : j = 0
      · simpa [hz] using hfirst
      have hj : 1 ≤ j := by omega
      have hm : e j ≤ e (j+1) := he (by omega)
      have hh := ih j (by omega) (by omega)
      rw [Nat.succ_mul]
      by_contra! hbad
      let a := j*g - e j
      have ha : a ≤ j*g := Nat.sub_le _ _
      have hb : a ≤ cnt (F j) := by unfold a; omega
      have hp (k : ℕ) : a ≤ cnt (F (j-k)) + k*g := by
        have hu := ih (j-k) (by omega) (by omega)
        have hu' := he (Nat.sub_le j k)
        have hv : j*g ≤ (j-k)*g+k*g := by
          rw [← Nat.add_mul]
          exact Nat.mul_le_mul_right g (by omega)
        unfold a
        omega
      have hbad' : cnt (F (j+1)) < a+g := by unfold a; omega
      obtain ⟨h1,h2,h3⟩ := h.forced_loss hg hsize hdeg hj (by omega) ha hb hp hbad'
      have := hpay j hj h2 h3
      unfold a at h1
      omega

theorem coarse (h : Front D g F) (hg : GirthAtLeast D g)
    (hsize : 480 ≤ g) (hdeg : ∀ x, g ≤ cnt (D x)) (hi : i ≤ g/2+1) :
    i*g ≤ cnt (F i) + i :=
  h.with_allowance hg hsize hdeg (fun j => j) (fun _ _ h' => h')
    (by have := h.first; omega) (fun _ _ _ _ => le_rfl) hi

theorem account (h : Front D g F) (hg : GirthAtLeast D g)
    (hsize : 480 ≤ g) (hdeg : ∀ x, g ≤ cnt (D x))
    (b : ℕ) (hfirst : g ≤ cnt (F 1) + b) (hi : i ≤ g/2+1) :
    i*g ≤ cnt (F i) + b + cnt (fun y => F (i-1) y ∧ CommonExits D g y) / g := by
  let c := fun j => cnt (fun y => F j y ∧ CommonExits D g y)
  let e := fun j => b + c (j-1) / g
  have he : Monotone e := by
    intro j k hj
    have hle : c (j-1) ≤ c (k-1) := cnt_mono fun _ hx =>
      ⟨h.incl (by omega) hx.1,hx.2⟩
    exact Nat.add_le_add_left (Nat.div_le_div_right hle) _
  rw [Nat.add_assoc]
  apply h.with_allowance hg hsize hdeg e he (hfirst.trans (Nat.add_le_add_left (Nat.le_add_right _ _) _)) _ hi
  intro j _ ht hX
  have hh : c (j-1) + cnt (tailSet F j 1) ≤ c j := by
    apply cnt_disjoint_le
    · exact fun _ hy => ⟨h.incl (Nat.sub_le _ _) hy.1,hy.2⟩
    · exact fun y hy => ⟨hy.1,hX y hy⟩
    · exact fun _ hy h' => h'.2 hy.1
  rw [ht] at hh
  have hle : (c (j-1)+g)/g ≤ c j/g := Nat.div_le_div_right hh
  rw [Nat.add_div_right _ (show 0 < g by omega)] at hle
  unfold e
  rw [Nat.add_sub_cancel]
  omega

end Front
end CH
