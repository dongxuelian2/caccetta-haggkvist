module

public import CH.Layers
public import CH.Preliminary

/-!
A useful three-level instance of the compression bound. B is an exceptional
top set with a smaller outgoing row threshold. A contains the outside
vertices that can send to B. The estimates deliberately overcount A and B.
-/

@[expose] public section

namespace CH
open Finset
open scoped Classical
variable {V : Type} [Fintype V] {D : V → V → Prop} {g : ℕ} {w : V → ℝ}

theorem top_cut [Nonempty V] (hg : GirthAtLeast D g) (hw : ∀ v, 0 < w v)
    (A B : V → Prop) {K H c δ : ℝ}
    (vld : Valid g K) (vhalf : Valid ((g+1)/2) H)
    (hk : 1 ≤ K) (hh : 0 ≤ H) (hc : 0 < c) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (hcost : K ≤ (2*K-1) * c)
    (hadv : ∀ x y, D x y → B y → A x ∨ B x)
    (hplain : ∀ x, ¬ B x → 1 ≤ mass w (D x))
    (htop : ∀ x, B x → δ ≤ mass w (D x)) :
    H ≤ c * (∑ v, w v) + mass w A + mass w B / δ := by
  let p : V → ℕ := fun v => if B v then 1 else 0
  let light := fun v => ¬ (A v ∨ B v)
  let m := fun v => c * w v + (if A v then w v else 0) + (if B v then w v else 0) / δ
  have he (v : V) : 0 ≤ (if A v then w v else 0) := by
    split <;> first | exact (hw v).le | exact le_rfl
  have ht (v : V) : 0 ≤ (if B v then w v else 0) / δ := by
    apply div_nonneg _ hd.le
    split <;> first | exact (hw v).le | exact le_rfl
  have hm (v : V) : 0 < m v :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos hc (hw v)) (he v)) (ht v)
  have hm₁ (v : V) : c * w v ≤ m v := by
    unfold m
    linarith only [he v, ht v]
  have hmb (v : V) (h : B v) : w v ≤ δ * m v := by
    rw [mul_comm, ← div_le_iff₀ hd]
    dsimp only [m]
    rw [ite_eq_left h]
    linarith only [he v, mul_pos hc (hw v)]
  have hs : (∑ v, m v) = c * (∑ v, w v) + mass w A + mass w B / δ := by
    simp only [m, mass, sum_add_distrib, mul_sum, div_eq_mul_inv, sum_mul]
  rw [← hs]
  apply compression hg hk hh vld vhalf w m hw hm p light
  · intro v
    calc
      _ ≤ (2*K-1) * c * w v := mul_le_mul_of_nonneg_right hcost (hw v).le
      _ = (2*K-1) * (c * w v) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hm₁ v) (by linarith)
  · intro v hv
    rcases not_not.mp hv with ha | hb
    · dsimp only [m]
      rw [ite_eq_left ha]
      linarith only [mul_pos hc (hw v), ht v]
    · exact (hmb v hb).trans (mul_le_of_le_one_left (hm v).le hd1)
  · intro x y _
    simp only [p]
    split <;> omega
  · intro x y z _ hyz hl
    have hn : ¬ B z := fun hz => hl (hadv _ _ hyz hz)
    simp [p, hn]
  · exact fun y h => hplain _ (fun e => h (.inr e))
  · intro y hy
    by_cases h : B y
    · right
      apply direct_rescale hd (htop y h)
      intro z e
      apply hmb
      by_contra hn
      simpa [p, h, hn] using hy z e
    · exact .inl (hplain _ h)

theorem top_cut_inside (hg : GirthAtLeast D g) (hw : ∀ v, 0 < w v)
    (P A B : V → Prop) (hp : ∃ x, P x) {K H c δ : ℝ}
    (vld : Valid g K) (vhalf : Valid ((g+1)/2) H)
    (hk : 1 ≤ K) (hh : 0 ≤ H) (hc : 0 < c) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (hcost : K ≤ (2*K-1) * c)
    (hadv : ∀ x y, P x → P y → D x y → B y → A x ∨ B x)
    (hplain : ∀ x, P x → ¬ B x → 1 ≤ mass w (fun y => P y ∧ D x y))
    (htop : ∀ x, P x → B x → δ ≤ mass w (fun y => P y ∧ D x y)) :
    H ≤ c * mass w P + mass w A + mass w B / δ := by
  let _ : Nonempty (Subtype P) := nonempty_subtype.mpr hp
  have hplain' (x : Subtype P) (h : ¬ B x) :
      1 ≤ mass (fun v : Subtype P => w v.val) (fun y => D x y) := by
    rw [mass_restrict w P (D x)]
    exact hplain x x.property h
  have htop' (x : Subtype P) (h : B x) :
      δ ≤ mass (fun v : Subtype P => w v.val) (fun y => D x y) := by
    rw [mass_restrict w P (D x)]
    exact htop x x.property h
  have h := top_cut (hg.induced P) (fun x => hw x.val) (fun x => A x.val)
    (fun x => B x.val) vld vhalf hk hh hc hd hd1 hcost
    (fun x y => hadv _ _ x.property y.property) hplain' htop'
  rw [← mass_subtype w P, mass_restrict w P A, mass_restrict w P B] at h
  exact h.trans (add_le_add (add_le_add le_rfl (mass_mono (fun v => (hw v).le)
    fun _ h => h.2)) (div_le_div_of_nonneg_right (mass_mono (fun v => (hw v).le)
    fun _ h => h.2) hd.le))

end CH
