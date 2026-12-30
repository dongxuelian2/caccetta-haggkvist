module

public import CH.Reverse

/-!
A uniform integer bound for a prefix with two exceptional sets.
The available gap u pays for both exceptional sets and their predecessors.
-/
@[expose] public section

namespace CH.Wide
open Finset
open scoped Classical
open Front Reverse

variable {V : Type} [Fintype V] {D R : V → V → Prop} {F : ℕ → V → Prop}
  {m g r d i j k a u b t p : ℕ} {S P Q X : V → Prop}

theorem small_row (hg : GirthAtLeast D g) (hs : 480 ≤ g)
    (hne : ∃ v, S v) : ∃ x, S x ∧ (g-25)*rowCnt D S x ≤ cnt S := by
  obtain ⟨x,hx,he⟩ := valid_25 (g := g) (by omega) D (fun _ => 1) hg
    (fun _ => zero_lt_one) S hne
  rw [cnt_real,cnt_real] at he
  change ((g:ℝ)-25)*(rowCnt D S x:ℝ) ≤ (cnt S:ℝ) at he
  have h2 : ((g-25:ℕ):ℝ) = (g:ℝ)-25 := by
    rw [Nat.cast_sub (show 25 ≤ g by omega)]
    norm_num
  rw [← h2] at he
  exact ⟨x,hx,by exact_mod_cast he⟩

private theorem price (S : V → Prop) (hr : (0:ℝ) < r) (ht : 0 < t)
    (he : 32*cnt S ≤ u*t) :
    mass (unitWeight r) S / ((t:ℝ)/r) ≤ (u:ℝ)/32 := by
  have h : (32:ℝ)*(cnt S:ℝ) ≤ (u:ℝ)*t := by exact_mod_cast he
  rw [div_le_iff₀ (by positivity : (0:ℝ) < (t:ℝ)/r),cnt_mass,
    div_le_iff₀ hr,mul_assoc,div_mul_cancel₀ _ hr.ne']
  linarith

theorem no_cut_or_descend (hg : GirthAtLeast D g) (P Q M X W : V → Prop)
    (hne : ∃ y, P y) (hu : 1024 ≤ u) (hug : u ≤ g)
    (hr : 0 < r) (ht : 0 < t) (hp : 0 < p)
    (hP : 2*cnt P + u*r ≤ 2*(g*r))
    (hQ : 32*cnt Q ≤ u*r) (hM : 32*cnt M ≤ u*t) (hX : 32*cnt W ≤ u*p)
    (hXM : ∀ x, X x → M x) (hMQ : ∀ x, M x → Q x)
    (hB : ∀ x y, P x → P y → D x y → X y → M x)
    (hC : ∀ x y, P x → P y → D x y → M y → Q x)
    (hplain : ∀ x, P x → ¬ M x → r ≤ rowCnt D P x)
    (hpen : ∀ x, P x → M x → ¬ X x → t ≤ rowCnt D P x)
    (htop : ∀ x, P x → X x → (∀ y, P y → D x y → X y) →
       p ≤ rowCnt D (fun y => P y ∧ W y) x) : False := by
  have hG : (480:ℝ) ≤ g := by exact_mod_cast (show 480 ≤ g by omega)
  have hR : (0:ℝ) < r := by exact_mod_cast hr
  have hhalf := half_lower g
  let w : V → ℝ := unitWeight r
  have hw (y : V) : 0 < w y := div_pos zero_lt_one hR
  have hc : (0:ℝ) < 1/2+1/(g:ℝ) := by positivity
  have hc' := linear_cost hG
  have ha := two_marks_reach_inside hg (fun y => (hw y).le) P Q M X W hne
    (fun y _ => hw y) (@valid_25 g (by omega)) (@valid_25 ((g+1)/2) (by omega))
    (by linarith) (by linarith) hc
    (show (0:ℝ) < (t:ℝ)/r by positivity) (show (0:ℝ) < (p:ℝ)/r by positivity) hc'
    hXM hMQ hB hC
    (fun x hx hm => by
      have hh := cnt_uniform (g := r) (hplain x hx hm)
      rwa [div_self hR.ne'] at hh)
    (fun x hx hm hn => cnt_uniform (hpen x hx hm hn))
    (fun x hx hm hstay => by
      apply cnt_uniform
      apply (htop x hx hm hstay).trans
      exact cnt_mono fun _ e => ⟨e.1.1,e.1.2,Or.inl e.2⟩)
  have hpm : mass w P ≤ (g:ℝ)-u/2 := by
    rw [cnt_mass,div_le_iff₀ hR]
    have hh : 2*(cnt P:ℝ)+(u:ℝ)*r ≤ 2*((g:ℝ)*r) := by exact_mod_cast hP
    linarith
  have hqm : mass w Q ≤ (u:ℝ)/32 := by
    have := price Q hR hr hQ
    rwa [div_self hR.ne',div_one] at this
  have hG0 : (0:ℝ) < g := by linarith
  have hmg : mass w P ≤ (g:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) u]
  have hh := mul_le_mul_of_nonneg_left hmg (show (0:ℝ) ≤ 1/g by positivity)
  rw [div_mul_cancel₀ _ hG0.ne'] at hh
  have hm := price M hR ht hM
  have hz := price W hR hp hX
  have hu' : (1024:ℝ) ≤ u := by exact_mod_cast hu
  linarith only [ha,hhalf,hpm,hh,hqm,hm,hz,hu']

theorem no_cut (hg : GirthAtLeast D g) (P Q M X : V → Prop)
    (hne : ∃ y, P y) (hu : 1024 ≤ u) (hug : u ≤ g)
    (hr : 0 < r) (ht : 0 < t) (hp : 0 < p)
    (hP : 2*cnt P + u*r ≤ 2*(g*r))
    (hQ : 32*cnt Q ≤ u*r) (hM : 32*cnt M ≤ u*t) (hX : 32*cnt X ≤ u*p)
    (hXM : ∀ x, X x → M x) (hMQ : ∀ x, M x → Q x)
    (hB : ∀ x y, P x → P y → D x y → X y → M x)
    (hC : ∀ x y, P x → P y → D x y → M y → Q x)
    (hplain : ∀ x, P x → ¬ M x → r ≤ rowCnt D P x)
    (hpen : ∀ x, P x → M x → ¬ X x → t ≤ rowCnt D P x)
    (htop : ∀ x, P x → X x → p ≤ rowCnt D P x) : False := by
  apply no_cut_or_descend hg P Q M X X hne hu hug hr ht hp hP hQ hM hX hXM hMQ hB hC
    hplain hpen
  intro x hx hm hstay
  exact (htop x hx hm).trans
    (cnt_mono fun y e => ⟨⟨e.1,hstay y e.1 e.2⟩,e.2⟩)

theorem top_cost (hg : GirthAtLeast D g) (P Q M : V → Prop)
    (hne : ∃ y, P y) (hu : 1024 ≤ u) (hug : u ≤ g)
    (hr : 0 < r) (ht : t ≤ 2*r)
    (hP : 2*cnt P + u*r ≤ 2*(g*r))
    (hMQ : ∀ x, M x → Q x)
    (hC : ∀ x y, P x → P y → D x y → M y → Q x)
    (hplain : ∀ x, P x → ¬ M x → r ≤ rowCnt D P x)
    (hpen : ∀ x, P x → M x → t ≤ rowCnt D P x) :
    u*t ≤ 64*cnt Q := by
  by_contra! he
  have hh := Nat.mul_le_mul_left u ht
  rw [mul_left_comm u 2] at hh
  have ht' : 0 < t := by
    by_contra! h
    rw [show t = 0 by omega, Nat.mul_zero] at he
    omega
  exact no_cut hg P Q M (fun _ => False) hne hu hug hr ht' (show 0 < 1 by decide) hP
    (by omega) (by have := cnt_mono hMQ; omega) (by simp [cnt]) (by simp) hMQ
    (by simp) hC hplain (fun x hx hm _ => hpen x hx hm) (by simp)

end CH.Wide
