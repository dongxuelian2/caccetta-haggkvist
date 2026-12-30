module

public import CH.PairTrim

/-!
An integer form of the two-mark inequality. The last two terms
are budgeted in thousandths, avoiding rounding at small positive counts.
-/
@[expose] public section

namespace CH.Reverse
open Finset
open scoped Classical

variable {V : Type} [Fintype V] {D : V → V → Prop} {g r b t p m z : ℕ}

structure Hyp (D : V → V → Prop) (g r : ℕ) : Prop where
  girth : GirthAtLeast D g
  large : 10000000 ≤ g
  lower : g ≤ r
  upper : 5*r ≤ 6*g
  deg : ∀ x, r ≤ cnt (D x)

theorem Hyp.order (h : Hyp D g r) (R : V → Prop) (hne : ∃ v, R v) :
    ∃ x, R x ∧ (g-25)*rowCnt D R x ≤ cnt R := by
  obtain ⟨x,hx,hs⟩ := valid_25 (g := g) (by have := h.large; omega)
    D (fun _ => 1) h.girth (fun _ => zero_lt_one) R hne
  rw [cnt_real,cnt_real] at hs
  change ((g:ℝ)-25)*(rowCnt D R x:ℝ) ≤ (cnt R:ℝ) at hs
  have h2 : ((g-25:ℕ):ℝ) = (g:ℝ)-25 := by
    rw [Nat.cast_sub (show 25 ≤ g by have := h.large; omega)]
    norm_num
  rw [← h2] at hs
  exact ⟨x,hx,by exact_mod_cast hs⟩

private theorem fee {V : Type} [Fintype V] (P : V → Prop)
    (hr : (0:ℝ) < r) (ht : 0 < t) (hb : 1000*cnt P ≤ m*t) :
    mass (unitWeight r) P / ((t:ℝ)/r) ≤ (m:ℝ)/1000 := by
  have h : (1000:ℝ)*(cnt P:ℝ) ≤ (m:ℝ)*t := by exact_mod_cast hb
  rw [div_le_iff₀ (by positivity : (0:ℝ) < (t:ℝ)/r),cnt_mass,
    div_le_iff₀ hr,mul_assoc,div_mul_cancel₀ _ hr.ne']
  linarith

theorem Hyp.reach_budget (h : Hyp D g r) (P Q M X W : V → Prop)
    (hne : ∃ y, P y) (hb : b ≤ g) (hP : cnt P ≤ b*r)
    (hQ : cnt Q ≤ 15*r) (ht : 0 < t) (hp : 0 < p)
    (hM : 1000*cnt M ≤ m*t) (hW : 1000*cnt W ≤ z*p)
    (hbudget : 500*b+m+z+41000 < 500*g)
    (hXM : ∀ x, X x → M x) (hMQ : ∀ x, M x → Q x)
    (hB : ∀ x y, P x → P y → D x y → X y → M x)
    (hC : ∀ x y, P x → P y → D x y → M y → Q x)
    (hplain : ∀ x, P x → ¬ M x → r ≤ rowCnt D P x)
    (hpen : ∀ x, P x → M x → ¬ X x → t ≤ rowCnt D P x)
    (htop : ∀ x, P x → X x → (∀ y, P y → D x y → X y) →
      p ≤ cnt (fun y => P y ∧ topReach D P W x y)) : False := by
  have hl := h.large
  have hr' := h.lower
  have hG : (480:ℝ) ≤ g := by exact_mod_cast (show 480 ≤ g by omega)
  have hR : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hhalf := half_lower g
  let w : V → ℝ := unitWeight r
  have hw (y : V) : 0 < w y := div_pos zero_lt_one hR
  have hc : (0:ℝ) < 1/2+1/(g:ℝ) := by positivity
  have hc' := linear_cost hG
  have ha := two_marks_reach_inside h.girth (fun y => (hw y).le) P Q M X W hne
    (fun y _ => hw y) (@valid_25 g (by omega)) (@valid_25 ((g+1)/2) (by omega))
    (by linarith) (by linarith) hc
    (show (0:ℝ) < (t:ℝ)/r by positivity) (show (0:ℝ) < (p:ℝ)/r by positivity) hc'
    hXM hMQ hB hC
    (fun x hx hm => by
      have hh := cnt_uniform (g := r) (hplain x hx hm)
      rwa [div_self hR.ne'] at hh)
    (fun x hx hm hu => cnt_uniform (hpen x hx hm hu))
    (fun x hx hu hy => cnt_uniform (htop x hx hu hy))
  have hpm : mass w P ≤ (b:ℝ) := by
    rw [cnt_mass,div_le_iff₀ hR]
    exact_mod_cast hP
  have hqm : mass w Q ≤ 15 := by
    rw [cnt_mass,div_le_iff₀ hR]
    exact_mod_cast hQ
  have hG0 : (0:ℝ) < g := by linarith
  have hmg : mass w P ≤ (g:ℝ) := hpm.trans (by exact_mod_cast hb)
  have hbase : (1/2+1/(g:ℝ))*mass w P ≤ (b:ℝ)/2+1 := by
    have hh := mul_le_mul_of_nonneg_left hmg (show (0:ℝ) ≤ 1/g by positivity)
    rw [div_mul_cancel₀ _ hG0.ne'] at hh
    linarith
  have hbb : (500:ℝ)*b+m+z+41000 < 500*(g:ℝ) := by exact_mod_cast hbudget
  have hm : mass w M / ((t:ℝ)/r) ≤ (m:ℝ)/1000 := fee M hR ht hM
  have hz : mass w W / ((p:ℝ)/r) ≤ (z:ℝ)/1000 := fee W hR hp hW
  linarith only [ha,hhalf,hbase,hqm,hbb,hm,hz]

theorem Hyp.budget (h : Hyp D g r) (P Q M X : V → Prop)
    (hne : ∃ y, P y) (hb : b ≤ g) (hP : cnt P ≤ b*r)
    (hQ : cnt Q ≤ 15*r) (ht : 0 < t) (hp : 0 < p)
    (hM : 1000*cnt M ≤ m*t) (hX : 1000*cnt X ≤ z*p)
    (hbudget : 500*b+m+z+41000 < 500*g)
    (hXM : ∀ x, X x → M x) (hMQ : ∀ x, M x → Q x)
    (hB : ∀ x y, P x → P y → D x y → X y → M x)
    (hC : ∀ x y, P x → P y → D x y → M y → Q x)
    (hplain : ∀ x, P x → ¬ M x → r ≤ rowCnt D P x)
    (hpen : ∀ x, P x → M x → ¬ X x → t ≤ rowCnt D P x)
    (htop : ∀ x, P x → X x → p ≤ rowCnt D P x) : False := by
  apply h.reach_budget P Q M X X hne hb hP hQ ht hp hM hX hbudget
    hXM hMQ hB hC hplain hpen
  intro x hx hu hy
  exact (htop x hx hu).trans (cnt_mono (fun z e => ⟨e.1,hy z e.1 e.2,Or.inl e.2⟩))

end CH.Reverse
