module

public import CH.Reweight

/-!
Count the endpoints inside the old prefix by applying the weighted bound
to its induced graph, and count exterior endpoints by growing a chain.
These estimates allow all original walks when counting endpoints.
-/
@[expose] public section

namespace CH
open Finset
open scoped Classical
variable {V : Type} [Fintype V] {D : V → V → Prop} {g : ℕ} {w : V → ℝ}

theorem mass_scale (w : V → ℝ) (c : ℝ) (P : V → Prop) :
    mass (fun x => w x * c) P = mass w P * c := by
  unfold mass
  rw [sum_mul]
  apply sum_congr rfl
  intro x _
  by_cases h : P x <;> simp [h]

theorem interior (hg : GirthAtLeast D g) (hsize : 480 ≤ g) (hw : ∀ v, 0 < w v)
    {F : V → Prop} {y : V} (hy : F y)
    (hrow : ∀ x, F x → 1/(2*(g:ℝ)) ≤ mass w (fun v => F v ∧ D x v))
    (i : ℕ) (hi : i ≤ g/2) :
    (i:ℝ)*(1-loss g)/(2*(g:ℝ)) ≤ mass w (fun v => F v ∧ Short D i y v) := by
  let G : Subtype F → Subtype F → Prop := fun x v => D x.val v.val
  let a := fun v : Subtype F => w v.val
  let k := 2*(g:ℝ)
  have hk : 0 < k := by
    have h : 480 ≤ (g:ℝ) := by exact_mod_cast hsize
    unfold k
    linarith
  have hrow' (x : Subtype F) : 1 ≤ mass (fun v => a v*k) (G x) := by
    rw [mass_scale]
    change 1 ≤ mass (fun v : Subtype F => w v.val) (fun v => D x.val v.val) * k
    rw [mass_restrict w F (D x.val), ← div_le_iff₀ hk]
    exact hrow _ x.property
  let z : Subtype F := ⟨y,hy⟩
  have h := sharp_growth (hg.induced F) hsize
    (fun v => mul_pos (hw v.val) hk) hrow' z i hi
  change _ ≤ mass (fun v => a v*k) (Short G i z) at h
  rw [mass_scale] at h
  have h1 : mass a (Short G i z) ≤ mass a (fun v => Short D i y v.val) := by
    apply mass_mono (w := a) fun v => (hw v.val).le
    rintro v ⟨n,hn,hni,hwalk⟩
    exact ⟨n,hn,hni,hwalk.map Subtype.val (fun _ _ e => e)⟩
  rw [← mass_restrict w F (Short D i y)]
  exact ((div_le_iff₀ hk).mpr h).trans h1

theorem exterior (hg : GirthAtLeast D g) (hsize : 480 ≤ g) (hw : ∀ v, 0 < w v)
    (hdeg : ∀ v, 1 ≤ mass w (D v))
    {F : V → Prop} (hp : mass w F ≤ (g:ℝ)/35) {y : V} (hy : F y)
    (h1 : 15/16 ≤ mass w (fun v => D y v ∧ ¬ F v))
    (h2 : mass w (fun v => D y v ∧ ¬ F v) ≤ 1)
    (hlost : ∀ x, F x → mass w (fun v => D x v ∧ ¬ near D F y 1 v) ≤ 1/16)
    (i : ℕ) (hi : i ≤ g/2) (hi1 : 1 ≤ i) :
    (i:ℝ)*(1-outerLoss g) - 8/(g:ℝ) - 1/15 ≤
      mass w (fun v => Short D i y v ∧ ¬ F v) := by
  let S := near D F y
  let a := boost w (S 1)
  have ha := fun v => (hw v).trans_le (boost_ge hw (S 1) v)
  have h := near_chain hw hdeg hy hlost
  have hzero : mass a (S 0) = mass w F * (16/15) := by
    rw [mass_near_zero D a F y]
    exact boost_sub w fun v hv => Or.inl hv
  have hfirst : mass a (S 1) = mass w (S 1)*(16/15) := boost_sub w fun _ hv => hv
  have hfirst' : mass w (S 1) = mass w F + mass w (fun v => D y v ∧ ¬ F v) :=
    mass_near_one D w F y
  have hp' : mass a (S 0) ≤ (g:ℝ)/32 := by
    rw [hzero]
    linarith only [hp, Nat.cast_nonneg (α := ℝ) g]
  have hb : mass a (S 0)+1 ≤ mass a (S 1) := by
    rw [hzero, hfirst, hfirst']
    linarith only [h1]
  have hlast : mass a (S i) = mass w (S i) + mass w (S 1)*(1/15) :=
    boost_sup w fun _ hx => h.nested hi1 hx
  have hlast' : mass w (S i) = mass w F + mass w (fun v => Short D i y v ∧ ¬ F v) :=
    mass_union_diff w F (Short D i y)
  have hh := h.growth (restrict_girth hg F y) hsize ha hp' hb i hi
  change mass a (S 0) + _ - _ ≤ mass a (S i) at hh
  rw [hzero, hlast, hlast', hfirst'] at hh
  linarith only [hh, h2]

end CH
