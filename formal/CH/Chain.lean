module

public import CH.TrimmedCut

/-!
Growing sets that start at a nonempty old set. The zeroth set may have
large mass. Include it in the cost of the last three levels only when
necessary, and never charge it at one of the two larger rates.
-/
@[expose] public section

namespace CH
open Finset
open scoped Classical
variable {V : Type} [Fintype V] {D : V → V → Prop} {g : ℕ} {w : V → ℝ}

structure Chain (D : V → V → Prop) (w : V → ℝ) (S : ℕ → V → Prop) : Prop where
  start : ∃ x, S 0 x
  step : ∀ i x, S i x → S (i+1) x
  advance : ∀ i x y, S i x → D x y → S (i+1) y
  unit : ∀ i x, S i x → 1 ≤ mass w (D x)

namespace Chain
variable {S : ℕ → V → Prop}

theorem nested (h : Chain D w S) {i j : ℕ} (hij : i ≤ j) {x : V} (hx : S i x) : S j x := by
  induction j, hij using Nat.le_induction with
  | base => exact hx
  | succ j _ ih => exact h.step j _ ih

theorem mass_le (h : Chain D w S) (hw : ∀ x, 0 < w x) {i j : ℕ} (hij : i ≤ j) :
    mass w (S i) ≤ mass w (S j) :=
  mass_mono (fun x => (hw x).le) fun _ hx => h.nested hij hx

theorem inside (h : Chain D w S) (hw : ∀ x, 0 < w x) {i : ℕ} {x : V} (hx : S i x) :
    1 ≤ mass w (fun y => S (i+1) y ∧ D x y) :=
  (h.unit i x hx).trans (mass_mono (fun v => (hw v).le)
    fun y e => ⟨h.advance i x y hx e, e⟩)

theorem last (h : Chain D w S) (hw : ∀ x, 0 < w x) {i : ℕ} {x : V} (hx : S i x) :
    1 - (mass w (S (i+1)) - mass w (S i)) ≤ mass w (fun y => S i y ∧ D x y) := by
  have h1 : mass w (fun y => S i y ∨ D x y) ≤ mass w (S (i+1)) := by
    apply mass_mono fun v => (hw v).le
    rintro y (hy | e)
    · exact h.step i y hy
    · exact h.advance i _ y hx e
  linarith only [h.unit i _ hx, h1, mass_add (w := w) (S i) (D x)]

/-- The first step after the initial unit, using just one mark. -/
theorem first_cut (h : Chain D w S) (hg : GirthAtLeast D g) (hw : ∀ v, 0 < w v)
    {K H c δ : ℝ} (vld : Valid g K) (vhalf : Valid ((g+1)/2) H)
    (hk : 1 ≤ K) (hh : 0 ≤ H) (hc : 0 < c) (hd : 0 < δ) (hd1 : δ ≤ 1)
    (hcost : K ≤ (2*K-1)*c) (hdef : δ ≤ 1 - (mass w (S 2) - mass w (S 1))) :
    H ≤ c * mass w (S 1) + mass w (S 1) + (mass w (S 1) - mass w (S 0)) / δ := by
  let B := fun v => S 1 v ∧ ¬ S 0 v
  obtain ⟨z, hz⟩ := h.start
  have hp : ∃ x, S 1 x := ⟨z, h.step 0 _ hz⟩
  have h1 (x : V) (hx : S 1 x) (hb : ¬ B x) :
      1 ≤ mass w (fun y => S 1 y ∧ D x y) :=
    h.inside hw (i := 0) (Classical.byContradiction fun hn => hb ⟨hx, hn⟩)
  have h2 (x : V) (hx : S 1 x) (_ : B x) :
      δ ≤ mass w (fun y => S 1 y ∧ D x y) := hdef.trans (h.last hw hx)
  rw [← mass_diff w _ _ (h.step 0)]
  exact top_cut_inside hg hw _ (S 1) B hp vld vhalf hk hh hc hd hd1 hcost
    (fun _ _ h' _ _ _ => Or.inl h') h1 h2

/-- The trimmed estimate on subsequent steps. Q is the cost of the last
three levels. When j = 2 there is no restriction on the mass of level 0. -/
theorem later_cut (h : Chain D w S) (hg : GirthAtLeast D g) (hw : ∀ v, 0 < w v)
    {j : ℕ} (hj : 2 ≤ j)
    {K H c θ ρ : ℝ} (vld : Valid g K) (vhalf : Valid ((g+1)/2) H)
    (hk : 1 ≤ K) (hh : 0 ≤ H) (hc : 0 < c) (ht : 0 < θ) (ht1 : θ ≤ 1)
    (hr : 0 < ρ) (hcost : K ≤ (2*K-1) * c)
    (hδ : ρ + (mass w (S j)-mass w (S (j-1))) / K ≤
      1 - (mass w (S (j+1))-mass w (S j))) :
    let b := fun i => mass w (S i)
    H ≤ c*b j + (b j-b (j-3)+b 0) + (b j-b (j-2))/θ +
      max 0 (b j-b (j-1)-1+θ)/ρ := by
  let T := fun (k : ℕ) v => S j v ∧ ¬ S (j-k) v
  let Q := fun v => T 3 v ∨ S 0 v
  obtain ⟨z, hz⟩ := h.start
  have hp : ∃ x, S j x ∧ ¬ T 1 x :=
    ⟨z, h.nested (Nat.zero_le _) hz, fun hx => hx.2 (h.nested (Nat.zero_le _) hz)⟩
  have hsub (k : ℕ) (v : V) (hv : T k v) : T (k+1) v :=
    ⟨hv.1, fun he => hv.2 (h.nested (by omega) he)⟩
  have hB (x y : V) (hx : S j x) (_ : S j y) (e : D x y) (hy : T 1 y) :
      T 2 x :=
    ⟨hx, fun hx' => hy.2 (h.nested (by omega) (h.advance _ _ _ hx' e))⟩
  have hA (x y : V) (hx : S j x) (_ : S j y) (e : D x y) (hy : T 2 y) :
      Q x := by
    by_cases hj' : j = 2
    · by_cases hh' : S 0 x
      · exact .inr hh'
      · exact .inl ⟨hx, by simpa [hj'] using hh'⟩
    · exact .inl ⟨hx, fun hx' => hy.2 (h.nested (by omega) (h.advance _ _ _ hx' e))⟩
  have hplain (x : V) (hx : S j x) (hn : ¬ T 1 x) :
      1 ≤ mass w (fun y => S j y ∧ D x y) := by
    have hx' : S (j-1) x := Classical.byContradiction fun hy => hn ⟨hx, hy⟩
    have hi := h.inside hw hx'
    rw [Nat.sub_add_cancel (show 1 ≤ j by omega)] at hi
    exact hi
  have ht' (k : ℕ) : mass w (T k) = mass w (S j)-mass w (S (j-k)) :=
    mass_diff w _ _ fun _ hx => h.nested (Nat.sub_le _ _) hx
  have hδ' : ρ + mass w (T 1) / K ≤ 1 - (mass w (S (j+1))-mass w (S j)) := by
    rw [ht']
    exact hδ
  have hs := trimmed_cut hg hw (S j) Q (T 2) (T 1) hp (fun _ hv => hv.1)
    vld vhalf hk hh hc ht ht1 hr hδ' hcost (hsub 1) (fun x hx => Or.inl (hsub 2 x hx))
    hB hA hplain (fun _ hx _ => h.last hw hx)
  have hq : mass w Q ≤ mass w (S j)-mass w (S (j-3)) + mass w (S 0) := by
    rw [← ht']
    dsimp only [Q]
    linarith only [mass_add (w := w) (T 3) (S 0),
      mass_nonneg (fun v => (hw v).le) (fun v => T 3 v ∧ S 0 v)]
  rw [ht' 2, ht' 1] at hs
  exact hs.trans (add_le_add (add_le_add (add_le_add le_rfl hq) le_rfl) le_rfl)

end Chain
end CH
