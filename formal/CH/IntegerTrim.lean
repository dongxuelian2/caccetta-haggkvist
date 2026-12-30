module

public import CH.Cardinality

/-!
Trimming by an integral number of vertices. A single vertex sending
enough into the preceding levels can seed the ordering even when the
last level as a whole is a cycle.
-/
@[expose] public section

namespace CH
open Finset
open scoped Classical
variable {V : Type} [Fintype V] {D : V → V → Prop} {g v : ℕ}
  {B C P Q R : V → Prop} {x : V}

noncomputable def rowCnt (D : V → V → Prop) (P : V → Prop) (x : V) :=
  cnt (fun y => P y ∧ D x y)

theorem row_mono (h : ∀ y, P y → Q y) (D : V → V → Prop) (x : V) :
    rowCnt D P x ≤ rowCnt D Q x := cnt_mono fun y hy => ⟨h y hy.1,hy.2⟩

theorem row_cover (h : ∀ y, D x y → P y ∨ Q y) :
    cnt (D x) ≤ rowCnt D P x + cnt Q :=
  cnt_cover fun y e => (h y e).imp_left fun hp => ⟨hp,e⟩

theorem row_bound (h : ∀ y, P y → Q y ∨ R y) (D : V → V → Prop) (x : V) :
    rowCnt D P x ≤ rowCnt D Q x + rowCnt D R x :=
  cnt_cover fun y hy => (h y hy.1).imp (fun hq => ⟨hq,hy.2⟩) (fun hr => ⟨hr,hy.2⟩)

/-- Nonempty subsets below g vertices have a sink. Larger ones here are
too small to have minimum outdegree two or three, respectively. -/
theorem small_row_nat (hg : GirthAtLeast D g) (hsize : 480 ≤ g)
    (hv : v < g) (hB : cnt B ≤ g+v) (hp : 0 < cnt B)
    (hh : v = 0 → cnt B < g) :
    ∃ x, B x ∧ rowCnt D B x ≤ (v+1)/2 := by
  by_cases hc : cnt B < g
  · obtain ⟨y,hy,h⟩ := small_sink hg B (cnt_iff.mp hp) hc
    have h0 : rowCnt D B y = 0 := cnt_empty fun z hz => h z hz.1 hz.2
    exact ⟨y,hy,by omega⟩
  have hv' : 0 < v := Nat.pos_of_ne_zero (fun e => hc (hh e))
  obtain ⟨y,hy,hs⟩ := valid_25 (by omega : 240 ≤ g) D (fun _ => 1)
    hg (fun _ => zero_lt_one) B (cnt_iff.mp hp)
  rw [cnt_real,cnt_real] at hs
  change ((g:ℝ)-25)*(rowCnt D B y:ℝ) ≤ (cnt B:ℝ) at hs
  have h1 : (g-25)*rowCnt D B y ≤ cnt B := by
    have h2 : ((g-25:ℕ):ℝ) = (g:ℝ)-25 := by
      rw [Nat.cast_sub (show 25 ≤ g by omega)]
      norm_num
    rw [← h2] at hs
    exact_mod_cast hs
  refine ⟨y,hy,?_⟩
  by_contra! hbig
  by_cases h : v ≤ 2
  · have h' := Nat.mul_le_mul_left (g-25) (show 2 ≤ rowCnt D B y by omega)
    omega
  · have h' := Nat.mul_le_mul_left (g-25) (show 3 ≤ rowCnt D B y by omega)
    omega

/-- Start with one vertex sending enough into C. Grow a set of any
desired size, keeping at least (v+2)/2 neighbours for each selected row. -/
theorem keep_rows (hg : GirthAtLeast D g) (hsize : 480 ≤ g)
    (hv : v < g) (hB : cnt B ≤ g+v)
    (hrow : ∀ y, B y → v+1 ≤ rowCnt D (fun z => C z ∨ B z) y)
    (hfirst : ∃ y, B y ∧ (v+2)/2 ≤ rowCnt D C y)
    {a : ℕ} (ha : 1 ≤ a) (ha' : a ≤ cnt B) :
    ∃ U : V → Prop, (∀ y, U y → B y) ∧ cnt U = a ∧
      ∀ y, U y → (v+2)/2 ≤ rowCnt D (fun z => C z ∨ U z) y := by
  induction a, ha using Nat.le_induction with
  | base =>
    obtain ⟨y,hy,hr⟩ := hfirst
    refine ⟨fun z => False ∨ z = y, ?_, ?_, ?_⟩
    · rintro z (h|rfl)
      · contradiction
      · exact hy
    · rw [cnt_insert (by simp : ¬False)]
      simp [cnt_empty (P := fun _ : V => False) (by simp)]
    · rintro z (h|rfl)
      · contradiction
      · exact hr.trans (row_mono (fun _ hz => Or.inl hz) D _)
  | succ a h ih =>
    obtain ⟨U,hU,hu,hkeep⟩ := ih (by omega)
    let L := fun z => B z ∧ ¬ U z
    have hl : cnt L + cnt U = cnt B := cnt_sub B U hU
    obtain ⟨y,hy,hr⟩ := small_row_nat (B := L) hg hsize hv
      (by omega) (by omega) (by omega)
    have hm : ∀ z, C z ∨ B z → (C z ∨ U z) ∨ L z := by
      rintro z (hc|hb)
      · exact Or.inl (Or.inl hc)
      · by_cases hh : U z
        · exact Or.inl (Or.inr hh)
        · exact Or.inr ⟨hb,hh⟩
    have hy' : (v+2)/2 ≤ rowCnt D (fun z => C z ∨ U z) y := by
      have hh := row_bound hm D y
      have hh' := hrow y hy.1
      omega
    refine ⟨fun z => U z ∨ z = y, ?_, by rw [cnt_insert hy.2,hu], ?_⟩
    · rintro z (h'|rfl)
      · exact hU z h'
      · exact hy.1
    · intro z hz
      have h0 : (v+2)/2 ≤ rowCnt D (fun t => C t ∨ U t) z :=
        hz.elim (hkeep z) (fun e => e.symm ▸ hy')
      exact h0.trans (row_mono (fun t ht => ht.imp_right (fun u => Or.inl u)) D z)

end CH
