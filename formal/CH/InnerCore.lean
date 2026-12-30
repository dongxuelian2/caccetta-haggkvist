module

public import CH.Little

/-!
If there are too few low rows then a high row is accessible from a
vertex with arbitrarily long incoming walks in the compressed graph.
-/
@[expose] public section

namespace CH.Wide
open Finset
open scoped Classical
open Front Reverse

variable {V : Type} [Fintype V] {D R : V → V → Prop} {F : ℕ → V → Prop}
  {m g r d i j k a u b t p : ℕ} {S P Q X : V → Prop}
variable {B C Z : V → Prop}

theorem inside_order (hg : GirthAtLeast D g) (hl : 480 ≤ g)
    (hd : 0 < d) (hdg : d < g) (hne : ∃ x, S x)
    (hrow : ∀ x, S x → d ≤ rowCnt D S x) : (g-1)*d < cnt S := by
  let : Nonempty (Subtype S) := nonempty_subtype.mpr hne
  have hc : cnt S = Fintype.card (Subtype S) := by
    have h := mass_subtype (fun _ => 1) S
    rw [cnt_real,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
    exact_mod_cast h
  rw [hc]
  apply exact_order_lt (hg.induced S) hl hd hdg
  intro x
  have h := mass_restrict (fun _ => 1) S (D x.val)
  change mass (fun _ : Subtype S => (1:ℝ)) (fun y => D x.val y.val) = _ at h
  rw [cnt_real,cnt_real] at h
  have he : cnt (fun y : Subtype S => D x.val y.val) = rowCnt D S x.val := by
    exact_mod_cast h
  exact (hrow x.val x.property).trans_eq he.symm

theorem closed_core (R : V → V → Prop) (B : V → Prop)
    (hne : ∃ x, B x) (hrow : ∀ x, B x → ∃ y, R x y)
    (hstep : ∀ x y, B x → R x y → B y) :
    ∃ C : V → Prop, (∃ x, C x) ∧ (∀ x, C x → B x) ∧ (∀ x y, C x → R x y → C y) ∧
      (∀ x, C x → ∃ y, C y ∧ R y x) := by
  suffices ∀ a : ℕ, cnt B = a →
      ∃ C : V → Prop, (∃ x, C x) ∧ (∀ x, C x → B x) ∧ (∀ x y, C x → R x y → C y) ∧
      (∀ x, C x → ∃ y, C y ∧ R y x) from this _ rfl
  intro a
  induction a using Nat.strong_induction_on generalizing B with
  | ind a ih =>
    intro he
    by_cases hb : ∀ x, B x → ∃ y, B y ∧ R y x
    · exact ⟨B,hne,fun _ h => h,hstep,hb⟩
    push Not at hb
    obtain ⟨x,hx,hb⟩ := hb
    let T := fun y => B y ∧ y ≠ x
    have ht (y z) (hy : B y) (e : R y z) : T z :=
      ⟨hstep y z hy e,fun eq => hb y hy (eq ▸ e)⟩
    have hlt : cnt T < a := by
      rw [← he]
      exact cnt_strict (fun _ h => h.1) hx fun h => h.2 rfl
    obtain ⟨C,hC,hs,hc,hp⟩ := ih _ hlt T ((hrow x hx).imp fun y e => ht x y hx e)
      (fun y h => hrow y h.1) (fun y z h => ht y z h.1) rfl
    exact ⟨C,hC,fun y hy => (hs y hy).1,hc,hp⟩

theorem Little.outlet (h : Little D S m g r d) (u : Thin D R S B Z m d)
    (hs : cnt (low D S m) ≤ (g-1)*d) :
    ∃ (C : V → Prop) (x y : V), (∀ z, C z → B z) ∧ (∀ z, C z → ∃ w, C w ∧ R w z) ∧
      C x ∧ S y ∧ ¬low D S m y ∧ Near D 1 x y := by
  obtain ⟨C,hC,hb,hc,hp⟩ := closed_core R B (h.ne_low.imp u.contains)
    (fun x hx => cnt_iff.mp (h.pos.trans_le (u.rows x hx))) (fun x y _ => u.step x y)
  by_contra! hn
  have hl (x) (hx : C x) : low D S m x := by
    by_contra hh
    exact hn C x x hb hp hx (u.sub x (hb x hx)) hh (Near.self ..)
  have hh (x) (hx : C x) : d ≤ rowCnt D C x := by
    apply (h.minDeg x (u.sub x (hb x hx))).trans
    apply cnt_mono
    rintro y ⟨hy,e⟩
    have hyl : low D S m y := by
      by_contra hb'
      exact hn C x y hb hp hx hy hb' ⟨1,le_rfl,.step e (.nil _)⟩
    exact ⟨hc x y hx (u.keep x y (hb x hx) (u.contains y hyl) e), e⟩
  have := h.toScale.large
  have := h.toScale.base
  have := h.upper_d
  exact (not_lt_of_ge ((cnt_mono hl).trans hs))
    (inside_order h.girth (by omega) h.pos (by omega) hC hh)

theorem Little.many_low (h : Little D S m g r d) {x : V}
    (hx : S x) (hh : ¬low D S m x) :
    m^19 ≤ cnt (fun y => low D S m y ∧ Near D (10*m^14) x y) := by
  by_contra! hbad
  let A := fun y => low D S m y ∧ Near D (10*m^14) x y
  let H := fun i y => S y ∧ ¬low D S m y ∧ Near D i x y
  have hle (i) : cnt (H i) ≤ 2*r := (cnt_mono fun _ e => e.1).trans h.size
  have hb (i : ℕ) (hi : i ≤ 10*m^14) :
      i*(m^19-10*m) ≤ cnt (H i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨v,hv,hs⟩ := h.toScale.tiny_row h.girth
        ⟨x,hx,hh,Near.self ..⟩ (hle i)
      have he : 2*m^19 < rowCnt D S v := lt_of_not_ge (fun e => hv.2.1 ⟨hv.1,e⟩)
      have hsub (y) (hy : H i y) : H (i+1) y := ⟨hy.1,hy.2.1,hy.2.2.mono (by omega)⟩
      have hs' := cnt_sub _ _ hsub
      have hx' : rowCnt D S v ≤ cnt A + (rowCnt D (H i) v + cnt
          (fun z => H (i+1) z ∧ ¬ H i z)) := by
        apply le_trans _ (Nat.add_le_add_left (cnt_or_le _ _) _)
        apply cnt_cover
        rintro y ⟨hy,e⟩
        have hw := hv.2.2.step e
        by_cases hyl : low D S m y
        · exact Or.inl ⟨hyl,hw.mono hi⟩
        by_cases hin : H i y
        · exact Or.inr (Or.inl ⟨hin,e⟩)
        exact Or.inr (Or.inr ⟨⟨hy,hyl,hw⟩,hin⟩)
      have := ih (by omega)
      rw [Nat.succ_mul]
      have := h.toScale.jump 19 (by decide)
      change cnt A < m^19 at hbad
      omega
  have hr := h.upper
  have hm := h.toScale.mp
  -- Use a factor close to one to keep the comparison strict.
  have hm' := (hb _ le_rfl).trans (hle _)
  have hz : 9*m^33 ≤ 10*m^14*(m^19-10*m) :=
    calc
      _ = m^14*(9*m^19) := by ring
      _ ≤ m^14*(10*(m^19-10*m)) :=
        Nat.mul_le_mul_left _ (by have := h.toScale.jump 19 (by decide); omega)
      _ = _ := by ring
  have := pow_pos hm 33
  omega

end CH.Wide
