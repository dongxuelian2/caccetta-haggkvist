module

public import CH.IntegerCut

/-!
A trimming order with a small set reachable within two steps.
Whenever we pay for a parent, pair it with a distinct child.
-/
@[expose] public section

namespace CH.Reverse
open Finset
open scoped Classical

variable {V : Type} [Fintype V] {D : V → V → Prop} {P U X : V → Prop}
  {x : V} {a t d : ℕ}

def Covered (D : V → V → Prop) (P U : V → Prop) :=
  ∃ W L : V → Prop,
    (∀ y, W y → U y) ∧ (∀ y, L y → U y) ∧
    (∀ y, W y → ¬ L y) ∧ cnt W = cnt L ∧
    (∀ y, L y → ∃ z, W z ∧ D y z) ∧
    ∀ y, U y → (∃ z, P z ∧ D y z) ∨ ∃ z, topReach D U W y z

theorem Covered.add (h : Covered D P U) (hx : ¬ U x)
    (he : ∃ y, (P y ∨ U y) ∧ D x y) :
    Covered D P (fun v => U v ∨ v = x) := by
  obtain ⟨W,L,hw,hl,hd,hc,hlink,hpath⟩ := h
  have lift (Z : V → Prop) (hz : ∀ y, W y → Z y) (y : V) (hy : U y) :
      (∃ z, P z ∧ D y z) ∨ ∃ z, topReach D (fun v => U v ∨ v = x) Z y z := by
    rcases hpath y hy with hh|⟨z,hwz,e|⟨u,hu,e,f⟩⟩
    · exact Or.inl hh
    · exact Or.inr ⟨z,hz z hwz,Or.inl e⟩
    · exact Or.inr ⟨z,hz z hwz,Or.inr ⟨u,Or.inl hu,e,f⟩⟩
  by_cases hit : (∃ z, P z ∧ D x z) ∨ ∃ z, topReach D U W x z
  · refine ⟨W,L,fun y hy => Or.inl (hw y hy),fun y hy => Or.inl (hl y hy),
      hd,hc,hlink,?_⟩
    rintro y (hy|rfl)
    · exact lift W (fun _ h' => h') y hy
    rcases hit with hh|⟨z,hwz,e|⟨u,hu,e,f⟩⟩
    · exact Or.inl hh
    · exact Or.inr ⟨z,hwz,Or.inl e⟩
    · exact Or.inr ⟨z,hwz,Or.inr ⟨u,Or.inl hu,e,f⟩⟩
  obtain ⟨y,hy,e⟩ := he
  have huy := hy.resolve_left fun hp => hit (Or.inl ⟨y,hp,e⟩)
  have hnw : ¬ W y := fun h' => hit (Or.inr ⟨y,h',Or.inl e⟩)
  have hnl : ¬ L y := by
    intro h'
    obtain ⟨z,hz,f⟩ := hlink y h'
    exact hit (Or.inr ⟨z,hz,Or.inr ⟨y,huy,e,f⟩⟩)
  have hnx : ¬ L x := fun h' => hx (hl x h')
  refine ⟨fun v => W v ∨ v = y,fun v => L v ∨ v = x,?_,?_,?_,?_,?_,?_⟩
  · rintro v (hv|rfl)
    · exact Or.inl (hw v hv)
    · exact Or.inl huy
  · exact fun v hv => hv.imp_left (hl v)
  · rintro v (hv|rfl) (ht|rfl)
    · exact hd v hv ht
    · exact hx (hw _ hv)
    · exact hnl ht
    · exact hx huy
  · rw [cnt_insert hnw,cnt_insert hnx,hc]
  · rintro z (hz|rfl)
    · obtain ⟨v,hv,f⟩ := hlink z hz
      exact ⟨v,Or.inl hv,f⟩
    · exact ⟨y,Or.inr rfl,e⟩
  · rintro z (hz|rfl)
    · exact lift _ (fun _ h' => Or.inl h') z hz
    · exact Or.inr ⟨y,Or.inr rfl,Or.inl e⟩

/-- Peel an arbitrary number of rows with loss at most d. In the retained
part each vertex with no direct exit can hit a small set in at most two steps. -/
theorem retain (ht : 0 < t) (ha : a ≤ cnt X)
    (hsmall : ∀ B : V → Prop, (∀ x, B x → X x) → 0 < cnt B →
      ∃ x, B x ∧ rowCnt D B x ≤ d)
    (hrow : ∀ x, X x → t+d ≤ rowCnt D (fun v => P v ∨ X v) x) :
    ∃ U : V → Prop, (∀ x, U x → X x) ∧ cnt U = a ∧ Covered D P U ∧
      ∀ x, U x → t ≤ rowCnt D (fun v => P v ∨ U v) x := by
  induction a with
  | zero =>
    exact ⟨fun _ => False,by simp,cnt_empty (by simp),
      ⟨fun _ => False,fun _ => False,by simp⟩,by simp⟩
  | succ a ih =>
    obtain ⟨U,hu,hc,hp,hk⟩ := ih (by omega)
    let B := fun z => X z ∧ ¬ U z
    have hB : cnt B + cnt U = cnt X := cnt_sub X U hu
    obtain ⟨x,hx,hl⟩ := hsmall B (fun _ h => h.1) (by omega)
    have hf : t ≤ rowCnt D (fun v => P v ∨ U v) x := by
      have hinc : ∀ v, P v ∨ X v → (P v ∨ U v) ∨ B v := by
        rintro v (hv|hv)
        · exact Or.inl (Or.inl hv)
        by_cases hz : U v
        · exact Or.inl (Or.inr hz)
        · exact Or.inr ⟨hv,hz⟩
      have := row_bound hinc D x
      have := hrow x hx.1
      omega
    have he := cnt_iff.mp (ht.trans_le hf)
    refine ⟨fun v => U v ∨ v = x,?_,by rw [cnt_insert hx.2,hc],hp.add hx.2 he,?_⟩
    · rintro z (hz|rfl)
      · exact hu z hz
      · exact hx.1
    intro z hz
    have hb : t ≤ rowCnt D (fun v => P v ∨ U v) z :=
      hz.elim (hk z) (fun e => e.symm ▸ hf)
    exact hb.trans (row_mono (fun _ hv => hv.imp_right (fun h => Or.inl h)) D z)

end CH.Reverse
