module

public import CH.WideCut

/-!
Shortcuts ending at a specified set of vertices. A walk no longer than
the directed girth uses each such target at most once.
-/
@[expose] public section

namespace CH.Wide
open Finset
open scoped Classical
open Front Reverse

variable {V : Type} [Fintype V] {D R : V → V → Prop} {F : ℕ → V → Prop}
  {m g r d i j k a u b t p : ℕ} {S P Q X : V → Prop}
variable {Z : V → Prop} {x y : V}

def Jump (D R : V → V → Prop) (Z : V → Prop) : Prop :=
  ∀ x y, R x y → D x y ∨ (Z y ∧ ∃ w, D x w ∧ D w y)

theorem Jump.lift_walk (h : Jump D R Z) (hn : GirthAtLeast R k)
    (w : Walk R k x y) : ∃ l, k ≤ l ∧ l ≤ k + cnt Z ∧ Walk D l x y := by
  obtain ⟨v,hx,hy,e⟩ := w.vertices
  let U := fun i z => Z z ∧ ∃ j, j < i ∧ v (j+1) = z
  have aux (i : ℕ) (hi : i ≤ k) :
      ∃ l, i ≤ l ∧ l ≤ i + cnt (U i) ∧ Walk D l (v 0) (v i) := by
    induction i with
    | zero => exact ⟨0, le_rfl, Nat.zero_le _, .nil _⟩
    | succ i ih =>
      obtain ⟨l,hl,hl',hw⟩ := ih (by omega)
      have hs (z) (hz : U i z) : U (i+1) z := by
        obtain ⟨hz,j,hj,h⟩ := hz
        exact ⟨hz,j,by omega,h⟩
      rcases h _ _ (e i hi) with hd|⟨hz,a,ha,hb⟩
      · exact ⟨l+1,by omega,by have := cnt_mono hs; omega,hw.append (.step hd (.nil _))⟩
      have hnot : ¬ U i (v (i+1)) := by
        rintro ⟨_,j,hj,he⟩
        have hh := segment e (j+1) (i-j) (by omega)
        rw [show j+1+(i-j) = i+1 by omega,he] at hh
        exact hn (i-j) (by omega) (by omega) _ hh
      have hc := cnt_strict hs (x := v (i+1)) ⟨hz,i,by omega,rfl⟩ hnot
      exact ⟨l+2,by omega,by omega,hw.append (.step ha (.step hb (.nil _)))⟩
  obtain ⟨l,hl,hl',hw⟩ := aux k le_rfl
  rw [hx,hy] at hw
  exact ⟨l,hl,hl'.trans (Nat.add_le_add_left (cnt_mono fun _ e => e.1) _),hw⟩

theorem Jump.girth (h : Jump D R Z) (hg : GirthAtLeast D g) :
    GirthAtLeast R (g-cnt Z) := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk' x w
    have hp : GirthAtLeast R k := fun l hl hlk => ih l hlk hl (by omega)
    obtain ⟨l,hl,hl',hw⟩ := h.lift_walk hp w
    exact hg l (by omega) (by omega) _ hw

theorem Jump.near (h : Jump D R Z) (hg : GirthAtLeast D g)
    (hr : Near R i x y) (hi : i + cnt Z ≤ g) : Near D (i + cnt Z) x y := by
  obtain ⟨k,hk,w⟩ := hr
  have hp : GirthAtLeast R k := fun l hl hlk => h.girth hg l hl (by omega)
  obtain ⟨l,hl,hl',hw⟩ := h.lift_walk hp w
  exact ⟨l,by omega,hw⟩

omit [Fintype V] in
theorem near_short (h : Near D i x y) (hn : x ≠ y) : Short D i x y := by
  obtain ⟨k,hk,w⟩ := h
  cases k with
  | zero => cases w; exact (hn rfl).elim
  | succ k => exact ⟨_,by omega,hk,w⟩

omit [Fintype V] in
theorem sub_girth (hg : GirthAtLeast D g) (he : ∀ x y, R x y → D x y) :
    GirthAtLeast R g :=
  fun k hk hi v w => hg k hk hi v (w.map id he)

end CH.Wide
