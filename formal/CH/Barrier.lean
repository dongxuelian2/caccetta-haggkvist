module

public import CH.FirstTwo

/-!
The cut for a failed reverse step. A last-level vertex sending
back into the exposed top occupies the next exceptional shell.
-/
@[expose] public section

namespace CH.Reverse
open Finset
open scoped Classical

open Front
variable {V : Type} [Fintype V] {D : V → V → Prop} {F : ℕ → V → Prop}
  {g r i j b e u v : ℕ} {A : V → Prop}

local notation "U" => up D F j A
local notation "B" => layer F (j-1)
local notation "T" => layer F j
local notation "C" => clash D F j A i
local notation "R" => fun y => layer F j y ∧ ¬A y

def remain (D : V → V → Prop) (F : ℕ → V → Prop) (j : ℕ)
    (A : V → Prop) (i : ℕ) (x : V) :=
  F (j-1) x ∧ ¬ up D F j A i x ∧ ¬ clash D F j A i x

local notation "P" => remain D F j A i
local notation "X" => fun x => remain D F j A i x ∧ up D F j A (i+1) x

theorem remains_ne (f : Front D 2 F) (hj : i+3 ≤ j) (ha : ∀ x, A x → T x) :
    ∃ x, P x := by
  obtain ⟨x,hx⟩ := nonempty f (show 1 ≤ j-1-(i+1) by omega)
  have hn : ¬ U (i+1) x := fun he => (up_tail f ha he).2 hx
  exact ⟨x,f.incl (Nat.sub_le _ _) hx,fun he => hn (up_step he),fun he => hn he.2.1⟩

theorem retained_le {k : ℕ} (hi : i ≤ k) :
    cnt (fun x => P x ∧ U k x) + cnt (U i) ≤ cnt (U k) :=
  cnt_disjoint_le (fun _ hx => hx.2) (fun _ hx => up_mono hi hx)
    (fun _ hx => hx.1.2.1)

theorem Site.barrier (s : Site F g r j) (h : Hyp D g r) (f : Front D 2 F)
    (ha : ∀ x, A x → T x) (hi : 2 ≤ i) (hj : i+3 ≤ j)
    (room : Room g b e u v)
    (hP : cnt (F (j-1)) ≤ b*r + cnt (U i))
    (hX : cnt (U (i+1)) ≤ cnt (U i) + r+v+e)
    (hM : cnt (U (i+2)) ≤ cnt (U i) + 6*r)
    (hQ : cnt (U (i+3)) ≤ cnt (U i) + 10*r)
    (hc : cnt C ≤ u) (hd : cnt C + cnt R + 4000 ≤ r)
    (hu : cnt C + cnt R ≤ u ∨ cnt (clash D F j A (i+1)) = 0)
    (ht : cnt (shell D F j A (i-1)) + cnt C + v+2 ≤ r) : False := by
  let M := fun x => P x ∧ (U (i+2) x ∨ B x)
  let Q := fun x => P x ∧ (U (i+3) x ∨ tailSet F (j-1) 2 x)
  have hr := h.lower
  have hl := h.large
  have hp : cnt P + cnt (U i) ≤ cnt (F (j-1)) :=
    cnt_disjoint_le (fun _ hx => hx.1) (fun _ hx => up_sub hx) (fun _ hx => hx.2.1)
  have hm : cnt M ≤ cnt (fun x => P x ∧ U (i+2) x) + cnt B :=
    cnt_cover fun _ hx => hx.2.imp_left fun hy => ⟨hx.1,hy⟩
  have hq : cnt Q ≤ cnt (fun x => P x ∧ U (i+3) x) + cnt (tailSet F (j-1) 2) :=
    cnt_cover fun _ hx => hx.2.imp_left fun hy => ⟨hx.1,hy⟩
  have hkeep (x y) (hx : P x) (hy : F (j-1) y) (e' : D x y)
      (hn : ¬ U (i+1) x) : P y ∨ C y := by
    by_cases h' : C y
    · exact Or.inr h'
    exact Or.inl ⟨hy,fun hh => hn (up_prev hx.1 e' hh),h'⟩
  have hearly (x y) (hx : P x) (hn : ¬B x) (edge : D x y) : F (j-1) y :=
    f.prior (j := j-1) (k := 0) ((Front.cover F (j-1) 1 hx.1).resolve_right hn) edge
  apply h.cut P Q M X room (remains_ne f hj ha) (by omega)
  · have := retained_le (D := D) (F := F) (j := j) (A := A) (i := i) (k := i+3) (by omega)
    have ht' := s.prev_bound f 2
    unfold slack at ht'
    omega
  · have := retained_le (D := D) (F := F) (j := j) (A := A) (i := i) (k := i+2) (by omega)
    have := s.prev
    omega
  · have := retained_le (D := D) (F := F) (j := j) (A := A) (i := i) (k := i+1) (by omega)
    omega
  · exact fun _ hx => hx.1
  · exact fun _ hx => ⟨hx.1,Or.inl (up_step hx.2)⟩
  · exact fun x hx => ⟨hx.1,hx.2.imp (fun h' => up_step h') (fun h' => f.incl_tail x h')⟩
  · exact fun _ _ hx _ edge hy => ⟨hx,Or.inl (up_prev hx.1 edge hy.2)⟩
  · intro x y hx _ edge hy
    exact ⟨hx,hy.2.imp (fun h' => up_prev hx.1 edge h')
      (fun h' => f.prev_tail x y hx.1 edge h')⟩
  · intro x hx hn
    have hb : ¬B x := fun he => hn ⟨hx,Or.inr he⟩
    have hh : ¬ U (i+2) x := fun he => hn ⟨hx,Or.inl he⟩
    apply (h.deg x).trans
    apply cnt_mono
    intro y edge
    have hk := hkeep x y hx (hearly x y hx hb edge) edge (fun he => hh (up_step he))
    exact ⟨hk.resolve_right (fun he => hh (up_prev hx.1 edge he.2.1)),edge⟩
  · intro x hx _ hn
    have hn' : ¬ U (i+1) x := fun he => hn ⟨hx,he⟩
    by_cases hb : B x
    · have ht' : cnt (D x) ≤ rowCnt D P x + cnt (fun z => C z ∨ T z ∧ ¬A z) := by
        apply row_cover
        intro y edge
        rcases Front.cover F j 1 (f.prior (j := j) (k := 0) hx.1 edge) with hy|hy
        · exact (hkeep x y hx hy edge hn').imp_right Or.inl
        exact Or.inr (Or.inr ⟨hy,fun he => hx.2.1
          (up_mono (show 1 ≤ i by omega) (up_first hx.1 edge he))⟩)
      have := cnt_or_le C R
      have := h.deg x
      rcases hu with hu|hu
      · exact Or.inl (by omega)
      right
      have h' : rowCnt D P x ≤ rowCnt D (fun z => P z ∧ ¬ (P z ∧ U (i+1) z)) x := by
        apply cnt_mono
        intro y hy
        refine ⟨⟨hy.1,fun ht'' => ?_⟩,hy.2⟩
        have hc' : 0 < cnt (clash D F j A (i+1)) :=
          cnt_pos (x := x) ⟨hb,up_prev hx.1 hy.2 ht''.2,hn'⟩
        omega
      omega
    · have ht' : cnt (D x) ≤ rowCnt D P x + cnt C :=
        row_cover (fun y edge => hkeep x y hx (hearly x y hx hb edge) edge hn')
      have := h.deg x
      exact Or.inl (by omega)
  · intro x hx
    have hb : ¬ B x := fun he => hx.1.2.2 ⟨he,hx.2,hx.1.2.1⟩
    let L := shell D F j A (i-1)
    have ht' : cnt (D x) ≤ rowCnt D P x + cnt (fun z => L z ∨ C z) := by
      apply row_cover
      intro y edge
      have hy := hearly x y hx.1 hb edge
      by_cases h' : C y
      · exact Or.inr (Or.inr h')
      by_cases h'' : U i y
      · right
        left
        refine ⟨by rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)],?_⟩
        intro hh
        have := up_prev hx.1.1 edge hh
        rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at this
        exact hx.1.2.1 this
      exact Or.inl ⟨hy,h'',h'⟩
    have := h.deg x
    have := cnt_or_le L C
    change cnt L + cnt C + v+2 ≤ r at ht
    omega

end CH.Reverse
