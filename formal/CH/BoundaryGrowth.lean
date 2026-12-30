module

public import CH.Account

/-!
For a vertex on a cycle with common exits, combine the growing common
intersection of the balls with the disjoint internal contribution.
-/
@[expose] public section

namespace CH
open Finset
open scoped Classical
variable {V : Type} [Fintype V] {D : V → V → Prop} {g i : ℕ} {x : V}

theorem ball_front (D : V → V → Prop) (hdeg : ∀ y, g ≤ cnt (D y)) (x : V) :
    Front D g (fun j => Short D j x) := by
  constructor
  · rintro y ⟨k,hk,hki,-⟩
    omega
  · have : (Short D 1 x) = D x := funext fun y => propext (short_one _ _ _)
    rw [this]
    exact (Nat.sub_le g 1).trans (hdeg x)
  · exact fun i _ h => h.mono (Nat.le_succ i)
  · exact fun _ _ _ h e => h.extend e

theorem common_ball (hg : GirthAtLeast D g) (hsize : 480 ≤ g)
    (hdeg : ∀ y, g ≤ cnt (D y)) (hx : CommonExits D g x)
    (hi : 1 ≤ i) (hi' : i ≤ g/2+1) :
    i*g ≤ cnt (Short D i x) ∧
    i*g+(i-1) ≤ cnt (Short D i x) +
      cnt (fun y => Short D (i-1) x y ∧ CommonExits D g y) / g := by
  obtain ⟨B,Z,hx,hb,hz,hrow,hexit⟩ := hx
  let F := fun j y => ∀ u, B u → Short D j u y
  have h : Front D g F := by
    constructor
    · intro y hy
      obtain ⟨k,hk,hki,-⟩ := hy x hx
      omega
    · rw [← hz]
      exact cnt_mono fun y hy u hu => (short_one _ _ _).mpr (hexit u hu y hy)
    · exact fun j y hy u hu => (hy u hu).mono (Nat.le_succ j)
    · exact fun _ _ _ hy e u hu => (hy u hu).extend e
  have hi'' : i < g := by omega
  have hin := gain_inside hg hb hrow hx hi hi''
  have hh := hrow x hx
  have hadd : cnt (F i)+cnt (fun y => B y ∧ Short D i x y) ≤ cnt (Short D i x) :=
    cnt_disjoint_le (fun _ hy => hy x hx) (fun _ hy => hy.2)
      fun y hy hz' => Short.not_self hg hi'' y (hy y hz'.1)
  have hl := h.coarse hg hsize hdeg hi'
  have h1 := h.first
  have ha := h.account hg hsize hdeg 1 (by omega) hi'
  have hm := Nat.div_le_div_right (c := g)
    (show cnt (fun y => F (i-1) y ∧ CommonExits D g y) ≤
      cnt (fun y => Short D (i-1) x y ∧ CommonExits D g y)
      from cnt_mono (fun _ hy => ⟨hy.1 x hx,hy.2⟩))
  constructor <;> omega

theorem boundary_ball (hg : GirthAtLeast D g) (hsize : 480 ≤ g)
    (hdeg : ∀ y, g ≤ cnt (D y)) (x : V)
    (hi : 1 ≤ i) (hi' : i ≤ g/2+1) :
    i*g + (if CommonExits D g x then i-1 else 0) ≤ cnt (Short D i x) +
      cnt (fun y => Short D (i-1) x y ∧ CommonExits D g y) / g := by
  by_cases hx : CommonExits D g x
  · rw [ite_eq_left hx]
    exact (common_ball hg hsize hdeg hx hi hi').2
  · rw [ite_eq_right hx,Nat.add_zero]
    have hh : g ≤ cnt (Short D 1 x) + 0 := by
      rw [show Short D 1 x = D x from funext fun y => propext (short_one _ _ _),Nat.add_zero]
      exact hdeg x
    simpa only [Nat.add_zero] using (ball_front D hdeg x).account hg hsize hdeg 0 hh hi'

end CH
