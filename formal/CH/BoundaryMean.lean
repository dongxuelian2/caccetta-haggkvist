module

public import CH.BoundaryGrowth

/-!
Exchange the source and target of a charge. A vertex with common exits
has a large complementary outgoing ball, so it cannot absorb too many
charges from other roots.
-/
@[expose] public section

namespace CH
open Finset
open scoped Classical
variable {V : Type} [Fintype V] {D : V → V → Prop} {g i j : ℕ}

theorem count_pairs (P : V → V → Prop) :
    (∑ x, cnt (P x)) = ∑ y, cnt (fun x => P x y) := by
  have h (Q : V → Prop) : cnt Q = ∑ y, if Q y then (1:ℕ) else 0 := by
    simp only [cnt, ← sum_filter, sum_const, smul_eq_mul, mul_one]
  simp only [h]
  exact sum_comm

theorem count_pair (hg : GirthAtLeast D g) (hij : i+j < g) (x : V) :
    cnt (Short D i x) + cnt (fun y => Short D j y x) + 1 ≤ Fintype.card V := by
  have h := mass_disjoint hg hij (fun _ => 1) (fun _ => zero_le_one) x
  change mass (fun _ => 1) (Short D i x) +
    mass (fun _ => 1) (fun y => Short D j y x) + 1 ≤ ∑ _ : V, (1:ℝ) at h
  rw [cnt_real,cnt_real,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  exact_mod_cast h

theorem incoming_limit (hg : GirthAtLeast D g) (hsize : 480 ≤ g)
    (hdeg : ∀ y, g ≤ cnt (D y)) (hN : Fintype.card V ≤ (g-1)*g)
    (hi : 1 ≤ i) (hi' : i ≤ g/2+1) (hj : g-i ≤ g/2+1)
    {x : V} (hx : CommonExits D g x) :
    cnt (fun y => Short D (i-1) y x) ≤ (i-1)*g := by
  have hl := (common_ball hg hsize hdeg hx (show 1 ≤ g-i by omega) hj).1
  have hu := count_pair hg (show g-i+(i-1) < g by omega) x
  have he : (g-i)*g+(i-1)*g = (g-1)*g := by
    rw [← Nat.add_mul,show g-i+(i-1) = g-1 by omega]
  omega

theorem boundary_mean (hg : GirthAtLeast D g) (hsize : 480 ≤ g)
    (hdeg : ∀ y, g ≤ cnt (D y)) (hN : Fintype.card V ≤ (g-1)*g)
    (hi : 1 ≤ i) (hi' : i ≤ g/2+1) (hj : g-i ≤ g/2+1) :
    Fintype.card V * (i*g) ≤ ∑ x, cnt (Short D i x) := by
  let P := fun (x y : V) => Short D (i-1) x y ∧ CommonExits D g y
  let a := fun x : V => if CommonExits D g x then i-1 else 0
  have hrow (x : V) : i*g*g + a x*g ≤ cnt (Short D i x)*g + cnt (P x) := by
    have h : i*g + a x ≤ cnt (Short D i x) + cnt (P x) / g :=
      boundary_ball hg hsize hdeg x hi hi'
    have hm := Nat.mul_le_mul_right g h
    rw [Nat.add_mul,Nat.add_mul] at hm
    exact hm.trans (Nat.add_le_add_left (Nat.div_mul_le_self _ _) _)
  have hcol (y : V) : cnt (fun x => P x y) ≤ a y*g := by
    by_cases hy : CommonExits D g y
    · have h := incoming_limit hg hsize hdeg hN hi hi' hj hy
      simp only [a,ite_eq_left hy]
      exact (cnt_mono (fun _ hx => hx.1)).trans h
    · rw [cnt_empty (P := fun x => P x y) (fun _ hx => hy hx.2)]
      exact Nat.zero_le _
  have hr := sum_le_sum (s := univ) fun x _ => hrow x
  have hc := sum_le_sum (s := univ) fun y _ => hcol y
  rw [sum_add_distrib,sum_add_distrib,count_pairs P,sum_const,card_univ,smul_eq_mul,
    ← sum_mul, ← sum_mul, ← Nat.mul_assoc] at hr
  rw [← sum_mul] at hc
  apply le_of_mul_le_mul_right _ (show 0 < g by omega)
  omega

theorem combined_mean [Nonempty V] (hg : GirthAtLeast D g) (hij : i+j = g-1)
    (hsize : 1 ≤ g) {r : ℕ}
    (hi : Fintype.card V * (i*r) ≤ ∑ x, cnt (Short D i x))
    (hj : Fintype.card V * (j*r) ≤ ∑ x, cnt (Short D j x)) :
    (g-1)*r < Fintype.card V := by
  have hu := sum_le_sum (s := univ) fun x _ =>
    count_pair hg (show i+j < g by omega) x
  rw [sum_add_distrib,sum_add_distrib,← count_pairs (Short D j),
    sum_const,card_univ,smul_eq_mul,mul_one,sum_const,card_univ,smul_eq_mul] at hu
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (Fintype.card V))
  rw [← hij,Nat.add_mul,Nat.mul_add]
  have hp : 0 < Fintype.card V := Fintype.card_pos
  omega

theorem boundary_order [Nonempty V] (hg : GirthAtLeast D g) (hsize : 480 ≤ g)
    (hdeg : ∀ x, g ≤ cnt (D x)) : (g-1)*g < Fintype.card V := by
  by_contra! hN
  have hm := boundary_mean hg hsize hdeg hN (show 1 ≤ (g-1)/2 by omega)
    (by omega) (by omega)
  have hn := boundary_mean hg hsize hdeg hN (show 1 ≤ g/2 by omega)
    (by omega) (by omega)
  exact (not_lt_of_ge hN) (combined_mean hg (by omega) (by omega) hm hn)

end CH
