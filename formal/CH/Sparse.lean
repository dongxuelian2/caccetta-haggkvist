module

public import CH.BoundaryMean

/-!
Exact Caccetta–Häggkvist inequality when the minimum outdegree is
at most the girth, for g ≥ 480. For the ceiling q of N/r the cycle
bound applies when q ≥ 479 and r ≤ q+1.
-/

@[expose] public section

namespace CH
open Finset
open scoped Classical
variable {V : Type} [Fintype V] [Nonempty V] {D : V → V → Prop} {g r : ℕ}

theorem exact_order_lt (hg : GirthAtLeast D g) (hsize : 480 ≤ g)
    (hr : 0 < r) (hrg : r < g) (hdeg : ∀ v, r ≤ (univ.filter (D v)).card) :
    (g-1)*r < Fintype.card V := by
  let m := (g-1)/2
  let n := g/2
  let w : V → ℝ := unitWeight r
  have hm : m ≤ g/2 := by unfold m; omega
  have hmn : m+n = g-1 := by dsimp [m,n]; omega
  have hw (v : V) : 0 < w v := div_pos zero_lt_one (by exact_mod_cast hr)
  have hm' (x : V) : (m:ℝ) ≤ massOut D w m x :=
    discrete_growth hg hsize hr hrg hdeg x m hm
  obtain ⟨x,hx⟩ := incoming_witness D w hw m _ hm'
  have hn' : (n:ℝ) ≤ massOut D w n x :=
    discrete_growth hg hsize hr hrg hdeg x n le_rfl
  have hd := mass_disjoint hg (show n+m < g by omega) w (fun v => (hw v).le) x
  have hsum : (∑ v, w v) = (Fintype.card V:ℝ)/(r:ℝ) := by
    simpa [w] using ((mass_all w).symm.trans (unit_mass r (fun _ : V => True)))
  have h : (m:ℝ)+(n:ℝ) < (Fintype.card V:ℝ)/(r:ℝ) := by
    rw [hsum] at hd
    linarith only [hd,hw x,hx,hn']
  rw [lt_div_iff₀ (by exact_mod_cast hr : 0 < (r:ℝ))] at h
  rw [← hmn]
  exact_mod_cast h

theorem exact_order (hg : GirthAtLeast D g) (hsize : 480 ≤ g)
    (hr : 0 < r) (hrg : r ≤ g) (hdeg : ∀ v, r ≤ (univ.filter (D v)).card) :
    (g-1)*r < Fintype.card V := by
  rcases hrg.eq_or_lt with h|h
  · subst r
    exact boundary_order hg hsize hdeg
  · exact exact_order_lt hg hsize hr h hdeg

/-- If q ≥ 479, r ≤ q+1 and N ≤ q*r, there is a cycle of length at most q. -/
theorem sparse_cycle {q : ℕ} (hq : 479 ≤ q) (hr : 0 < r) (hrq : r ≤ q+1)
    (hdeg : ∀ v, r ≤ (univ.filter (D v)).card) (hN : Fintype.card V ≤ q*r) :
    ∃ k, k ≤ q ∧ Cycle D k := by
  have hn : ¬ GirthAtLeast D (q+1) := by
    intro hg
    have h := exact_order hg (by omega) hr (by omega) hdeg
    rw [Nat.add_sub_cancel] at h
    exact (not_lt_of_ge hN) h
  obtain ⟨k,hk,hc⟩ := short_cycle hn
  exact ⟨k, Nat.le_of_lt_succ hk, hc⟩

/-- The sharp ceiling for N > (r−2)r and N > 478r. -/
theorem sparse_ceiling (hr : 0 < r)
    (hdeg : ∀ v, r ≤ (univ.filter (D v)).card)
    (hsize : 478*r < Fintype.card V) (hquad : (r-2)*r < Fintype.card V) :
    ∃ k, k ≤ (Fintype.card V+r-1)/r ∧ Cycle D k := by
  let N := Fintype.card V
  let q := (N+r-1)/r
  have hq : N ≤ q*r := by
    have h := Nat.mod_add_div (N+r-1) r
    have h' := Nat.mod_lt (N+r-1) hr
    unfold q
    rw [Nat.mul_comm]
    omega
  have h1 : 478 < q := lt_of_mul_lt_mul_right (hsize.trans_le hq) (Nat.zero_le _)
  have h2 : r-2 < q := lt_of_mul_lt_mul_right (hquad.trans_le hq) (Nat.zero_le _)
  exact sparse_cycle (by change 479 ≤ q; omega) hr (by change r ≤ q+1; omega) hdeg hq

end CH
