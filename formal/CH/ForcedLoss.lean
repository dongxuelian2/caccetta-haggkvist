module

public import CH.Front

/-!
If the trial value at step j+1 is missed, exactly one vertex is lost.
The preceding level consists of g vertices with common exits.
-/
@[expose] public section

namespace CH
open Finset
open scoped Classical
variable {V : Type} [Fintype V] {D : V → V → Prop} {F : ℕ → V → Prop}
  {g j a : ℕ}

namespace Front

theorem forced_loss (h : Front D g F) (hg : GirthAtLeast D g) (hsize : 480 ≤ g)
    (hdeg : ∀ x, g ≤ cnt (D x)) (hj : 1 ≤ j) (hj' : j ≤ g/2)
    (ha : a ≤ j*g) (hb : a ≤ cnt (F j))
    (hprev : ∀ k, a ≤ cnt (F (j-k)) + k*g)
    (hbad : cnt (F (j+1)) < a+g) :
    cnt (F (j+1))+1 = a+g ∧ cnt (tailSet F j 1) = g ∧
      ∀ y, tailSet F j 1 y → CommonExits D g y := by
  let v := cnt (F j)-a
  let C := F (j-1)
  let B := tailSet F j 1
  let A := tailSet F j 2
  let Q := tailSet F j 3
  let Z := tailSet F (j+1) 1
  have he : cnt (F j) = a+v := by dsimp only [v]; omega
  have hv : v < g := by
    have hle : cnt (F j) ≤ cnt (F (j+1)) := h.cnt_le (Nat.le_succ j)
    omega
  have hF : cnt (F j) ≤ (j+1)*g := by rw [Nat.succ_mul]; omega
  have hlen (k : ℕ) : cnt (tailSet F j k) ≤ k*g+v := by
    have := hprev k
    have := h.size_tail j k
    omega
  have hB : cnt B ≤ g+v := by simpa only [one_mul] using hlen 1
  have hA : cnt A ≤ 3*g := by
    have hh : cnt A ≤ 2*g+v := hlen 2
    omega
  have hQ : cnt Q ≤ 4*g := by
    have hh : cnt Q ≤ 3*g+v := hlen 3
    omega
  have hZ : cnt Z + cnt (F j) = cnt (F (j+1)) := by
    simpa only [Nat.add_sub_cancel] using h.size_tail (j+1) 1
  have hc (x : V) (hx : B x) (z : V) (e : D x z) : (C z ∨ B z) ∨ Z z := by
    rcases cover F (j+1) 1 (h.next j x z hx.1 e) with ht|ht
    · exact Or.inl (cover F j 1 (by simpa using ht))
    · exact Or.inr ht
  have hrow (x : V) (hx : B x) : v+1 ≤ rowCnt D (fun z => C z ∨ B z) x := by
    have hh : cnt (D x) ≤ rowCnt D (fun z => C z ∨ B z) x + cnt Z :=
      row_cover (hc x hx)
    have := hdeg x
    omega
  have hno := h.no_seed hg hsize hdeg hj' hF hv hB hA hQ hrow
  have hsmall (x : V) (hx : B x) : rowCnt D C x < (v+2)/2 :=
    lt_of_not_ge fun ge => hno ⟨x,hx,ge⟩
  have hbig (x : V) (hx : B x) : (v+1)/2 < rowCnt D B x := by
    have hh := row_bound (P := fun z => C z ∨ B z) (Q := C) (R := B)
      (fun _ he' => he') D x
    have := hsmall x hx
    have := hrow x hx
    omega
  have hp : 0 < cnt B := by
    by_contra! hn
    have htail : cnt B + cnt C = cnt (F j) := h.size_tail j 1
    have hpos := h.first.trans (h.cnt_le hj)
    obtain ⟨x,hx,hs⟩ := valid_25 (by omega : 240 ≤ g) D (fun _ => 1) hg
      (fun _ => zero_lt_one) (F j) (cnt_iff.mp (by omega))
    have heq : C x := cnt_eq_of_subset (P := C) (Q := F j) (fun _ hy => h.incl (Nat.sub_le _ _) hy)
      (by omega) hx
    have hh : g ≤ rowCnt D (F j) x :=
      (hdeg x).trans (cnt_mono fun z e => ⟨h.prior (j := j) (k := 0) heq e,e⟩)
    rw [cnt_real,cnt_real] at hs
    have h1 : ((g:ℝ)-25)*(g:ℝ) ≤ ((j+1:ℕ):ℝ)*(g:ℝ) :=
      (mul_le_mul_of_nonneg_left (show (g:ℝ) ≤ (rowCnt D (F j) x:ℝ)
        by exact_mod_cast hh) (show 0 ≤ (g:ℝ)-25 by
          have h2 : 480 ≤ (g:ℝ) := by exact_mod_cast hsize
          linarith)).trans (hs.trans (by exact_mod_cast hF))
    have h2 : (g:ℝ)-25 ≤ ((j+1:ℕ):ℝ) :=
      le_of_mul_le_mul_right h1 (by exact_mod_cast (show 0 < g by omega))
    have h3 : (g:ℝ) ≤ (j:ℝ)+1+25 := by push_cast at h2; linarith
    have h4 : g ≤ j+1+25 := by exact_mod_cast h3
    omega
  have hvg : v = 0 ∧ cnt B = g := by
    by_contra hneg
    obtain ⟨x,hx,hr⟩ := small_row_nat hg hsize hv hB hp (by omega)
    exact (not_lt_of_ge hr) (hbig x hx)
  have hn (x : V) (hx : B x) : 1 ≤ rowCnt D B x := by have := hbig x hx; omega
  have hc' (x : V) (hx : B x) (z : V) (e : D x z) : B z ∨ Z z := by
    rcases hc x hx z e with (hc'|hb')|hz'
    · have h1 : 0 < rowCnt D C x := cnt_pos (x := z) ⟨hc',e⟩
      have := hsmall x hx
      omega
    · exact Or.inl hb'
    · exact Or.inr hz'
  obtain ⟨x,hx⟩ := cnt_iff.mp hp
  obtain ⟨hz,hx'⟩ := common_exits_of_cover (Z := Z) hg (by omega) hdeg hvg.2 (by omega)
    hn hc' hx
  exact ⟨by omega,hvg.2,hx'⟩

end Front
end CH
