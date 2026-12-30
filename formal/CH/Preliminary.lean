module

public import CH.Induced
public import CH.Recurrence

/-!
Unconditional initial weighted order estimate. The coefficient 5g/8 below
is convenient for checking the later layer argument with finite thresholds.
-/

@[expose] public section

namespace CH
open Finset
open scoped Classical
variable {V : Type} {D : V → V → Prop} {w : V → ℝ}

theorem Short.mono {i j : ℕ} {x y : V} (h : Short D i x y) (hij : i ≤ j) :
    Short D j x y := by
  obtain ⟨k, hk, hi, hw⟩ := h
  exact ⟨k, hk, hi.trans hij, hw⟩

theorem Short.extend {i : ℕ} {x y z : V} (h : Short D i x y) (e : D y z) :
    Short D (i+1) x z := by
  obtain ⟨k, hk, hi, hw⟩ := h
  exact ⟨k+1, by omega, by omega, hw.append (.step e (.nil z))⟩

variable [Fintype V]

theorem massOut_zero (D : V → V → Prop) (w : V → ℝ) (x : V) :
    massOut D w 0 x = 0 := by
  have h (y : V) : ¬ Short D 0 x y := by
    rintro ⟨k, hk, hi, _⟩
    omega
  simp [massOut, h]

theorem massOut_le (hw : ∀ v, 0 ≤ w v) (D : V → V → Prop) (x : V) (i : ℕ) :
    massOut D w i x ≤ ∑ v, w v := by
  rw [← mass_all]
  exact mass_mono hw fun _ _ => trivial

theorem massOut_mono (hw : ∀ v, 0 ≤ w v) (D : V → V → Prop) (x : V)
    {i j : ℕ} (h : i ≤ j) : massOut D w i x ≤ massOut D w j x :=
  mass_mono hw fun _ h' => h'.mono h

theorem short_row {i : ℕ} {x y : V} (hy : Short D i x y)
    (hw : ∀ v, 0 ≤ w v) :
    mass w (D y) + massOut D w i x ≤
      massOut D w (i+1) x + mass w (fun z => Short D i x z ∧ D y z) := by
  have h1 : mass w (fun z => Short D i x z ∨ D y z) ≤ massOut D w (i+1) x := by
    apply mass_mono hw
    rintro z (h | h)
    · exact h.mono (by omega)
    · exact hy.extend h
  change _ + mass w (Short D i x) ≤ _ + _
  linarith only [h1, mass_add (w := w) (Short D i x) (D y)]

theorem half_contradiction [Nonempty V] {g m : ℕ} (hg : GirthAtLeast D g)
    (hm : m+m < g) (hw : ∀ v, 0 < w v)
    (hball : ∀ x, (∑ v, w v) / 2 ≤ massOut D w m x) : False := by
  obtain ⟨y, hy⟩ := incoming_witness D w hw m _ hball
  linarith only [hball y, hw y, hy, mass_disjoint hg hm w (fun v => (hw v).le) y]

theorem preliminary {g : ℕ} (hsize : 40 ≤ g) : Valid g (5*(g:ℝ)/8) := by
  let K := 5*(g:ℝ)/8
  let m := (g-1)/2
  have hk : 1 ≤ K := by dsimp [K]; linarith [show 40 ≤ (g:ℝ) by exact_mod_cast hsize]
  have hk0 : 0 ≤ K := by linarith
  have hmg : m+m < g := by dsimp [m]; omega
  apply valid_of_descent
  intro W _ _ G a hg hw hsmall hbad
  let M := ∑ v, a v
  change ∀ x, M < K * mass a (G x) at hbad
  have h0 := fun v => (hw v).le
  apply half_contradiction hg hmg hw
  intro x
  let u := fun i => M - massOut G a i x
  have hstep (i : ℕ) (hi : i < m) : K * u (i+1) ≤ (K-1) * u i := by
    dsimp only [u]
    by_cases hin : ∃ y, Short G i x y
    · have hx : ¬ Short G i x x := by
        rintro ⟨k, hk', hi', hh⟩
        exact hg k hk' (by omega) x hh
      obtain ⟨y, hy, hbound⟩ := hsmall (Short G i x) hin ⟨x, hx⟩
      change K * _ ≤ massOut G a i x at hbound
      have haux := mul_le_mul_of_nonneg_left (short_row hy h0) hk0
      linarith only [hbad y, haux, hbound]
    · have hzero : massOut G a i x = 0 := by
        have hh : ∀ y, ¬ Short G i x y := fun y h => hin ⟨y, h⟩
        simp [massOut, hh]
      have hinc := massOut_mono h0 G x (show 1 ≤ i+1 by omega)
      rw [mass_out_one] at hinc
      rw [hzero]
      linarith only [hbad x, mul_le_mul_of_nonneg_left hinc hk0]
  have hq := geometric_half (u := u) (m := m) (W := M)
    hk (by simp [u, massOut_zero]) (fun i _ => sub_nonneg.mpr (massOut_le h0 G x i))
    hstep (half_parameters hsize)
  dsimp only [u, M] at hq
  linarith only [hq]

end CH
