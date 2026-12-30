module

public import CH.WideCut

/-!
Growth inside a graph with a gap in the order estimate. A small
minimum degree gives full steps after the initial two transitions.
-/
@[expose] public section

namespace CH.Wide
open Finset
open scoped Classical
open Front Reverse

variable {V : Type} [Fintype V] {D R : V → V → Prop} {F : ℕ → V → Prop}
  {m g r d i j k a u b t p : ℕ} {S P Q X : V → Prop}

theorem layer_cost (hg : GirthAtLeast D g) (f : Front D 2 F)
    (hj : 1 ≤ j) (hu : 1024 ≤ u) (hug : u ≤ g)
    (hd : 0 < d) (hr : r ≤ 2*d) (hP : 2*cnt (F j) + u*d ≤ 2*(g*d))
    (hdeg : ∀ x, F j x → d ≤ cnt (D x))
    (htop : ∀ x, layer F j x → r ≤ cnt (D x)) :
    u*(r-cnt (layer F (j+1))) ≤ 64*cnt (tailSet F j 2) := by
  apply top_cost (r := d) hg (F j) _ (layer F j) (nonempty f hj) hu hug hd
    (by omega) hP (f.incl_tail (k := 1)) (fun x y hx _ e hy => f.prev_tail x y hx e hy)
  · intro x hx hn
    have ho := (Front.cover F j 1 hx).resolve_right hn
    exact (hdeg x hx).trans (cnt_mono fun _ e => ⟨f.prior (j := j) (k := 0) ho e,e⟩)
  · intro x hx hb
    have hh : cnt (D x) ≤ rowCnt D (F j) x + cnt (layer F (j+1)) :=
      row_cover fun y e => next_layer f hx e
    have := htop x hb
    omega

theorem tiny_growth (hg : GirthAtLeast D g) (f : Front D 2 F)
    (hu : 1024 ≤ u) (hug : u ≤ g) (hd : 0 < d) (hdu : 192*d < u)
    (hP : cnt (F i) + u*d ≤ g*d) (hdeg : ∀ x, F i x → d ≤ cnt (D x))
    (hi : 1 ≤ i) :
    cnt (F 1) + i*d ≤ cnt (F i) + 3*d := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => omega
    | succ j =>
      have hf := f.cnt_le hi
      by_cases hj : j < 3
      · have := Nat.mul_le_mul_right d (show j+1 ≤ 3 by omega)
        omega
      have prev (k) (hk : k ≤ j) (hk' : 1 ≤ k) :=
        ih k (by omega) (by have := f.cnt_le (show k ≤ j+1 by omega); omega)
          (fun x h => hdeg x (f.incl (by omega) h)) hk'
      have h1 := prev j le_rfl (by omega)
      have h2 := prev (j-2) (by omega) (by omega)
      rw [Nat.sub_mul] at h2
      rw [Nat.succ_mul]
      by_contra! hn
      have hle := f.cnt_le (show j ≤ j+1 by omega)
      have he := layer_cost (r := d) hg f (show 1 ≤ j by omega) hu hug hd (by omega)
        (by omega) (fun _ h => hdeg _ (f.step _ _ h)) (fun _ h => hdeg _ (f.step _ _ h.1))
      have := f.size_tail j 2
      have := size_next f j
      have hb := Nat.mul_le_mul_left u (show 1 ≤ d-cnt (layer F (j+1)) by omega)
      rw [mul_one] at hb
      omega

end CH.Wide
