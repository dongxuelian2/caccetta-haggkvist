module

public import CH.ManyMin

/-!
A near minimum number of low rows forces every vertex to reach a row
of minimum degree with a margin in the length.
-/
@[expose] public section

namespace CH.Wide
open Finset
open scoped Classical
open Front Reverse

variable {V : Type} [Fintype V] {D R : V → V → Prop} {F : ℕ → V → Prop}
  {m g r d i j k a u b t p : ℕ} {S P Q X : V → Prop}
variable {B Z : V → Prop} {x : V}

def tol (m : ℕ) := 500*m^30
def margin (m : ℕ) := 10^6*m^30

theorem Little.many_min (h : Little D S m g r d)
    (he : cnt (low D S m) ≤ g*d + tol m) :
    g ≤ cnt (atMin D S d) + 2*tol m := by
  obtain ⟨_,_,_,u⟩ := h.thin
  have := u.at_min h he
  have := h.toScale.gap 17 30 (by decide)
  unfold tol at *
  omega

theorem Little.quick (h : Little D S m g r d) (hx : S x)
    (he : cnt (low D S m) ≤ g*d + tol m) :
    Hit D (atMin D S d) (g-margin m) x := by
  obtain ⟨R,B,Z,u⟩ := h.thin
  obtain ⟨y,hy,wy⟩ := u.hit x hx
  let Y := fun z => z = y
  let i := g-2*margin m
  have hm := h.toScale.mp
  have := h.lo
  have := h.toScale.jump 16 (by decide)
  have := h.toScale.gap 16 29 (by decide)
  have := h.toScale.gap 29 30 (by decide)
  have := h.toScale.gap 30 31 (by decide)
  have := h.toScale.gap 31 32 (by decide)
  have hc : margin m = 10^6*m^30 := rfl
  have ht : tol m = 500*m^30 := rfl
  have hd := h.upper_d
  have hz := u.sample
  have hB := cnt_cover u.cover
  have hi : i+2*margin m = g := Nat.sub_add_cancel (by omega)
  have hs (v) (hv : seed R Y i v) : B v :=
    seed_stays u.step (fun z e => (show z = y from e).symm ▸ hy) hv
  by_contra hn
  have hr (v) (hv : seed R Y i v) : d+1 ≤ cnt (R v) := by
    apply u.better v (hs v hv)
    intro ha
    obtain ⟨z,hz,k,hk,w⟩ := hv
    obtain rfl : z = y := hz
    have h1 := u.jump.near h.girth (show Near R i z v from ⟨k,hk.le,w⟩) (by omega)
    exact hn ⟨v,ha,(wy.append h1).mono (by omega)⟩
  have he' : (2*margin m+cnt Z+10000*m+3)*(d+1) ≤ 33000000*m^31 :=
    calc
      _ ≤ 3000000*m^30*(11*m) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  have hsz := cnt_mono hs
  have hg : cnt (seed R Y i) + 10000*m*(d+1) ≤ (g-cnt Z)*(d+1) := by
    rw [Nat.sub_mul,Nat.mul_succ g]
    simp only [add_mul] at he'
    omega
  have hY : 0 < cnt Y := cnt_pos (x := y) rfl
  have hf := tiny_growth (u.jump.girth h.girth) (seed_front R hY) (by omega)
    (by omega) (by omega) (by omega) hg hr (by omega)
  have hh := congrArg (· * (d+1)) hi
  rw [add_mul,Nat.mul_succ g] at hh
  simp only [add_mul] at he'
  omega

end CH.Wide
