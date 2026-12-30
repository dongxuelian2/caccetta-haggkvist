module

public import CH.InnerCore
public import CH.WideGrowth

/-!
Exactly (g−1)d+1 low rows are required. A high row in reach of a
closed core would add too much forward growth, while many predecessors
stay out of the forward list.
-/
@[expose] public section

namespace CH.Wide
open Finset
open scoped Classical
open Front Reverse

variable {V : Type} [Fintype V] {D R : V → V → Prop} {F : ℕ → V → Prop}
  {m g r d i j k a u b t p : ℕ} {S P Q X : V → Prop}
variable {Y Z B : V → Prop}

omit [Fintype V] in
theorem stays (h : ∀ x y, B x → R x y → B y) {x y : V}
    (hx : B x) (w : Walk R k x y) : B y := by
  induction w with
  | nil => exact hx
  | step e _ ih => exact ih (h _ _ hx e)

omit [Fintype V] in
theorem seed_stays (h : ∀ x y, R x y → B y) (hs : ∀ x, Y x → B x)
    {x : V} (hx : seed R Y i x) : B x := by
  obtain ⟨z,hz,_,_,w⟩ := hx
  exact stays (fun x y _ => h x y) (hs z hz) w

theorem Thin.separate (u : Thin D R S B Z m d) (hg : GirthAtLeast D g)
    {x y : V} (hxy : Near D 1 x y) (hy : ¬ Y y) (hY : ∀ z, Y z → Near D p y z)
    (hb : p+i+a+2*cnt Z+1 < g) {v : V} (h : seed R Y i v) (w : Near R a v x) :
    False := by
  obtain ⟨z,hz,k,hk,wz⟩ := h
  have hf := u.jump.near hg (show Near R i z v from ⟨k,hk.le,wz⟩) (by omega)
  have he := ((hf.append (u.jump.near hg w (by omega))).append hxy)
  obtain ⟨l,hl,hw⟩ := he
  obtain ⟨b,hb',hb'',hw'⟩ := near_short (hY z hz) (fun e => hy (e.symm ▸ hz))
  exact hg (b+l) (by omega) (by omega) _ (hw'.append hw)

def reserve (m : ℕ) := 100000*m^17

theorem Little.count_low (h : Little D S m g r d) :
    (g-1)*d < cnt (low D S m) := by
  by_contra! hn
  obtain ⟨R,B,Z,u⟩ := h.thin
  obtain ⟨C,x,y,hc,hp,hx,hy,hny,hxy⟩ := h.outlet u hn
  let a := reserve m
  let i := g-2*a
  let Y := fun z => low D S m z ∧ Near D (10*m^14) y z
  have hs : m^19 ≤ cnt Y := h.many_low hy hny
  have hq := u.sample
  have h1 := h.toScale.gap 14 16 (by decide)
  have h2 := h.toScale.gap 16 17 (by decide)
  have h3 := h.toScale.gap 17 32 (by decide)
  have h4 := h.toScale.jump 16 (by decide)
  have hg := h.lo
  have hm := h.big
  have he : a = 100000*m^17 := rfl
  have hi : i + 2*a = g := Nat.sub_add_cancel (by omega)
  have hb : 10*m^14+i+a+2*cnt Z+1 < g := by omega
  have hR := u.jump.girth h.girth
  have hpred := pred_count hR hx hp (show a < g-cnt Z by omega)
  have hsb (z) (hz : Y z) := u.contains z hz.1
  have hl : cnt (seed R Y i) + a ≤ cnt B := by
    apply le_trans (Nat.add_le_add_left ((Nat.le_succ a).trans hpred) _)
    apply cnt_disjoint_le (fun _ hv => seed_stays u.step hsb hv) (fun _ hv => hc _ hv.1)
    rintro v hv ⟨_,hw⟩
    apply u.separate (Y := Y) h.girth hxy (fun e => hny e.1) (fun _ e => e.2) hb hv
    rcases hw with rfl|⟨k,_,hk,w⟩
    · exact Near.self ..
    exact ⟨k,hk,w⟩
  have hB := cnt_cover u.cover
  have hd := h.upper_d
  have hfee : (cnt Z+10000*m)*d + cnt Z ≤ a := by
    have hmul : (cnt Z+10000*m)*d ≤ 50010*m^17 :=
      calc
        _ ≤ 5001*m^16*(10*m) := Nat.mul_le_mul (by omega) hd
        _ = _ := by ring
    omega
  have hg' : cnt (seed R Y i) + 10000*m*d ≤ (g-cnt Z)*d := by
    rw [Nat.sub_mul]
    rw [Nat.sub_mul,one_mul] at hn
    rw [add_mul] at hfee
    omega
  have hne : 0 < cnt Y := (pow_pos h.toScale.mp _).trans_le hs
  have hh := tiny_growth hR (seed_front R hne) (by omega) (by omega) h.pos (by omega)
    hg' (fun z hz => u.rows z (seed_stays u.step hsb hz)) (by omega)
  rw [seed_one] at hh
  have hl' : 2*a*d + 3*d + cnt Z < m^19 := by
    have ht : 2*a*d ≤ 2000000*m^18 :=
      calc
        _ ≤ 2*(100000*m^17)*(10*m) := Nat.mul_le_mul (by omega) hd
        _ = _ := by ring
    have := h.toScale.gap 17 18 (by decide)
    have := h.toScale.gap 18 19 (by decide)
    omega
  have hz := congrArg (· * d) hi
  rw [add_mul] at hz
  rw [Nat.sub_mul,one_mul] at hn
  omega

end CH.Wide
