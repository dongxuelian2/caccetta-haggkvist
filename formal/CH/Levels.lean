module

public import CH.WideScale
public import CH.WideGrowth
public import CH.ShortPaths

/-!
Admissible level lists. Deletions of edges are confined to the first
level. Three choices of parameters account for the different distances
from the end of the list.
-/
@[expose] public section

namespace CH.Wide
open Finset
open scoped Classical
open Front Reverse

variable {V : Type} [Fintype V] {D R : V → V → Prop} {F : ℕ → V → Prop}
  {m g r d i j k a u b t p : ℕ} {S P Q X : V → Prop}
variable {n v l h e s : ℕ} {Y Z A B : V → Prop} {x y : V}

def width (m : ℕ) := 20*m^23
def window (m : ℕ) := m^24
def buffer (m : ℕ) := m^29
def cost (m : ℕ) := 10000*m
def fee (m : ℕ) := 10000*m^4
def endFee (m : ℕ) := 10000*m^9

structure Gap (m g r u b : ℕ) : Prop where
  lo : 1024 ≤ u
  hi : u ≤ g
  pay : 300*r ≤ u*b
  spare : 1000*(width m + b) ≤ u
  pos : 0 < b

theorem Scale.early (c : Scale m g r) : Gap m g r (g/4) (cost m) := by
  have hl := c.large
  have hb := c.outside
  have hk := c.base
  have := c.gap 23 32 (by decide)
  have := c.lo
  have := c.mp
  constructor <;> (try simp only [cost,width]) <;> try omega
  · have hh := Nat.mul_le_mul_right m (show g ≤ 5*(g/4) by omega)
    rw [mul_assoc] at hh
    rw [mul_left_comm]
    omega

theorem Scale.middle (c : Scale m g r) : Gap m g r (buffer m) (fee m) := by
  have := c.lo
  have := c.mp
  have := c.gap 29 32 (by decide)
  have := c.gap 23 29 (by decide)
  have := c.gap 4 23 (by decide)
  have := c.jump 4 (by decide)
  have := c.upper
  constructor <;> simp only [buffer,fee,width] <;> try omega
  rw [mul_left_comm,← pow_add]
  norm_num
  omega

theorem Scale.late_gap (c : Scale m g r) : Gap m g r (window m) (endFee m) := by
  have := c.lo
  have := c.mp
  have := c.gap 24 32 (by decide)
  have := c.gap 23 24 (by decide)
  have := c.gap 9 23 (by decide)
  have := c.jump 9 (by decide)
  have := c.upper
  constructor <;> simp only [window,endFee,width] <;> try omega
  rw [mul_left_comm,← pow_add]
  norm_num
  omega

structure Book (D R : V → V → Prop) (F : ℕ → V → Prop) (m r : ℕ) : Prop where
  front : Front R 2 F
  sub : ∀ x y, R x y → D x y
  intact : ∀ x y, ¬ F 1 x → D x y → R x y
  rows : ∀ x, r-width m ≤ cnt (R x)

theorem Setting.ordinary (c : Setting D m g r) (f : Front D 2 F) :
    Book D D F m r :=
  ⟨f,fun _ _ e => e,fun _ _ _ e => e,fun x => (Nat.sub_le _ _).trans (c.deg x)⟩

theorem Book.full (q : Book D R F m r) (h : 2 ≤ j ∨ R = D)
    (hx : layer F j x) (e : D x y) : R x y := by
  rcases h with h|rfl
  · exact q.intact x y (fun he => hx.2 (q.front.incl (by omega) he)) e
  exact e

theorem Book.next (q : Book D R F m r) (h : 2 ≤ j ∨ R = D)
    (hx : layer F j x) (e : D x y) : F j y ∨ layer F (j+1) y :=
  next_layer q.front hx.1 (q.full h hx e)

theorem Gap.budget (w : Gap m g r u b) (c : Scale m g r)
    (hsize : cnt P + u*r ≤ g*r) :
    2*cnt P + u*(r-width m) ≤ 2*(g*(r-width m)) := by
  have hw := w.spare
  have h1 := Nat.mul_le_mul_left g (show 2*width m ≤ u by omega)
  have h2 := Nat.mul_le_mul_left u c.lower
  rw [mul_left_comm, mul_comm g u] at h1
  rw [Nat.mul_sub,Nat.mul_sub]
  omega

theorem Book.loss (q : Book D R F m r) (c : Setting D m g r)
    (w : Gap m g r u b) (hj : 1 ≤ j) (h : 2 ≤ j ∨ R = D)
    (hs : cnt (F j) + u*r ≤ g*r) :
    u*(r-cnt (layer F (j+1))) ≤ 64*cnt (tailSet F j 2) := by
  have := w.spare
  have := w.hi
  have := w.lo
  have := c.lower
  exact layer_cost (sub_girth c.girth q.sub) q.front hj w.lo w.hi (by omega) (by omega)
    (w.budget c.toScale hs) (fun x _ => q.rows x)
    (fun x hx => (c.deg x).trans (cnt_mono fun _ e => q.full h hx e))

theorem Book.step_cost (q : Book D R F m r) (c : Setting D m g r)
    (w : Gap m g r u b) (hj : 1 ≤ j) (h : 2 ≤ j ∨ R = D)
    (hs : cnt (F j) + u*r ≤ g*r) (ht : cnt (tailSet F j 2) ≤ 4*r) :
    r ≤ cnt (layer F (j+1)) + b := by
  have he := q.loss c w hj h hs
  have hh : r-cnt (layer F (j+1)) ≤ b := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < u by have := w.lo; omega)
    have := w.pay
    omega
  omega

end CH.Wide
