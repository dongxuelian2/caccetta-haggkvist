module

public import CH.Trap

/-!
Paths to a common exit set obstruct intersections with the list
started there. Walks of length zero are permitted inside the list.
-/
@[expose] public section

namespace CH.Reverse
open Finset
open scoped Classical

variable {V : Type} {D : V → V → Prop} {S Z A : V → Prop}
  {g r i j : ℕ} {x y z : V}

def Near (D : V → V → Prop) (i : ℕ) (x y : V) := ∃ k, k ≤ i ∧ Walk D k x y

theorem Near.self (D : V → V → Prop) (i : ℕ) (x : V) : Near D i x x :=
  ⟨0,Nat.zero_le _,.nil x⟩

theorem Near.mono (h : Near D i x y) (hi : i ≤ j) : Near D j x y := by
  obtain ⟨k,hk,w⟩ := h
  exact ⟨k,hk.trans hi,w⟩

theorem Near.step (h : Near D i x y) (e : D y z) : Near D (i+1) x z := by
  obtain ⟨k,hk,w⟩ := h
  exact ⟨k+1,by omega,w.append (.step e (.nil _))⟩

theorem Near.pre (e : D x y) (h : Near D i y z) : Near D (i+1) x z := by
  obtain ⟨k,hk,w⟩ := h
  exact ⟨k+1,by omega,.step e w⟩

theorem Near.append (a : Near D i x y) (b : Near D j y z) : Near D (i+j) x z := by
  obtain ⟨k,hk,w⟩ := a
  obtain ⟨l,hl,v⟩ := b
  exact ⟨k+l,by omega,w.append v⟩

def Hit (D : V → V → Prop) (A : V → Prop) (i : ℕ) (x : V) :=
  ∃ y, A y ∧ Near D i x y

def seed (D : V → V → Prop) (Z : V → Prop) (i : ℕ) (x : V) :=
  ∃ z, Z z ∧ ∃ k, k < i ∧ Walk D k z x

theorem seed_one (D : V → V → Prop) (Z : V → Prop) : seed D Z 1 = Z := by
  ext x
  constructor
  · rintro ⟨y,hy,k,hk,e⟩
    have : k = 0 := by omega
    subst k
    cases e
    exact hy
  · exact fun h => ⟨x,h,0,by decide,.nil _⟩

theorem seed_sub (h : ∀ z, Z z → D x z) (hy : seed D Z i y) : Short D i x y := by
  obtain ⟨z,hz,k,hk,w⟩ := hy
  exact ⟨k+1,by omega,by omega,.step (h z hz) w⟩

theorem Hit.avoid (h : Hit D A j x) (hg : GirthAtLeast D g) (hij : i+j < g)
    (he : ∀ y, A y → ∀ z, Z z → D y z) : ¬ seed D Z i x := by
  obtain ⟨y,hy,k,hk,v⟩ := h
  rintro ⟨z,hz,l,hl,w⟩
  exact hg (k+(l+1)) (by omega) (by omega) x (v.append (.step (he y hy z hz) w))

variable [Fintype V]

theorem seed_front (D : V → V → Prop) (hZ : 0 < cnt Z) : Front D 2 (seed D Z) := by
  constructor
  · rintro x ⟨_,_,_,hk,_⟩
    omega
  · rw [seed_one]; exact hZ
  · rintro i x ⟨y,hy,k,hk,w⟩
    exact ⟨y,hy,k,by omega,w⟩
  · rintro i x y ⟨z,hz,k,hk,w⟩ e
    exact ⟨z,hz,k+1,by omega,w.append (.step e (.nil _))⟩

theorem small_hit (hg : GirthAtLeast D g)
    (hx : S x) {d : ℕ} (hl : ∀ y, S y → ¬A y → d ≤ rowCnt D S y)
    (hs : cnt (fun y => S y ∧ ¬ A y) < g)
    (hi : cnt (fun y => S y ∧ ¬ A y) ≤ i*d) : Hit D A i x := by
  by_contra hn
  let R := fun j y => S y ∧ Near D j x y
  have hR (j) (hj : j ≤ i) : cnt (R j) ≤ cnt (fun y => S y ∧ ¬ A y) :=
    cnt_mono fun y hy => ⟨hy.1,fun ha => hn ⟨y,ha,hy.2.mono hj⟩⟩
  have hb (j) (hj : j ≤ i) : j*d+1 ≤ cnt (R j) := by
    induction j with
    | zero =>
      rw [Nat.zero_mul]
      exact cnt_pos (x := x) ⟨hx,Near.self D 0 x⟩
    | succ j ih =>
      obtain ⟨y,hy,hh⟩ := small_sink hg (R j) ⟨x,hx,Near.self D j x⟩
        ((hR j (by omega)).trans_lt hs)
      have hd := hl y hy.1 fun ha => hn ⟨y,ha,hy.2.mono (by omega)⟩
      have hc : cnt (R j) + rowCnt D S y ≤ cnt (R (j+1)) := by
        apply cnt_disjoint_le (fun z h => ⟨h.1,h.2.mono (Nat.le_succ _)⟩)
          (fun z h => ⟨h.1,hy.2.step h.2⟩)
        exact fun z hz h => hh z hz h.2
      have := ih (by omega)
      rw [Nat.succ_mul]
      omega
  have := hb i le_rfl
  have := hR i le_rfl
  omega

theorem Trap.hit (t : Trap D r S Z) (h : Hyp D g r) (hs : cnt S ≤ r+100)
    (hx : S x) : Hit D (full D S) (back g) x := by
  have := t.few h (fun _ hx => hx) hs
  have := h.large
  have := h.lower
  have := h.upper
  refine small_hit h.girth hx (d := 2) ?_ (by omega) (by unfold back; omega)
  intro y hy hn
  have := t.inside h y hy
  have hh : rowCnt D S y ≠ 1 := fun he => hn ⟨hy,he⟩
  omega

end CH.Reverse
