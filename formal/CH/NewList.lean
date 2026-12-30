module

public import CH.Trial
public import CH.ReachMin

/-!
Restart the expansion at a set S with a specified set Z of exits.
Only the outgoing rows on S may lose edges.
-/
@[expose] public section

namespace CH.Wide
open Finset
open scoped Classical
open Front Reverse

variable {V : Type} [Fintype V] {D R : V → V → Prop} {F : ℕ → V → Prop}
  {m g r d i j k a u b t p : ℕ} {S P Q X : V → Prop}
variable {n v l h e s : ℕ} {Y Z A B : V → Prop} {x y : V}

def restrictOut (D : V → V → Prop) (S Z : V → Prop) (x y : V) :=
  D x y ∧ (S x → S y ∨ Z y)

def fresh (D : V → V → Prop) (S Z : V → Prop) (i : ℕ) (x : V) :=
  1 ≤ i ∧ (S x ∨ seed (restrictOut D S Z) Z (i-1) x)

omit [Fintype V] in
theorem fresh_one (D : V → V → Prop) (S Z : V → Prop) : fresh D S Z 1 = S := by
  ext x
  constructor
  · rintro ⟨_,h|⟨_,_,_,hk,_⟩⟩
    · exact h
    omega
  exact fun h => ⟨le_rfl,Or.inl h⟩

omit [Fintype V] in
theorem fresh_two (D : V → V → Prop) (S Z : V → Prop) :
    fresh D S Z 2 = (fun x => S x ∨ Z x) := by
  ext x
  change (1 ≤ 2 ∧ (S x ∨ seed (restrictOut D S Z) Z 1 x)) ↔ _
  rw [seed_one]
  exact and_iff_right (by decide)

theorem fresh_book (c : Setting D m g r) (hne : ∃ x, S x)
    (hrow : ∀ x, S x → r-width m ≤ rowCnt D (fun y => S y ∨ Z y) x) :
    Book D (restrictOut D S Z) (fresh D S Z) m r := by
  constructor
  · constructor
    · rintro _ ⟨h,_⟩
      omega
    · rw [fresh_one]
      exact cnt_iff.mpr hne
    · rintro i x ⟨hi,hx⟩
      refine ⟨by omega,hx.imp_right ?_⟩
      rintro ⟨z,hz,k,hk,h⟩
      exact ⟨z,hz,k,by omega,h⟩
    rintro i x y ⟨hi,hx|⟨z,hz,k,hk,h⟩⟩ e
    · rcases e.2 hx with hy|hy
      · exact ⟨by omega,Or.inl hy⟩
      exact ⟨by omega,Or.inr ⟨y,hy,0,by omega,.nil _⟩⟩
    exact ⟨by omega,Or.inr ⟨z,hz,k+1,by omega,h.append (.step e (.nil _))⟩⟩
  · exact fun _ _ h => h.1
  · rw [fresh_one]
    exact fun _ _ hn e => ⟨e,fun hx => (hn hx).elim⟩
  intro x
  by_cases hx : S x
  · exact (hrow x hx).trans (cnt_mono fun _ e => ⟨e.2,fun _ => e.1⟩)
  exact (Nat.sub_le _ _).trans ((c.deg x).trans
    (cnt_mono fun _ e => ⟨e,fun h => (hx h).elim⟩))

omit [Fintype V] in
theorem beyond (h : fresh D S Z i x) (hn : ¬S x) :
    ∃ z, Z z ∧ ∃ k, k+2 ≤ i ∧ Walk D k z x := by
  obtain ⟨z,hz,k,hk,w⟩ := h.2.resolve_left hn
  exact ⟨z,hz,k,by omega,w.map id (fun _ _ e => e.1)⟩

omit [Fintype V] in
theorem last_arc (h : Walk D k x y) (hk : 0 < k) :
    ∃ z, D z y ∧ Walk D (k-1) x z := by
  obtain ⟨v,h1,h2,he⟩ := h.vertices
  have e := he (k-1) (by omega)
  rw [show k-1+1 = k by omega,h2] at e
  have hw := segment he 0 (k-1) (by omega)
  rw [zero_add,h1] at hw
  exact ⟨v (k-1),e,hw⟩

def Consecutive (D : V → V → Prop) (F : ℕ → V → Prop) : Prop :=
  ∀ i, 2 ≤ i → ∀ y, layer F (i+1) y → ∃ x, layer F i x ∧ D x y

theorem fresh_consecutive (q : Book D (restrictOut D S Z) (fresh D S Z) m r) :
    Consecutive D (fresh D S Z) := by
  intro i hi y hy
  have hn : ¬ fresh D S Z i y := by simpa only [Nat.add_sub_cancel] using hy.2
  have hns : ¬ S y := fun h => hn ⟨by omega,Or.inl h⟩
  obtain ⟨z,hz,k,hk,w⟩ := hy.1.2.resolve_left hns
  have hk' : 0 < k := by
    by_contra! h
    have hk0 : k = 0 := by omega
    subst k
    cases w
    exact hn ⟨by omega,Or.inr ⟨_,hz,0,by omega,.nil _⟩⟩
  obtain ⟨x,e,hw⟩ := last_arc w hk'
  refine ⟨x,⟨⟨by omega,Or.inr ⟨z,hz,k-1,by omega,hw⟩⟩,?_⟩,e.1⟩
  exact fun hx => hn (q.front.prior (j := i) (k := 0) hx e)

theorem restart (c : Setting D m g r) (hne : ∃ x, S x)
    (hrow : ∀ x y, S x → D x y → S y ∨ Y y)
    (hZY : ∀ y, Z y → Y y) (hsmall : cnt Y ≤ cnt Z + width m) :
    Book D (restrictOut D S Z) (fresh D S Z) m r := by
  apply fresh_book c hne
  intro x hx
  have h : cnt (D x) ≤ rowCnt D (fun y => S y ∨ Z y) x + cnt (fun y => Y y ∧ ¬Z y) := by
    apply cnt_cover
    intro y e
    rcases hrow x y hx e with a|a
    · exact Or.inl ⟨Or.inl a,e⟩
    by_cases hz : Z y
    · exact Or.inl ⟨Or.inr hz,e⟩
    exact Or.inr ⟨a,hz⟩
  have := cnt_sub Y Z hZY
  have := c.deg x
  omega

theorem Scale.short_times (c : Scale m g r) :
    2*m^19 ≤ width m ∧ 2*fee m + 10*m + width m ≤ buffer m ∧
    buffer m ≤ m^30 ∧ 10^10*m^30 ≤ g := by
  have := c.gap 19 23 (by decide)
  have := c.gap 23 29 (by decide)
  have := c.gap 29 30 (by decide)
  have := c.gap 30 32 (by decide)
  have := c.lo
  have := c.jump 19 (by decide)
  have := c.gap 4 19 (by decide)
  unfold fee width buffer
  omega

theorem fresh_start (c : Scale m g r) (ha : a ≤ r)
    (hl : r ≤ cnt S + 2*fee m) (hz : r ≤ cnt Z+10*m+width m)
    (hd : ∀ x, S x → ¬ Z x) :
    a ≤ cnt (fresh D S Z 1)+buffer m ∧
    2*a ≤ cnt (fresh D S Z 2)+buffer m := by
  have := c.short_times
  rw [fresh_one,fresh_two,cnt_disjoint S Z hd]
  omega

end CH.Wide
