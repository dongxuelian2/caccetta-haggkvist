module

public import CH.Sampler
public import CH.ShortPaths

/-!
Giving each point of Z an additional m independent copies amounts to
integer vertex weights. Walking in the enlarged graph projects to walking
in the original graph, with the same length.
-/
@[expose] public section

namespace CH.Half
open Finset
open scoped Classical
open Front Reverse Wide

variable {V : Type} [Fintype V] {D R : V → V → Prop} {F : ℕ → V → Prop}
  {m g r d i j k a u b t p : ℕ} {S P Q X : V → Prop}
variable {n v l h e s : ℕ} {Y Z A B : V → Prop} {x y : V}
variable {w z c f' τ H L E : ℕ} {M T U W : V → Prop} {o : V}

def twins (m : ℕ) (D : V → V → Prop) (x y : V × Fin (m+1)) := D x.1 y.1

def copies (m : ℕ) (Z P : V → Prop) (x : V × Fin (m+1)) := P x.1 ∧ (x.2 = 0 ∨ Z x.1)

noncomputable def units (m : ℕ) (Z P : V → Prop) := cnt P + m*cnt (fun y => P y ∧ Z y)

omit [Fintype V] in
theorem twins_girth (m : ℕ) (h : GirthAtLeast D g) : GirthAtLeast (twins m D) g :=
  fun j hj hj' _ w => h j hj hj' _ (w.map Prod.fst (fun _ _ e => e))

theorem copies_size (m : ℕ) (Z P : V → Prop) : cnt (copies m Z P) = units m Z P := by
  rw [← sum_indicator, Fintype.sum_prod_type]
  unfold units
  rw [← sum_indicator, ← sum_indicator, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases hp : P x
  · by_cases hz : Z x
    · simp [copies,hp,hz,Nat.add_comm]
    · simp [copies,hp,hz]
  · simp [copies,hp]

theorem copies_row (m : ℕ) (D : V → V → Prop) (Z P : V → Prop) (v : V × Fin (m+1)) :
    rowCnt (twins m D) (copies m Z P) v = units m Z (fun y => P y ∧ D v.1 y) := by
  rw [← copies_size]
  unfold rowCnt
  congr 1
  ext x
  simp only [copies,twins]
  tauto

theorem units_ge (m : ℕ) (Z P : V → Prop) : cnt P ≤ units m Z P := Nat.le_add_right _ _

theorem units_le (m : ℕ) (Z P : V → Prop) : units m Z P ≤ cnt P + m*cnt Z :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (cnt_mono fun _ h => h.2)) _

theorem units_eq (m : ℕ) (h : ∀ y, P y → ¬Z y) : units m Z P = cnt P := by
  unfold units
  rw [cnt_empty (P := fun y => P y ∧ Z y) (fun y e => h y e.1 e.2)]
  simp

theorem units_hit (m : ℕ) (hp : P x) (hz : Z x) : m ≤ units m Z P := by
  have h := Nat.mul_le_mul_left m (show 1 ≤ cnt (fun y => P y ∧ Z y) from cnt_pos ⟨hp,hz⟩)
  rw [mul_one] at h
  exact h.trans (Nat.le_add_left _ _)

theorem units_order (hg : GirthAtLeast D g) (h : 480 ≤ g)
    (hp : ∃ x, P x) (hw : ∀ x, P x → d ≤ units m Z (fun y => P y ∧ D x y)) :
    (g-25)*d ≤ units m Z P := by
  have hne : ∃ x, copies m Z P x := by
    obtain ⟨x,hx⟩ := hp
    exact ⟨(x,0),hx,Or.inl rfl⟩
  obtain ⟨x,hx,he⟩ := small_row (twins_girth m hg) h hne
  rw [copies_row,copies_size] at he
  exact (Nat.mul_le_mul_left _ (hw x.1 hx.1)).trans he

theorem old_count (A : V × Fin (m+1) → Prop) :
    cnt (fun x => A (x,0)) = cnt (fun y => A y ∧ y.2 = 0) := by
  rw [← sum_indicator, ← sum_indicator, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single (0 : Fin (m+1))]
  · simp
  · intro y _ hy
    simp [hy]
  · simp

theorem extra_count (B : V × Fin (m+1) → Prop)
    (hs : ∀ y, B y → copies m Z P y) :
    cnt B ≤ cnt (fun x => B (x,0)) + m*cnt Z := by
  let T := copies m Z P
  have he := cnt_split T (fun y => y.2 = 0)
  have ht : cnt (fun y => T y ∧ y.2 = 0) = cnt P := by
    rw [← old_count]
    simp [T,copies]
  rw [ht] at he
  have hu : cnt T ≤ cnt P + m*cnt Z := (copies_size ..).trans_le (units_le ..)
  have hm := cnt_mono (P := fun y => B y ∧ ¬y.2 = 0) (Q := fun y => T y ∧ ¬y.2 = 0)
    (fun y h => ⟨hs y h.1,h.2⟩)
  rw [old_count]
  have := cnt_split B (fun y => y.2 = 0)
  omega

theorem units_cut (hg : GirthAtLeast D g) (P Q M X W Z : V → Prop) (m : ℕ)
    (hne : ∃ y, P y) (hu : 1024 ≤ u) (hug : u ≤ g)
    (hr : 0 < r) (ht : 0 < t) (hp : 0 < p)
    (hP : 2*units m Z P + u*r ≤ 2*(g*r))
    (hQ : 32*units m Z Q ≤ u*r) (hM : 32*units m Z M ≤ u*t)
    (hW : 32*units m Z W ≤ u*p)
    (hXM : ∀ x, X x → M x) (hMQ : ∀ x, M x → Q x)
    (hB : ∀ x y, P x → P y → D x y → X y → M x)
    (hC : ∀ x y, P x → P y → D x y → M y → Q x)
    (hplain : ∀ x, P x → ¬ M x → r ≤ units m Z (fun y => P y ∧ D x y))
    (hpen : ∀ x, P x → M x → ¬ X x → t ≤ units m Z (fun y => P y ∧ D x y))
    (htop : ∀ x, P x → X x → (∀ y, P y → D x y → X y) →
      p ≤ units m Z (fun y => (P y ∧ W y) ∧ D x y)) : False := by
  obtain ⟨z,hz⟩ := hne
  apply no_cut_or_descend (twins_girth m hg) (copies m Z P) (copies m Z Q)
    (copies m Z M) (copies m Z X) (copies m Z W) ⟨(z,0),hz,Or.inl rfl⟩
    hu hug hr ht hp (by rwa [copies_size]) (by rwa [copies_size])
    (by rwa [copies_size]) (by rwa [copies_size])
    (fun v hv => ⟨hXM _ hv.1,hv.2⟩) (fun v hv => ⟨hMQ _ hv.1,hv.2⟩)
    (fun x y hx hy e h => ⟨hB _ _ hx.1 hy.1 e h.1,hx.2⟩)
    (fun x y hx hy e h => ⟨hC _ _ hx.1 hy.1 e h.1,hx.2⟩)
  · intro x hx hh
    rw [copies_row]
    exact hplain _ hx.1 (fun h => hh ⟨h,hx.2⟩)
  · intro x hx hm hh
    rw [copies_row]
    exact hpen _ hx.1 hm.1 (fun h => hh ⟨h,hx.2⟩)
  · intro x hx h hh
    have he : (fun y => copies m Z P y ∧ copies m Z W y) =
        copies m Z (fun y => P y ∧ W y) := by
      ext y
      simp only [copies]
      tauto
    rw [he,copies_row]
    exact htop _ hx.1 h.1 (fun y hy e => (hh (y,0) ⟨hy,Or.inl rfl⟩ e).1)

theorem units_block (hg : GirthAtLeast D g) (P Q M X Z : V → Prop) (m : ℕ)
    (hne : ∃ y, P y) (hu : 1024 ≤ u) (hug : u ≤ g)
    (hr : 0 < r) (ht : 0 < t) (hp : 0 < p)
    (hP : 2*units m Z P + u*r ≤ 2*(g*r))
    (hQ : 32*units m Z Q ≤ u*r) (hM : 32*units m Z M ≤ u*t)
    (hX : 32*units m Z X ≤ u*p)
    (hXM : ∀ x, X x → M x) (hMQ : ∀ x, M x → Q x)
    (hB : ∀ x y, P x → P y → D x y → X y → M x)
    (hC : ∀ x y, P x → P y → D x y → M y → Q x)
    (hplain : ∀ x, P x → ¬ M x → r ≤ units m Z (fun y => P y ∧ D x y))
    (hpen : ∀ x, P x → M x → ¬ X x → t ≤ units m Z (fun y => P y ∧ D x y))
    (htop : ∀ x, P x → X x → p ≤ units m Z (fun y => P y ∧ D x y)) : False := by
  apply units_cut hg P Q M X X Z m hne hu hug hr ht hp hP hQ hM hX hXM hMQ hB hC
    hplain hpen
  intro x hx hn hh
  have he : (fun y => (P y ∧ X y) ∧ D x y) = (fun y => P y ∧ D x y) := by
    ext y
    exact ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,hh y e.1 e.2⟩,e.2⟩⟩
  rw [he]
  exact htop _ hx hn

end CH.Half
