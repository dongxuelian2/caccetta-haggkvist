module

public import CH.LowCount

/-!
Reweight one successor of each possible exception. If the number of
low rows is close to dg, many rows have degree exactly d.
-/
@[expose] public section

namespace CH.Wide
open Finset
open scoped Classical
open Front Reverse

variable {V : Type} [Fintype V] {D R : V → V → Prop} {F : ℕ → V → Prop}
  {m g r d i j k a u b t p : ℕ} {S P Q X : V → Prop}
variable {A B Z : V → Prop}

theorem representatives (D : V → V → Prop) (P Q : V → Prop)
    (hh : ∀ x, P x → ∃ y, Q y ∧ D x y) :
    ∃ Z, cnt Z ≤ cnt P ∧ ∀ x, P x → ∃ y, Z y ∧ Q y ∧ D x y := by
  have he (x : V) : ∃ y, P x → Q y ∧ D x y := by
    by_cases hx : P x
    · obtain ⟨y,hy⟩ := hh x hx
      exact ⟨y, fun _ => hy⟩
    exact ⟨x,fun h => (hx h).elim⟩
  choose f hf using he
  let Z := fun y => ∃ x, P x ∧ y = f x
  refine ⟨Z,?_,fun x hx => ⟨f x,⟨x,hx,rfl⟩,hf x hx⟩⟩
  have h := rectangle (fun y x => y = f x) Z P (a := 1) (b := 1)
    (fun y hy => cnt_iff.mpr hy) (fun x _ => by
      apply le_trans (cnt_mono (Q := fun y => y = f x) fun _ e => e.2)
      unfold cnt
      have ht : univ.filter (fun y => y = f x) = ({f x} : Finset V) := by ext; simp
      rw [ht,card_singleton])
  simpa only [mul_one] using h

theorem with_exceptions (hg : GirthAtLeast R g) (hs : 240 ≤ g)
    (hne : ∃ x, B x) (hd : 0 < d) (hct : ∀ x, B x → d ≤ rowCnt R B x)
    (hhi : ∀ x, B x → ¬ A x → d+1 ≤ rowCnt R B x) :
    (g-25)*(d+1) ≤ cnt B + cnt A := by
  obtain ⟨Z,hz,hh⟩ := representatives R (fun x => B x ∧ A x) B
    (fun x hx => cnt_iff.mp (hd.trans_le (hct x hx.1)))
  let w := fun y => (1:ℝ) + if Z y then 1 else 0
  have hw (y) : 0 < w y := by unfold w; split <;> norm_num
  have he (P : V → Prop) :
      mass w P = (cnt P:ℝ) + (cnt (fun y => P y ∧ Z y):ℝ) := by
    rw [← cnt_real,← cnt_real]
    unfold mass
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    by_cases hy : P y <;> simp [hy,w]
  obtain ⟨x,hx,hx'⟩ := valid_25 hs R w hg hw B hne
  rw [he,he] at hx'
  have h1 : d+1 ≤ cnt (fun y => B y ∧ R x y) + cnt (fun y => (B y ∧ R x y) ∧ Z y) := by
    by_cases ha : A x
    · obtain ⟨y,hy,hb,e⟩ := hh x ⟨hx,ha⟩
      exact Nat.add_le_add (hct x hx) (cnt_pos (x := y) ⟨⟨hb,e⟩,hy⟩)
    exact (hhi x hx ha).trans (Nat.le_add_right _ _)
  have h2 : cnt (fun y => B y ∧ Z y) ≤ cnt A :=
    (cnt_mono fun _ e => e.2).trans (hz.trans (cnt_mono fun _ e => e.2))
  have h3 : ((g-25:ℕ):ℝ) = (g:ℝ)-25 := by
    rw [Nat.cast_sub (show 25 ≤ g by omega)]
    norm_num
  rw [← h3] at hx'
  have h4 : (g-25)*(cnt (fun y => B y ∧ R x y) + cnt (fun y => (B y ∧ R x y) ∧ Z y)) ≤
      cnt B + cnt (fun y => B y ∧ Z y) := by exact_mod_cast hx'
  exact (Nat.mul_le_mul_left _ h1).trans (h4.trans (Nat.add_le_add_left h2 _))

theorem Thin.at_min (u : Thin D R S B Z m d) (h : Little D S m g r d)
    {E : ℕ} (he : cnt (low D S m) ≤ g*d + E) :
    g ≤ cnt (atMin D S d) + E + 100000*m^17 := by
  have hs := u.sample
  have hd := h.upper_d
  have := h.lo
  have := h.toScale.gap 16 32 (by decide)
  have := h.toScale.jump 16 (by decide)
  have hm := h.toScale.mp
  have hh (x) : cnt (R x) ≤ rowCnt R B x := cnt_mono fun y e => ⟨u.step x y e,e⟩
  have hb := with_exceptions (u.jump.girth h.girth) (by omega) (h.ne_low.imp u.contains)
    h.pos (fun x hx => (u.rows x hx).trans (hh x))
      (fun x hx hn => (u.better x hx hn).trans (hh x))
  have hl : (cnt Z+25)*(d+1) ≤ 55011*m^17 :=
    calc
      _ ≤ 5001*m^16*(11*m) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  have := cnt_cover u.cover
  have := h.toScale.gap 16 17 (by decide)
  rw [Nat.sub_sub,Nat.sub_mul,Nat.mul_succ] at hb
  omega

end CH.Wide
