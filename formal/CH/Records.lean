module

public import CH.Almost

/-!
Record minima for the adjusted prefix counts. The fractional term in
the slope forces three consecutive integer equalities.
-/
@[expose] public section

namespace CH.Wide
open Finset
open scoped Classical
open Front Reverse

variable {V : Type} [Fintype V] {D R : V → V → Prop} {F : ℕ → V → Prop}
  {m g r d i j k a u b t p : ℕ} {S P Q X : V → Prop}
variable {n v l h e s : ℕ} {Y Z A B : V → Prop} {x y : V}
variable {E z : ℕ} {C : V → Prop}

def spanLen (m : ℕ) := 10000*m^30
def earlyLimit (m : ℕ) := 6*spanLen m

theorem Scale.early_time (c : Scale m g r) :
    100*(initLen m + buffer m + 50*m+10) ≤ spanLen m ∧
    earlyLimit m + 100 ≤ margin m ∧ 1000*margin m ≤ g := by
  have := c.times
  have := c.short_times
  have := c.gap 29 30 (by decide)
  have := c.jump 30 (by decide)
  have := c.mp
  unfold earlyLimit spanLen margin
  omega

structure Bottom (F : ℕ → V → Prop) (m a v : ℕ) : Prop where
  lo : spanLen m ≤ v
  hi : v ≤ earlyLimit m
  trough : ∀ k ≤ v, 10*cnt (F v) ≤ 10*cnt (F (v-k))+10*(k*a)+k

variable (o : Opt D m g r a d) (f : CloseList D R F m g r a)
include o f

theorem bottom_exists (hn : 2*spanLen m ≤ n) (hn' : n ≤ earlyLimit m) :
    ∃ v, Bottom F m a v ∧ v ≤ n ∧ n ≤ v+600*m^30 := by
  let W := fun i => 10*cnt (F i)+10*((n-i)*a)+(n-i)
  have hne : (range (n+1)).Nonempty := ⟨n,mem_range.mpr (by omega)⟩
  obtain ⟨v,hv,hw⟩ := exists_min_image (range (n+1)) W hne
  have hv' : v ≤ n := Nat.le_of_lt_succ (mem_range.mp hv)
  have ht := o.toSetting.toScale.early_time
  have he := hw n (mem_range.mpr (by omega))
  have hlo := f.lower v (by omega)
  have hu := f.upper n (by omega) (by omega)
  have hgap : n ≤ v+600*m^30 := by
    unfold W at he
    rw [Nat.sub_self,zero_mul] at he
    have hh : (n-v)*a + v*a = n*a := by rw [← add_mul,Nat.sub_add_cancel hv']
    omega
  refine ⟨v,⟨by unfold spanLen at *; omega, by omega,?_⟩,hv',hgap⟩
  intro k hk
  have hp := hw (v-k) (mem_range.mpr (by omega))
  have heq : n-(v-k) = n-v+k := by omega
  unfold W at hp
  rw [heq,add_mul] at hp
  omega

theorem early_size (hi : i ≤ earlyLimit m) :
    cnt (F i) ≤ (earlyLimit m+1)*r := by
  have c := o.toSetting.toScale
  have htime := c.early_time
  have hlim : 2 ≤ earlyLimit m := by unfold earlyLimit; omega
  have ht := f.upper (earlyLimit m) hlim (by omega)
  have := f.book.front.cnt_le hi
  have := Nat.mul_le_mul_left (earlyLimit m) (show a ≤ r by have := o.split; omega)
  have := c.short_times
  have := c.lower
  rw [Nat.succ_mul (earlyLimit m) r]
  omega

theorem bottom_history (h : Bottom F m a v) :
    History F g r v (window m+6) (g/4) (cost m) 0 := by
  have c := o.toSetting.toScale
  have ht := c.early_time
  have hl := c.times
  have h0 := h.lo
  have hd := o.dp
  have hr := o.split
  unfold initLen at ht hl
  refine ⟨by omega,place (early_size o f h.hi) (by omega),?_,?_⟩
  · have h1 : (window m+6)*cost m ≤ buffer m := by
      have := c.gap 25 29 (by decide)
      have := c.jump 25 (by decide)
      have h2 : (window m+6)*cost m = 10000*m^25+60000*m := by unfold window cost; ring
      unfold buffer
      omega
    omega
  intro k hk
  have h1 := h.trough k (by omega)
  have h2 := f.book.front.size_tail v k
  have h3 : k*(a+1) ≤ k*r := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_succ] at h3
  omega

theorem bottom_eligible (h : Bottom F m a v) (hs : s ≤ 3) :
    Eligible F m g r (v-s) := by
  have c := o.toSetting.toScale
  have ht := c.early_time
  have hl := c.times
  have hh := bottom_history o f h
  have hp := hh.pos
  have h1 := hh.lower o.toSetting f.book c.early (show s ≤ window m+6 by omega)
  apply eligible_of_suffix c (by omega)
    (place (early_size o f ((Nat.sub_le _ _).trans h.hi)) (by omega))
  intro k hk
  have := hh.tail (s+k) (by omega)
  have := f.book.front.size_tail v (s+k)
  have he := f.book.front.size_tail (v-s) k
  rw [Nat.sub_sub] at he
  have h2 := Nat.mul_le_mul_right (cost m) hs
  have hsum : (s+k)*r = s*r+k*r := add_mul _ _ _
  omega

structure Selected (D : V → V → Prop) (F : ℕ → V → Prop) (m g r a j : ℕ) : Prop where
  lo : spanLen m ≤ j+2
  hi : j+2 ≤ earlyLimit m
  left : Achieves D F m g r a (j-1)
  mid : Achieves D F m g r a j
  right : Achieves D F m g r a (j+1)
  slope : ∀ k ≤ j, cnt (tailSet F j k) ≤ k*r

theorem select_bottom (h : Bottom F m a (j+2)) : Selected D F m g r a j := by
  have ht := o.toSetting.toScale.early_time
  have h1 := h.lo
  have hpos : 1 ≤ j := by omega
  have h2 : Eligible F m g r (j-1) := by
    simpa only [show j+2-3 = j-1 by omega] using
      bottom_eligible o f h (show 3 ≤ 3 by decide)
  have h3 : Eligible F m g r j := by
    simpa only [Nat.add_sub_cancel] using bottom_eligible o f h (show 2 ≤ 3 by decide)
  have h4 : Eligible F m g r (j+1) := by
    simpa only [show j+2-1 = j+1 by omega] using bottom_eligible o f h (show 1 ≤ 3 by decide)
  have e1 := o.safe R F _ f.book h2
  have e2 := o.safe R F _ f.book h3
  have e3 := o.safe R F _ f.book h4
  have h5 := size_next f.book.front (j-1)
  have h6 := size_next f.book.front j
  have h7 := size_next f.book.front (j+1)
  have he := h.trough 3 (by omega)
  rw [show j+2-3 = j-1 by omega] at he
  change cnt (layer F (j+2)) + cnt (F (j+1)) = cnt (F (j+2)) at h7
  change a ≤ cnt (layer F (j+2)) at e3
  rw [Nat.sub_add_cancel hpos] at e1 h5
  refine ⟨h.lo,h.hi,⟨h2,by rw [Nat.sub_add_cancel hpos]; omega⟩,⟨h3,by omega⟩,
    ⟨h4,show cnt (layer F (j+2)) = a by omega⟩,?_⟩
  intro k hk
  by_cases h0 : k = 0
  · subst k
    have hh := f.book.front.size_tail j 0
    simp only [Nat.sub_zero] at hh
    omega
  have hh := h.trough (k+2) (by omega)
  rw [show j+2-(k+2) = j-k by omega,add_mul] at hh
  have := f.book.front.size_tail j k
  have hlt : k*(a+1) ≤ k*r := Nat.mul_le_mul_left _ (by have := o.split; have := o.dp; omega)
  rw [Nat.mul_succ] at hlt
  omega

theorem selected_pair :
    ∃ i j, Selected D F m g r a i ∧ Selected D F m g r a j ∧ i+spanLen m ≤ j := by
  have ht := o.toSetting.toScale.early_time
  obtain ⟨v,hv,hu,_⟩ := bottom_exists o f (n := 2*spanLen m) le_rfl
    (by unfold earlyLimit; omega)
  obtain ⟨w,hw,_,hl⟩ := bottom_exists o f (n := 5*spanLen m)
    (by omega) (by unfold earlyLimit; omega)
  have := hv.lo
  have := hw.lo
  have h1 := select_bottom o f (j := v-2) (by rwa [Nat.sub_add_cancel (show 2 ≤ v by omega)])
  have h2 := select_bottom o f (j := w-2) (by rwa [Nat.sub_add_cancel (show 2 ≤ w by omega)])
  exact ⟨_,_,h1,h2,by unfold spanLen at *; omega⟩

end CH.Wide
