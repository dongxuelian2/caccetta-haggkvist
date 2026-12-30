module

public import CH.AllAncestors

/-!
The final two disjoint sets together have strictly more than (g−1)r
vertices. No asymptotic notation is used in the argument.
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
omit [Fintype V] in
theorem cross_exit (h : ∀ v w, S v → D v w → S w ∨ Z w)
    (hx : S x) (hy : ¬ S y) (w : Walk D k x y) :
    ∃ z, Z z ∧ ∃ n, n < k ∧ Walk D n z y := by
  induction w with
  | nil => exact (hy hx).elim
  | @step n x z y e hw ih =>
    rcases h x z hx e with hz|hz
    · obtain ⟨v,hv,l,hl,w⟩ := ih hz hy
      exact ⟨v,hv,l,by omega,w⟩
    exact ⟨z,hz,n,by omega,hw⟩

theorem Pair.impossible (p : Pair D R F m g r a d i j) : False := by
  let U := fun x => F (j-1) x ∧ Hit D (minimumRows D F j d) (j-i) x
  let W := seed D (layer F j) (g-(j-i))
  have ht := p.times
  have hnext (v w) (hv : layer F j v) (e : D v w) : layer F j w ∨ layer F (j+1) w :=
    (p.list.book.sealed_next (Or.inl (by omega : 2 ≤ j))
      (all_sealed p.toOpt p.list p.last.left (by omega) hv) e).imp_left sealed_layer
  have hdis (x) (hx : U x) (hx' : W x) : False := by
    obtain ⟨v,hv,k,hk,w⟩ := hx'
    obtain ⟨z,hz,l,hl,hw⟩ := cross_exit hnext hv (fun e => e.2 hx.1) w
    obtain ⟨y,hy,t,ht',wy⟩ := hx.2
    have hhit := all_exits p.toOpt p.list p.last.mid hy hz
    exact p.girth (t+(l+1)) (by omega) (by omega) _ (wy.append (.step hhit hw))
  have hh : cnt U + cnt W ≤ cnt (fun _ : V => True) :=
    cnt_disjoint_le (fun _ _ => trivial) (fun _ _ => trivial) hdis
  rw [show cnt (fun _ : V => True) = Fintype.card V by simp [cnt]] at hh
  have h1 : (g-1)*d+(j-i-1)*a < cnt U := p.exact_ancestors
  have h2 : (g-(j-i))*a ≤ cnt W :=
    final_start p.toOpt p.list p.last (by omega)
  have h3 : (g-1)*r = (g-1)*d+((j-i-1)*a+(g-(j-i))*a) := by
    rw [← add_mul,show j-i-1+(g-(j-i)) = g-1 by omega,← mul_add,add_comm d a,p.split]
  have := p.size
  omega

theorem Setting.order [Nonempty V] (c : Setting D m g r) : (g-1)*r < Fintype.card V := by
  by_contra! h
  obtain ⟨a,d,R,F,j,o,q,ha⟩ := optimum c h
  obtain ⟨R',F',f⟩ := close_list o q ha
  obtain ⟨i,j,h1,h2,h3⟩ := selected_pair o f
  exact (show Pair D R' F' m g r a d i j from ⟨o,f,h1,h2,h3⟩).impossible

end CH.Wide
