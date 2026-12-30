module

public import CH.Products
public import Mathlib.Tactic.FinCases

/-!
The strict matrix-only dimension claim fails in the first triangle test at r=2.
This is not a graph counterexample.
-/
@[expose] public section

namespace CH.Trace
open Matrix Finset
open scoped Classical
noncomputable section

def exampleFour (X : Mat 2) : Mat 4 :=
  let x := X 0 0
  let z := X 0 1
  let w := X 1 0
  let y := X 1 1
  !![ x, z, x, 0
    ; -w, y, 0, y
    ; -2*x-4*y/3, 0, -x-y, x
    ; 0, -4*x/3-2*y, 2*y/3, -x-y ]

def exampleLinear : Mat 2 →ₗ[ℝ] Mat 4 where
  toFun := exampleFour
  map_add' X Y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [exampleFour] <;> ring
  map_smul' t X := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [exampleFour] <;> ring

theorem example_one (X : Mat 2) :
    trace (exampleFour X) = -trace X := by
  simp [trace, exampleFour, Fin.sum_univ_succ]
  ring

theorem example_two (X Y : Mat 2) :
    trace (exampleFour X * exampleFour Y) = -trace (X * Y) := by
  simp [trace, exampleFour, Matrix.mul_apply, Fin.sum_univ_succ]
  ring

set_option maxHeartbeats 2400000 in
theorem example_three (X Y Z : Mat 2) :
    trace (exampleFour X * (exampleFour Y * exampleFour Z)) = -trace (X * (Y * Z)) := by
  simp [trace, exampleFour, Matrix.mul_apply, Fin.sum_univ_succ]
  ring

theorem strict_trace_bound_fails : Reverses 4 exampleLinear := by
  intro xs hl hu
  match xs with
  | [] => simp at hl
  | [X] => simpa [exampleLinear] using example_one X
  | [X,Y] => simpa [exampleLinear] using example_two X Y
  | [X,Y,Z] => simpa [exampleLinear] using example_three X Y Z
  | _::_::_::_::_ => simp at hu; omega

end
end CH.Trace
