import Game.Metadata
import ControlLib.LinearSystems.Stability.Continuous.Hurwitz

World "Stability"
Level 1
Title "Reading the poles"

Introduction "
A mass hangs on a spring, with friction. If $x$ consists of its position and its velocity, then for some
values of the parameters

$$
\\dot x = \\begin{bmatrix} 0 & 1 \\\\ -2 & -3 \\end{bmatrix} x.
$$

The matrix is **Hurwitz** if all its eigenvalues, the poles of the system, have a negative real part. In
ControlLib this is called `IsHurwitz`.

For a 2×2 matrix, you do not need to compute the poles. The ControlLib theorem `isHurwitz_fin_two_iff`
says

`IsHurwitz A ↔ 0 < A.det ∧ A.trace < 0`

So `rw` can replace the goal by two conditions, joined by `∧`, which means *and*. To prove an *and*, use
`constructor`. It splits the goal in two, which you then prove one after the other.

Finally, `simp` needs to know how to compute a determinant and a trace. The library has two theorems for 2×2
matrices, which you give to `simp` in brackets:

* `det_fin_two` says `A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0`;
* `trace_fin_two` says `A.trace = A 0 0 + A 1 1`.

Here `A 0 1` is the entry of `A` in row `0` and column `1`. Counting starts at `0`, as for vectors.

The names follow a pattern: `fin_two` means that the indices are in `Fin 2`, that is, `0` and `1`. You find all
theorems in your inventory. Click on one to see what it says.
"

/-- A matrix is *Hurwitz* if all its eigenvalues have a negative real part. From ControlLib. -/
DefinitionDoc LinearSystems.IsHurwitz as "IsHurwitz"

/-- The determinant of a matrix. -/
DefinitionDoc Matrix.det as "det"

/-- The trace of a matrix: the sum of its diagonal entries. -/
DefinitionDoc Matrix.trace as "trace"

/--
`IsHurwitz A ↔ 0 < A.det ∧ A.trace < 0`, for a 2×2 matrix `A`.

From ControlLib.
-/
TheoremDoc LinearSystems.isHurwitz_fin_two_iff as "isHurwitz_fin_two_iff" in "Stability"

/-- `A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0`, for a 2×2 matrix `A`. -/
TheoremDoc Matrix.det_fin_two as "det_fin_two" in "Matrices"

/-- `A.trace = A 0 0 + A 1 1`, for a 2×2 matrix `A`. -/
TheoremDoc Matrix.trace_fin_two as "trace_fin_two" in "Matrices"

open LinearSystems Matrix

/-- All poles of this system have a negative real part. -/
Statement : IsHurwitz !![0, 1; -2, -3] := by
  Hint "Replace the goal by the two conditions: `rw [isHurwitz_fin_two_iff]`."
  rw [isHurwitz_fin_two_iff]
  Hint "The goal is an *and*. Split it with `constructor`."
  constructor
  · Hint "First the determinant: `simp [det_fin_two]`."
    simp [det_fin_two]
  · Hint (hidden := true) "Now the trace: `simp [trace_fin_two]`."
    simp [trace_fin_two]

Conclusion "
The poles are $-1$ and $-2$, but you did not have to know that. The theorem from the library turned a
question about complex numbers into two short computations.
"

NewTactic constructor
NewDefinition LinearSystems.IsHurwitz Matrix.det Matrix.trace
NewTheorem LinearSystems.isHurwitz_fin_two_iff Matrix.det_fin_two Matrix.trace_fin_two
TheoremTab "Stability"
