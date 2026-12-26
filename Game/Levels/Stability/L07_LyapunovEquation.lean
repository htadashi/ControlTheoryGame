import Game.Metadata
import ControlLib.LinearSystems.Stability.DefsStability

World "Stability"
Level 7
Title "A Lyapunov equation"

Introduction "
The test with determinant and trace works for 2×2 matrices only. Lyapunov's method works for every size,
and it does not need the poles.

The idea is to measure the *energy* $V(x) = x^\\top P x$, with a suitable matrix $P$. Along the solutions of
$\\dot x = Ax$, it changes at the rate

$$\\dot V = x^\\top (P A + A^\\top P)\\, x.$$

If $P A + A^\\top P = -Q$ with a positive definite $Q$, then $\\dot V < 0$ for all `x ≠ 0`. This is the
**Lyapunov equation**, and ControlLib calls it `ContinuousLyapunovEquation A P Q`.

Take the mass with $k = c = 1$, and $Q = I$, which Lean writes as `1`. Somebody hands you the matrix

$$
P = \\begin{bmatrix} 3/2 & 1/2 \\\\ 1/2 & 1 \\end{bmatrix}.
$$

Check that it solves the equation. Three remarks:

* `unfold ContinuousLyapunovEquation` replaces the name by its definition, so that you see the equation.
* Two *matrices* are equal if all entries are. An entry has a row and a column, so use `ext i j`.
* `norm_num` accepts theorems in brackets, just like `simp`. Here it needs `Matrix.mul_apply`, which says
  how to compute an entry of a product of matrices.
"

/--
`ContinuousLyapunovEquation A P Q` means `P * A + Aᵀ * P = -Q`.

From ControlLib.
-/
DefinitionDoc LinearSystems.ContinuousLyapunovEquation as "ContinuousLyapunovEquation"

/-- `(M * N) i j = ∑ k, M i k * N k j`: an entry of a product of matrices. -/
TheoremDoc Matrix.mul_apply as "Matrix.mul_apply" in "Matrices"

/-- The matrix $P$ solves the Lyapunov equation for the mass with $k = c = 1$, and $Q = I$. -/
TheoremDoc certificate_equation as "certificate_equation" in "Stability"

open LinearSystems Matrix

/-- The matrix $P$ solves the Lyapunov equation $PA + A^\top P = -I$. -/
Statement certificate_equation :
    ContinuousLyapunovEquation !![0, 1; -1, -1] !![3/2, 1/2; 1/2, 1] 1 := by
  Hint "Look inside the definition: `unfold ContinuousLyapunovEquation`."
  unfold ContinuousLyapunovEquation
  Hint "Compare the matrices entry by entry: `ext i j`."
  ext i j
  Hint "Split into the four entries, with `fin_cases {i} <;> fin_cases {j}`. You can append
  `<;> norm_num [Matrix.mul_apply]` to compute all of them at once."
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply]

Conclusion "
*Finding* `P` takes some work. *Checking* it is pure arithmetic. That is why such a matrix is called a
**certificate**: you do not need to know where it comes from, or trust whoever gives it to you.

With the formula for $\\dot V$ above, your equation says that $\\dot V = -\\|x\\|^2$. This is negative everywhere
except at rest. But that is only half of a certificate. What have you not checked yet about $V$ itself?
"

NewTactic unfold
NewDefinition LinearSystems.ContinuousLyapunovEquation
NewTheorem Matrix.mul_apply
TheoremTab "Matrices"
