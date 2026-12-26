import Game.Metadata
import Game.Lib.PosDef

World "Stability"
Level 8
Title "Is it an energy?"

Introduction "
Solving the equation is not enough. An energy $V(x) = x^\\top P x$ must be positive for all $x \\neq 0$.
Otherwise *decreasing* does not mean *approaching rest*. A symmetric matrix `P` with this property is
**positive definite**, written `P.PosDef`.

For symmetric 2×2 matrices there is a simple test, the theorem `posDef_fin_two_iff`:

`!![a, b; b, d].PosDef ↔ 0 < a ∧ 0 < a * d - b * b`

You have all the tools for this one.
"

/--
`P.PosDef` says that `P` is symmetric, and that $x^\top P x > 0$ for all $x \neq 0$.
-/
DefinitionDoc Matrix.PosDef as "PosDef"

/-- `!![a, b; b, d].PosDef ↔ 0 < a ∧ 0 < a * d - b * b` -/
TheoremDoc posDef_fin_two_iff as "posDef_fin_two_iff" in "Matrices"

/-- The certificate $P$ is positive definite. -/
TheoremDoc certificate_posDef as "certificate_posDef" in "Stability"

open Matrix

/-- The certificate $P$ is positive definite. -/
Statement certificate_posDef : (!![3/2, 1/2; 1/2, 1] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  Hint (hidden := true) "Use the test: `rw [posDef_fin_two_iff]`."
  rw [posDef_fin_two_iff]
  Hint (hidden := true) "Split the *and* with `constructor`."
  constructor
  · Hint (hidden := true) "This is about concrete numbers: `norm_num`."
    norm_num
  · Hint (hidden := true) "This is about concrete numbers: `norm_num`."
    norm_num

Conclusion "
So `P` really defines an energy, and by the last level this energy always decreases. All pieces of the
certificate are ready.
"

NewDefinition Matrix.PosDef
NewTheorem posDef_fin_two_iff
TheoremTab "Matrices"
