import Game.Metadata

World "Controllability"
Level 2
Title "Pushing the cart"

Introduction "
Now you may push the cart. A push `u` is added to the velocity, but does not change the position right
away:

$$
x_{k+1} = \\begin{bmatrix} 1 & 1 \\\\ 0 & 1 \\end{bmatrix} x_k
+ \\begin{bmatrix} 0 \\\\ 1 \\end{bmatrix} u_k.
$$

In Lean, the input matrix is `!![0; 1]`, and the input is a vector with one entry, `![u]`.

Last time you typed `simp` once per entry. You can write `fin_cases i <;> simp` instead: the symbol
`<;>` runs the second tactic on *every* goal that the first one creates.
"

open Matrix

/-- One step of the cart with a push `u`. -/
Statement (p v u : ℝ) :
    !![1, 1; 0, 1] *ᵥ ![p, v] + !![0; 1] *ᵥ ![u] = ![p + v, v + u] := by
  Hint (hidden := true) "Start with `ext i`, as before."
  ext i
  Hint "Try `fin_cases {i} <;> simp`."
  fin_cases i <;> simp

Conclusion "
Look at the first entry, $p + v$: it does not contain the push. In one step, you cannot choose the
position. Will two steps be enough?
"

NewHiddenTactic «<;>»
