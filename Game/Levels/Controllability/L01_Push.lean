import Game.Metadata

World "Controllability"
Level 1
Title "Pushing the cart"

Introduction "
A cart rolls without friction. Its state is $x_k = (p_k, v_k)$, the position and the velocity. In one
time step, the velocity is added to the position, and a push $u_k$ is added to the velocity:

$$
x_{k+1} = \\begin{bmatrix} 1 & 1 \\\\ 0 & 1 \\end{bmatrix} x_k
+ \\begin{bmatrix} 0 \\\\ 1 \\end{bmatrix} u_k.
$$

In Lean, these matrices are `!![1, 1; 0, 1]` and `!![0; 1]`. A vector is written `![p, v]`, and the
product of a matrix with a vector `*ᵥ`. The input is a vector, too, with a single entry: `![u]`.

Check that one step does what we just described. Two vectors are equal if their entries are. So:

1. `ext i` asks you to compare the entries number `i`;
2. `fin_cases i` splits this into the cases `i = 0` and `i = 1` (Lean counts from 0);
3. `simp` computes the matrix products, once for each case.
"

open Matrix

/-- One step of the cart, with a push `u`. -/
Statement (p v u : ℝ) :
    !![1, 1; 0, 1] *ᵥ ![p, v] + !![0; 1] *ᵥ ![u] = ![p + v, v + u] := by
  Hint "Compare the vectors entry by entry: `ext i`."
  ext i
  Hint "There are only two entries: `fin_cases {i}`."
  fin_cases i
  · Hint "This looks messy, but it is just the first entry of both sides. Use `simp`."
    simp
  · Hint (hidden := true) "The second entry works the same way."
    simp

Conclusion "
You will often use `ext i`, `fin_cases i` and `simp` together, to check an equation between concrete
vectors.

Look at the first entry, $p + v$: it does not contain the push. In one step, you cannot choose the
position. Will two steps be enough?
"

NewTactic ext fin_cases simp
NewDefinition Matrix.mulVec
