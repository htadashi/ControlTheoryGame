import Game.Metadata

World "Controllability"
Level 1
Title "A rolling cart"

Introduction "
A cart rolls without friction, with position $p$ and velocity $v$. After one time unit, the position
is $p + v$, and the velocity is unchanged:

$$
\\begin{bmatrix} 1 & 1 \\\\ 0 & 1 \\end{bmatrix} \\begin{bmatrix} p \\\\ v \\end{bmatrix}
= \\begin{bmatrix} p + v \\\\ v \\end{bmatrix}.
$$

In Lean, the matrix is `!![1, 1; 0, 1]`, the vector is `![p, v]`, and their product is written `*ᵥ`.

Two vectors are equal if their entries are. So:

1. `ext i` asks you to compare the entries number `i`;
2. `fin_cases i` splits this into the cases `i = 0` and `i = 1` (Lean counts from 0);
3. `simp` computes the matrix product, once for each case.
"

open Matrix

/-- One step of the rolling cart. -/
Statement (p v : ℝ) : !![1, 1; 0, 1] *ᵥ ![p, v] = ![p + v, v] := by
  Hint "Compare the vectors entry by entry: `ext i`."
  ext i
  Hint "There are only two entries: `fin_cases {i}`."
  fin_cases i
  · Hint "This looks messy, but it is just the first entry of the product. Use `simp`."
    simp
  · Hint (hidden := true) "The second entry works the same way."
    simp

Conclusion "
You will often use `ext i`, `fin_cases i` and `simp` together, to check an equation between
concrete vectors.
"

NewTactic ext fin_cases simp
NewDefinition Matrix.mulVec
