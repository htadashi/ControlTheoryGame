import Game.Metadata
import ControlLib.LinearSystems.Controllability.Controllability

World "Controllability"
Level 4
Title "The cart is controllable"

Introduction "
What you just did has a name. Starting from $x_0 = 0$, $n$ steps of $x_{k+1} = A x_k + B u_k$ lead to

$$x_n = \\sum_{k=0}^{n-1} A^k B\\, u_{n-1-k}.$$

The pair $(A, B)$ is **controllable** if every state can be reached in this way. In ControlLib,
`IsControllable A B` means

`∀ x, ∃ u, x = ∑ k, (A ^ k * B) *ᵥ u k`.

**Careful:** ControlLib numbers the inputs *backwards*, to make this sum simpler. Its `u k` is our
$u_{n-1-k}$. For the cart, `u 0` is the last push $u_1$, and `u 1` is the first push $u_0$.

The definition starts with `∀ x`, so you can use `intro x`, even though you do not see the `∀` in the goal.

For the cart, the target `x` has the entries `x 0` (position) and `x 1` (velocity). The input
sequence has two vectors with one entry each: `![![last push], ![first push]]`, that is, $u_1$ and then $u_0$.

**A new fact for `simp`.** The definition contains a sum `∑ k`, which you have not met in Lean yet. For
two steps, it is just the term for `k = 0` plus the term for `k = 1`. This is a theorem in Lean's
library, called `Fin.sum_univ_two`:

`∑ k : Fin 2, f k = f 0 + f 1`

Here `Fin 2` is the set of indices `0` and `1`. You find the theorem in your inventory, under
*Theorems*.

To give `simp` an extra fact, put it in brackets, as you did with `rw`: `simp [Fin.sum_univ_two]`.
"

open LinearSystems Matrix

/-- The cart is controllable. -/
Statement cart_controllable :
    IsControllable (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) !![0; 1] := by
  Hint "Take an arbitrary target state: `intro x`."
  intro x
  Hint "Supply the pushes from the previous level, the last one first. The position is `{x} 0` and the
  velocity is `{x} 1`."
  Hint (hidden := true) "Type `use ![![{x} 1 - {x} 0], ![{x} 0]]`."
  use ![![x 1 - x 0], ![x 0]]
  Hint (hidden := true) "Compare the entries, starting with `ext i`."
  ext i
  Hint "Split into the two entries and simplify, as before. This time, `simp` also needs the theorem
  `Fin.sum_univ_two` to expand the sum."
  Hint (hidden := true) "Use `fin_cases {i} <;> simp [Fin.sum_univ_two]`."
  fin_cases i <;> simp [Fin.sum_univ_two]

Conclusion "
This is the textbook definition, not a simplified version for this game, and you proved it by
constructing the inputs explicitly.

The result is now in your inventory as `cart_controllable`. You will need it again soon.
"

NewDefinition LinearSystems.IsControllable
NewTheorem Fin.sum_univ_two
TheoremTab "Vectors"
