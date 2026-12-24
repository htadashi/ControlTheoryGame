import Game.Metadata
import ControlLib.LinearSystems.Controllability.Controllability

World "Controllability"
Level 4
Title "The cart is controllable"

Introduction "
What you just did has a name. Starting from the origin, $n$ steps of $x(t+1) = Ax(t) + Bu(t)$ lead to

$$x = \\sum_{k=0}^{n-1} A^k B\\, u_k,$$

where $u_k$ is the input applied $k$ steps *before the end*. So $u_0$ is the **last** input.

The pair $(A, B)$ is **controllable** if every $x$ can be written in this way. In ControlLib,
`IsControllable A B` means

`∀ x, ∃ u, x = ∑ k, (A ^ k * B) *ᵥ u k`.

It starts with `∀`, so you can use `intro x`, even though the `∀` is hidden inside the definition.

For the cart, the target `x` has the entries `x 0` (position) and `x 1` (velocity). The input
sequence has two vectors with one entry each: `![![last push], ![first push]]`.

At the end, tell `simp` how to expand a sum with two terms: `simp [Fin.sum_univ_two]`.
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
