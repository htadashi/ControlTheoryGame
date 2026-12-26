import Game.Metadata

World "Controllability"
Level 2
Title "Two pushes"

Introduction "
The cart starts at rest at the origin, $x_0 = 0$. You may push it twice:

$$x_1 = A\\, x_0 + B\\, u_0, \\qquad x_2 = A\\, x_1 + B\\, u_1.$$

Can you reach **every** state `z` in this way? Substitute the first equation into the second, and you
get the goal:

`∀ z, ∃ u₀ u₁, z = A *ᵥ (A *ᵥ 0 + B *ᵥ u₀) + B *ᵥ u₁`

where `A` and `B` are the matrices of the cart.

**Vectors are functions.** In Lean, a vector is a function from indices to numbers. The type
`Fin 2 → ℝ` of the target `z` says that it takes an index, `0` or `1`, and returns a real number. So
`z 0` is the position, and `z 1` is the velocity. (In the previous world, `x 1` was the state at *time*
`1`. Here, the number selects a *coordinate*.)

Find the pushes on paper first. After two steps, the position is $u_0$ and the velocity is $u_0 + u_1$.

Then supply both inputs at once, separated by a comma: `use ![…], ![…]`. The brackets are needed because
an input is a vector, too: `z 0` is a number, but `![z 0]` is a vector with one entry.

**A shortcut.** Last time you typed `simp` once per entry. You can write `fin_cases i <;> simp` instead:
the symbol `<;>` runs the second tactic on *every* goal that the first one creates.
"

/-- Two pushes take the cart from the origin to any state. -/
TheoremDoc cart_two_pushes as "cart_two_pushes" in "Control"

open Matrix

/-- Two pushes take the cart from the origin to any state. -/
Statement cart_two_pushes : ∀ z : Fin 2 → ℝ, ∃ u₀ u₁ : Fin 1 → ℝ,
    z = !![1, 1; 0, 1] *ᵥ (!![1, 1; 0, 1] *ᵥ 0 + !![0; 1] *ᵥ u₀) + !![0; 1] *ᵥ u₁ := by
  Hint "Take an arbitrary target state: `intro z`."
  intro z
  Hint "The pushes must satisfy $u_0 = z_0$ and $u_0 + u_1 = z_1$. Supply them with `use`."
  Hint (hidden := true) "Type `use ![{z} 0], ![{z} 1 - {z} 0]`."
  use ![z 0], ![z 1 - z 0]
  Hint (hidden := true) "Compare the entries: `ext i`."
  ext i
  Hint (hidden := true) "Try `fin_cases {i} <;> simp`."
  fin_cases i <;> simp

Conclusion "
One input, two states, two steps. The first push fixes the position, and the second corrects the
velocity.

This result is now in your inventory as `cart_two_pushes`. You will need it again soon.
"

NewHiddenTactic «<;>»
TheoremTab "Control"
