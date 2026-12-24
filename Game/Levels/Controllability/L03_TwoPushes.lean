import Game.Metadata

World "Controllability"
Level 3
Title "Two pushes"

Introduction "
The cart is at rest at the origin. A first push `u₀` brings it to the state `![0, u₀]`: it moves, but
is still at the origin. Then comes a second push `u₁`.

Show that two pushes suffice to reach **any** position `p` with **any** velocity `v`.

Find the pushes on paper first. After the second step, the position is $u_0$ and the velocity
is $u_0 + u_1$.

Supply both values at once, separated by a comma: `use …, …`.
"

open Matrix

/-- Two pushes take the cart from rest to any state. -/
Statement (p v : ℝ) :
    ∃ u₀ u₁ : ℝ, !![1, 1; 0, 1] *ᵥ ![0, u₀] + !![0; 1] *ᵥ ![u₁] = ![p, v] := by
  Hint "Solve $u_0 = p$ and $u_0 + u_1 = v$."
  Hint (hidden := true) "Type `use p, v - p`."
  use p, v - p
  Hint (hidden := true) "Check the two entries as in the previous level."
  ext i
  fin_cases i <;> simp

Conclusion "
One input, two states, two steps. The first push fixes the position, and the second corrects the
velocity.
"
