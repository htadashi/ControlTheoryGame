import Game.Metadata

World "Feedback"
Level 5
Title "The origin is an equilibrium"

Introduction "
If the deviation is zero and nobody heats, it should stay zero. In other words, the origin is an
**equilibrium** of $x_{k+1} = a x_k$.

We write this as

`∀ x : ℝ, x = 0 → a * x = 0`

and read it as: *for every* `x`, *if* `x = 0`, *then* `a * x = 0`.

To prove something for every `x`, take an arbitrary one: `intro x`. To prove an *if … then*, assume
the first part and give it a name: `intro hx`. You can do both at once with `intro x hx`.
"

/-- The origin is an equilibrium of $x_{k+1} = a x_k$. -/
Statement (a : ℝ) : ∀ x : ℝ, x = 0 → a * x = 0 := by
  Hint "Start with `intro x hx`."
  intro x hx
  Hint (hidden := true) "Substitute `{hx}` into the goal, then do the algebra."
  rw [hx]
  ring

Conclusion "
A simulation checks the initial states that you try. Your proof covers all of them, because `intro x`
took an *arbitrary* state: you used nothing about `x` except the assumption `hx`.
"

NewTactic intro
