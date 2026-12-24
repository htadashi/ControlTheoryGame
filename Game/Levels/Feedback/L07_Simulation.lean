import Game.Metadata

World "Feedback"
Level 7
Title "Two steps of simulation"

Introduction "
So far we looked at a single step. A whole **trajectory** is a function `x : ℕ → ℝ`: it takes a time
`t` and returns the state `x t`. (Lean writes `x t`, not `x(t)`.)

The dynamics are now a hypothesis that holds at every time:

`hx : ∀ t, x (t + 1) = a * x t`

To use it at one particular time, write that time after its name. For instance, `hx 0` says that
`x (0 + 1) = a * x 0`, and Lean knows that `0 + 1` is `1`.

Simulate two steps, going back from `x 2` to the initial state.
"

/-- Two steps of the system $x(t+1) = a\,x(t)$. -/
Statement (a : ℝ) (x : ℕ → ℝ) (hx : ∀ t, x (t + 1) = a * x t) : x 2 = a * (a * x 0) := by
  Hint "Express `x 2` through `x 1`, with `rw [{hx} 1]`."
  rw [hx 1]
  Hint (hidden := true) "One more step back: `rw [{hx} 0]`."
  rw [hx 0]

Conclusion "
Compare with the equilibrium level:

* a `∀` in the *goal* is a challenge: you must handle every value, so you use `intro`;
* a `∀` in a *hypothesis* is a gift: you pick the value you need, as in `hx 1`.
"
