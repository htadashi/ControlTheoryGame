import Game.Metadata

World "Feedback"
Level 7
Title "Back to the initial state"

Introduction "
So far we looked at a single step. A whole **trajectory** is a function `x : ℕ → ℝ`: it takes a time
`k` and returns the state at that time. Lean writes `x k` for $x_k$.

The dynamics are now a hypothesis that holds at every time:

`hx : ∀ k, x (k + 1) = a * x k`

You can pick the time. For instance, `hx 0` is the equation `x (0 + 1) = a * x 0`, and Lean knows that
`0 + 1` is `1`. Note that `hx 0` is a *fact*, like `hu` in the earlier levels, and not a command. To
use it, give it to a tactic: `rw [hx 0]` replaces `x 1` by `a * x 0`.

The goal expresses `x 2` through the initial state `x 0`. Work **backwards in time**: first replace
`x 2` by an expression with `x 1`, and then replace `x 1`.
"

/-- Two steps of the system $x_{k+1} = a\,x_k$. -/
Statement (a : ℝ) (x : ℕ → ℝ) (hx : ∀ k, x (k + 1) = a * x k) : x 2 = a * (a * x 0) := by
  Hint "Express `x 2` through `x 1`, with `rw [{hx} 1]`."
  rw [hx 1]
  Hint (hidden := true) "One more step back: `rw [{hx} 0]`."
  rw [hx 0]

Conclusion "
Compare with the equilibrium level:

* a `∀` in the *goal* is a challenge: you must handle every value, so you use `intro`;
* a `∀` in a *hypothesis* is a gift: you pick the value you need, as in `hx 1`.
"
