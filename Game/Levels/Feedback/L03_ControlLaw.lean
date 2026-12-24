import Game.Metadata

World "Feedback"
Level 3
Title "The control law"

Introduction "
So far nobody decides what `u` is. Let us use **proportional state feedback**: measure `x`, and apply
the input `u = -K * x`, where `K` is the feedback gain.

The control law is a hypothesis, `hu : u = -K * x`. To use it, *substitute* it into the goal.
The tactic `rw [hu]` (for *rewrite*) replaces `u`, the left-hand side of `hu`, by `-K * x`.
"

/-- Substituting the control law $u = -Kx$ into the model. -/
Statement (a b K x u : ℝ) (hu : u = -K * x) : a * x + b * u = a * x + b * (-K * x) := by
  Hint (hidden := true) "Type `rw [{hu}]`, including the square brackets."
  rw [hu]

Conclusion "
You have just closed the loop! After the substitution both sides were identical, and `rw`
tried `rfl` for you.
"

NewTactic rw
