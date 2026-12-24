import Game.Metadata

World "Feedback"
Level 2
Title "Two identical predictions"

Introduction "
Now a model of the room. Measuring `x` as the deviation from the setpoint, the next deviation is
`a * x + b * u`, where `u` is the heating power.

Two engineers use the same model with the same data. Do they predict the same thing? Of course, but
you have no hypothesis to quote this time. The two sides are simply *identical*.

For this there is `rfl`, short for *reflexivity*.
"

/-- The same model gives the same prediction. -/
Statement (a b x u : ℝ) : a * x + b * u = a * x + b * u := by
  Hint (hidden := true) "Type `rfl`."
  rfl

Conclusion "
Use `exact h` when a hypothesis is the goal, and `rfl` when both sides of the goal are the same.
"

NewTactic rfl
