import Game.Metadata

World "Feedback"
Level 2
Title "Two identical predictions"

Introduction "
Now a model of the room. If $x_k$ is the deviation from the setpoint and $u_k$ is the heating power, the
next deviation is

$$x_{k+1} = a \\, x_k + b \\, u_k.$$

For now we look at a single step. So we simply write `x` and `u` in Lean for the current values $x_k$ and
$u_k$, and the next deviation is `a * x + b * u`.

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
