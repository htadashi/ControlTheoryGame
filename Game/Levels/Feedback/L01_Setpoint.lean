import Game.Metadata

World "Feedback"
Level 1
Title "On target"

Introduction "
Our first plant is a heated room. Its temperature is `x`, and the temperature we want is the
setpoint `r`.

A sensor reports that the room is on target. In Lean, this is a **hypothesis**: `h : x = r`.
The letter `h` is just its name. What you have to prove is the **goal**; here it is also `x = r`.

When a hypothesis says precisely what the goal asks for, use `exact`, followed by the name of the
hypothesis.
"

/-- If the sensor says that $x = r$, then $x = r$. -/
Statement (x r : ℝ) (h : x = r) : x = r := by
  Hint (hidden := true) "Type `exact {h}`."
  exact h

Conclusion "
That was your first proof. It works like a requirement check: the goal is the specification, and
Lean accepts nothing until you have shown that it is met.

Your tools are listed in the inventory. Click on one to see what it does.
"

NewTactic exact
