import Game.Metadata

World "Feedback"
Level 9
Title "Boss: stabilize the plant"

Introduction "
Everything comes together. The unstable plant is

$$x(t+1) = 2\\, x(t) + u(t).$$

Show that there is a gain $K$ such that, under the feedback $u(t) = -K x(t)$, the deviation halves
at every step:

$$x(t) = \\left(\\tfrac12\\right)^t x(0).$$

This must hold for every trajectory and at every time. Read the goal from left to right, and ask at
each symbol which tool it calls for.

* `∃` calls for `use`.
* `∀` and `→` call for `intro`.
* A formula for all times calls for `induction'`.
"

/-- Some feedback gain makes every closed-loop trajectory satisfy $x(t) = (1/2)^t x(0)$. -/
Statement : ∃ K : ℝ, ∀ x u : ℕ → ℝ,
    (∀ t, x (t + 1) = 2 * x t + u t) → (∀ t, u t = -K * x t) →
      ∀ t, x t = (1 / 2) ^ t * x 0 := by
  Hint "Start with your design. You already found this gain in the pole placement level."
  use 3 / 2
  Hint "Introduce the trajectory, the input, the model, the control law and the time:
  `intro x u hx hu t`."
  intro x u hx hu t
  Hint (hidden := true) "Use `induction' {t} with k ih`."
  induction' t with k ih
  · Hint (hidden := true) "At time `0` this is just algebra."
    ring
  Hint "Use the model `{hx}`, then the control law `{hu}`, then the induction hypothesis `{ih}`."
  rw [hx, hu, ih]
  Hint (hidden := true) "The rest is algebra: `ring`."
  ring

Conclusion "
**The loop is closed, and it provably works.**

You designed a controller for an unstable plant, and proved a guarantee that covers every initial
state and all times.

We could place the pole because the input acted directly on the only state. What if there are more
states than inputs? Can the input then still steer all of them? That is the question of
**controllability**, and the subject of the next world.
"
