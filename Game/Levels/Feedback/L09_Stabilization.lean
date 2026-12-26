import Game.Metadata

World "Feedback"
Level 9
Title "Boss: stabilize the plant"

Introduction "
Everything comes together. The unstable plant is

$$x_{k+1} = 2\\, x_k + u_k.$$

Show that there is a gain $K$ such that, under the feedback $u_k = -K x_k$, the deviation halves
at every step:

$$x_k = \\left(\\tfrac12\\right)^k x_0.$$

This must hold for every trajectory and at every time. Read the goal from left to right, and ask at
each symbol which tool it calls for.

* `∃` calls for `use`.
* `∀` and `→` call for `intro`.
* The recurrence links each time to the next one. To get from there to a formula for all times, use
  `induction'`.
"

/-- Some feedback gain makes every closed-loop trajectory satisfy $x_k = (1/2)^k x_0$. -/
Statement : ∃ K : ℝ, ∀ x u : ℕ → ℝ,
    (∀ k, x (k + 1) = 2 * x k + u k) → (∀ k, u k = -K * x k) →
      ∀ k, x k = (1 / 2) ^ k * x 0 := by
  Hint "Start with your design. You already found this gain in the pole placement level."
  use 3 / 2
  Hint "Introduce the trajectory, the input, the model, the control law and the time:
  `intro x u hx hu k`."
  intro x u hx hu k
  Hint (hidden := true) "Use `induction' {k} with k ih`."
  induction' k with k ih
  · Hint (hidden := true) "At time `0` this is just algebra."
    ring
  Hint "Use the model `{hx}`, then the control law `{hu}`, then the induction hypothesis `{ih}`. You can give
  all three to one `rw`. Without a time, as in `rw [{hx}]`, Lean finds the right one by itself."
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
