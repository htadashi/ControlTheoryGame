import Game.Metadata

World "Feedback"
Level 8
Title "The free response"

Introduction "
Two steps gave $a^2 x(0)$. The pattern is clear:

$$x(t) = a^t x(0).$$

But no finite simulation can establish it for *all* times. The tool for this is **induction**, and it
fits dynamical systems well, because they are defined step by step:

* **Start**: the formula holds at time `0`.
* **Step**: if it holds at time `k`, then it holds at time `k + 1`.

After `intro t`, the tactic `induction' t with k ih` creates these two goals. Do not forget the `'`.
In the second goal, `ih` (the *induction hypothesis*) is the formula at time `k`.
"

/-- The free response of $x(t+1) = a\,x(t)$ is $x(t) = a^t x(0)$. -/
Statement (a : ℝ) (x : ℕ → ℝ) (hx : ∀ t, x (t + 1) = a * x t) : ∀ t, x t = a ^ t * x 0 := by
  Hint "First take an arbitrary time: `intro t`."
  intro t
  Hint "Now use `induction' {t} with k ih`."
  induction' t with k ih
  · Hint "**Start.** Since `a ^ 0 = 1`, this is just algebra."
    ring
  Hint "**Step.** Move one step back in time with `rw [{hx}]`."
  rw [hx]
  Hint "Here is `x {k}`, and `{ih}` tells you what it is."
  rw [ih]
  Hint (hidden := true) "The rest is algebra: `ring`."
  ring

Conclusion "
This formula is the reason why poles matter. If $|a| < 1$, then $a^t \\to 0$ and the state decays.
If $|a| > 1$, it blows up, unless $x(0) = 0$.
"

NewTactic induction'
