import Game.Metadata

World "Feedback"
Level 8
Title "The free response"

Introduction "
Two steps gave $x_2 = a^2 x_0$. The pattern is clear:

$$x_k = a^k x_0.$$

But no finite simulation can establish it for *all* times. The tool for this is **induction**, and it
fits dynamical systems well, because they are defined step by step:

* **Start**: the formula holds at time `0`.
* **Step**: if it holds at time `k`, then it holds at time `k + 1`.

After `intro k`, the tactic `induction' k with k ih` creates these two goals. Do not forget the `'`.
The names after `with` are for the second goal: `k` is the time, and `ih` (the *induction hypothesis*) is
the formula at time `k`.

You prove the goals one after the other. A tactic always works on the first one, and once that is
closed, the next one takes its place.
"

/-- The free response of $x_{k+1} = a\,x_k$ is $x_k = a^k x_0$. -/
Statement (a : ℝ) (x : ℕ → ℝ) (hx : ∀ k, x (k + 1) = a * x k) : ∀ k, x k = a ^ k * x 0 := by
  Hint "First take an arbitrary time: `intro k`."
  intro k
  Hint "Now use `induction' {k} with k ih`."
  induction' k with k ih
  · Hint "**Start.** Since `a ^ 0 = 1`, this is just algebra."
    ring
  Hint "**Step.** The start is done, and this is the second goal. It contains `x ({k} + 1)`, but `{ih}` is
  about `x {k}`. Go one step back in time with `rw [{hx} {k}]`."
  rw [hx k]
  Hint "Now `x {k}` appears in the goal, and `{ih}` tells you what it is."
  rw [ih]
  Hint (hidden := true) "The rest is algebra: `ring`."
  ring

Conclusion "
This formula is the reason why poles matter. If $|a| < 1$, then $a^k \\to 0$ and the state decays.
If $|a| > 1$, it blows up, unless $x_0 = 0$.
"

NewTactic induction'
