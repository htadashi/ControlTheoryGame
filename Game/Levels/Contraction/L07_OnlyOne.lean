import Game.Levels.Contraction.L06_Equilibrium

World "Contraction"
Level 7
Title "At most one equilibrium"

Introduction "
A light switch has two equilibria, *on* and *off*. Can a contracting system have two equilibria `q` and `r`, if its rate
is positive?

No. Both give a constant motion, so the distance of the two motions would have to shrink. But it stays the same! The only way out is that
the distance is zero.

This time, plan the proof with three intermediate results:

1. `h1`: compare the constant motion at `q` with the equilibrium `r`, on the interval from `0` to `1`, at time `1`;
2. `h2`: the factor $e^{-c (1 - 0)}$ is smaller than `1`;
3. `h3`: therefore, the distance `‖q - r‖` is at most `0`.

You need three theorems from the library:

* `zero_lt_one` says `0 < 1`, for the interval;
* `Real.exp_lt_one_iff` says `Real.exp x < 1 ↔ x < 0`, for `h2`;
* `norm_le_zero_iff` says `‖v‖ ≤ 0 ↔ v = 0`, for the end.
"

/-- `zero_lt_one : 0 < 1` -/
TheoremDoc zero_lt_one as "zero_lt_one" in "Real"

/-- `Real.exp x < 1 ↔ x < 0` -/
TheoremDoc Real.exp_lt_one_iff as "Real.exp_lt_one_iff" in "Real"

/-- `‖v‖ ≤ 0 ↔ v = 0` -/
TheoremDoc norm_le_zero_iff as "norm_le_zero_iff" in "Real"

open Set ContinuousSystem

/-- A contracting system with a positive rate has at most one equilibrium. -/
Statement {n m p : ℕ}
    {s : ContinuousSystem (Fin n → ℝ) (Fin m → ℝ) (Fin p → ℝ)} {u : ℝ → Fin m → ℝ} {c : ℝ}
    (hcon : s.IsContractingOn u univ (fun x y => ‖x - y‖) c) (hc : 0 < c)
    {q r : Fin n → ℝ} (hq : ∀ t, s.vectorField u t q = 0) (hr : ∀ t, s.vectorField u t r = 0) :
    q = r := by
  Hint (strict := true) "Use `equilibrium_bound` from the last level. The motion is the constant one at `q`, and the time `1` is in the
  interval `by simp`:

  `have h1 := equilibrium_bound {hcon} zero_lt_one (isTrajectoryOn_const {hq}) {hr} 1 (by simp)`"
  have h1 := equilibrium_bound hcon zero_lt_one (isTrajectoryOn_const hq) hr 1 (by simp)
  Hint (strict := true) "The same distance is on both sides of `{h1}`. State that the factor is small:
  `have h2 : Real.exp (-c * (1 - 0)) < 1`."
  have h2 : Real.exp (-c * (1 - 0)) < 1
  · Hint (hidden := true) "Use `rw [Real.exp_lt_one_iff]`, and then `linarith`."
    rw [Real.exp_lt_one_iff]
    linarith
  Hint (strict := true) "Now the third result: `have h3 : ‖q - r‖ ≤ 0`."
  have h3 : ‖q - r‖ ≤ 0
  · Hint (hidden := true) "As in level 4, `nlinarith` needs to know that a length is not negative:
    `nlinarith [norm_nonneg (q - r)]`."
    nlinarith [norm_nonneg (q - r)]
  Hint (strict := true) "A vector of length zero is zero. Use `rw [norm_le_zero_iff, sub_eq_zero] at {h3}`."
  rw [norm_le_zero_iff, sub_eq_zero] at h3
  Hint (hidden := true) "Use `exact {h3}`."
  exact h3

Conclusion "
So a light switch cannot be contracting with a positive rate, and neither can any other system with several
equilibria. You did not have to look
at a single differential equation to see this.

This was your longest proof so far. Look back at its structure: the three `have` steps are precisely the plan.
"

NewTheorem zero_lt_one Real.exp_lt_one_iff norm_le_zero_iff
TheoremTab "Contraction"
