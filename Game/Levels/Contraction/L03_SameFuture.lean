import Game.Levels.Contraction.L01_Reading

World "Contraction"
Level 3
Title "Same start, same future"

Introduction "
Is the future of a system determined by its present state? For general differential equations this is delicate: two
different motions may start at the same point.

For contracting systems, it is simple. If two motions start together, their distance is `0` at the start, and it can
only be a multiple of `0` later.

Turn this into a proof. First take a time in the interval, with `intro t ht`. Then get the inequality at this time from
`contraction_bound`. This time you want the bound at one particular time, so you also supply `t` and `ht`:

`have h1 := contraction_bound hcon hab hx hy t ht`

The theorem `sub_eq_zero` will be useful at the end. It says `x - y = 0 ↔ x = y`.
"

/-- `a - b = 0 ↔ a = b` -/
TheoremDoc sub_eq_zero as "sub_eq_zero" in "Vectors"

open Set ContinuousSystem

/-- In a contracting system, two motions with the same initial state are equal. -/
Statement {n m p : ℕ}
    {s : ContinuousSystem (Fin n → ℝ) (Fin m → ℝ) (Fin p → ℝ)} {u : ℝ → Fin m → ℝ} {c a b : ℝ}
    (hcon : s.IsContractingOn u univ (fun x y => ‖x - y‖) c) (hab : a < b)
    {x y : ℝ → Fin n → ℝ} (hx : s.IsTrajectoryOn u x (Icc a b)) (hy : s.IsTrajectoryOn u y (Icc a b))
    (h0 : x a = y a) : ∀ t ∈ Icc a b, x t = y t := by
  Hint "Take a time in the interval: `intro t ht`."
  intro t ht
  Hint "Get the inequality at time `{t}`: `have h1 := contraction_bound {hcon} {hab} {hx} {hy} {t} {ht}`."
  have h1 := contraction_bound hcon hab hx hy t ht
  Hint "Both motions start at the same state. Use this in `{h1}`: `rw [{h0}] at {h1}`."
  rw [h0] at h1
  Hint "On the right you now see `y a - y a`. Clean up with `simp at {h1}`."
  simp at h1
  Hint "Almost! Rewrite `{h1}` with `sub_eq_zero`."
  rw [sub_eq_zero] at h1
  Hint (hidden := true) "Use `exact {h1}`."
  exact h1

Conclusion "
`simp` did two steps at once: the right-hand side became `0`, and a vector whose length is at most `0` is
itself `0`.

You proved that the solutions of contracting systems are *unique*, from nothing but the definition.
"

NewTheorem sub_eq_zero
TheoremTab "Contraction"
