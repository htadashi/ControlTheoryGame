import Game.Metadata
import ControlLib.Contraction.Systems.ContractionBound

World "Contraction"
Level 1
Title "Reading a definition"

Introduction "
Let us read the definition of `s.IsContractingOn u C d c`. It depends on a system `s`, an input `u`, a region `C`,
a distance `d` and a rate `c`. It says:

* `∀ t₀, ∀ t₁ > t₀`: on every time interval,
* `∀ x y : ℝ → E`: for any two motions `x` and `y`,
* `s.IsTrajectoryOn u x …`: *if* both follow the system, with the same input,
* `∀ t ∈ …, x t ∈ C`: and *if* both stay in the region `C`,
* `d (x t) (y t) ≤ …`: *then* their distance is at most $e^{-c (t - t_0)}$ times the distance at the start.

If the rate `c` is positive, this factor goes to zero: all motions approach each other.

A chain of `∀` and `→` works like a **function**. If `hcon` is a proof that the system is contracting, give it the
interval, the motions, and a proof of each *if*. You get back the inequality!

**This level.** We use the definition with these choices:

* the interval is `Icc a b`, that is, $[a, b]$. The name stands for *interval, closed, closed*, since both ends belong
  to it;
* the distance is `fun x y => ‖x - y‖`, the norm of $x - y$. For the vectors in this game, Lean uses the *maximum
  norm*: `‖v‖` is the largest absolute value of the entries of `v`;
* the region is `univ`, the whole state space.

You do not need to supply everything at once. Give `hcon` a few arguments at a time, and look at what remains.
"

/--
A continuous-time system $\dot x = F(t, x, u)$, $y = h(t, x, u)$. From ControlLib.
-/
DefinitionDoc ContinuousSystem as "ContinuousSystem"

/--
`s.IsTrajectoryOn u x I` says that `x` is a solution of the system `s` with the input `u`, for all times in `I`.

From ControlLib.
-/
DefinitionDoc ContinuousSystem.IsTrajectoryOn as "IsTrajectoryOn"

/--
`s.IsContractingOn u C d c` means:

```
∀ t₀, ∀ t₁ > t₀, ∀ x y : ℝ → E,
s.IsTrajectoryOn u x (Icc t₀ t₁) →
s.IsTrajectoryOn u y (Icc t₀ t₁) →
(∀ t ∈ Icc t₀ t₁, x t ∈ C) →
(∀ t ∈ Icc t₀ t₁, y t ∈ C) →
∀ t ∈ Icc t₀ t₁,
  d (x t) (y t) ≤
    exp (-c * (t - t₀)) * d (x t₀) (y t₀)
```

For any two motions with the same input, which stay in the region `C`, the distance `d` is at most $e^{-c (t - t_0)}$
times the distance at the start. If `c` is positive, they approach each other exponentially.

From ControlLib.
-/
DefinitionDoc ContinuousSystem.IsContractingOn as "IsContractingOn"

/-- `Real.exp x` is the exponential function, $e^x$. -/
DefinitionDoc Real.exp as "Real.exp"

/-- `Icc a b` is the closed interval $[a, b]$: `t ∈ Icc a b` means `a ≤ t ∧ t ≤ b`. -/
DefinitionDoc Set.Icc as "Icc"

/-- `univ` is the set of everything: `x ∈ univ` always holds, and `simp` proves it. -/
DefinitionDoc Set.univ as "univ"

/--
If `hcon : s.IsContractingOn u univ (fun x y => ‖x - y‖) c`, `hab : a < b`, and `hx`, `hy` say that `x` and `y` are
motions on `Icc a b`, then `contraction_bound hcon hab hx hy` says

`∀ t ∈ Icc a b, ‖x t - y t‖ ≤ Real.exp (-c * (t - a)) * ‖x a - y a‖`
-/
TheoremDoc contraction_bound as "contraction_bound" in "Contraction"

open Set ContinuousSystem

/-- The distance of two motions is bounded by $e^{-c(t-a)}$ times the distance at the start. -/
Statement contraction_bound {n m p : ℕ}
    {s : ContinuousSystem (Fin n → ℝ) (Fin m → ℝ) (Fin p → ℝ)} {u : ℝ → Fin m → ℝ} {c a b : ℝ}
    (hcon : s.IsContractingOn u univ (fun x y => ‖x - y‖) c) (hab : a < b)
    {x y : ℝ → Fin n → ℝ} (hx : s.IsTrajectoryOn u x (Icc a b)) (hy : s.IsTrajectoryOn u y (Icc a b)) :
    ∀ t ∈ Icc a b, ‖x t - y t‖ ≤ Real.exp (-c * (t - a)) * ‖x a - y a‖ := by
  Hint (strict := true) "First the interval: `a`, `b`, and the proof `{hab}` that `a < b`. Type
  `have h1 := {hcon} a b {hab}`."
  have h1 := hcon a b hab
  Hint (strict := true) "Look at `{h1}`. It starts with `∀ (x y …)`, and then wants to know that both follow the system. So
  supply the two motions, and the proofs `{hx}` and `{hy}`: `have h2 := {h1} x y {hx} {hy}`."
  have h2 := h1 x y hx hy
  Hint (strict := true) "Now `{h2}` wants to know that both motions stay in `univ`. Every point is in `univ`, and this is so
  simple that you can prove it on the spot, with `(by simp)`. Do it once for each motion:
  `have h3 := {h2} (by simp) (by simp)`."
  have h3 := h2 (by simp) (by simp)
  Hint (strict := true) "Compare `{h3}` with the goal. There is only one difference: `{h3}` contains
  `(fun x y => ‖x - y‖) (x t) (y t)`. This is the distance function, applied to `x t` and `y t`, so it is just
  `‖x t - y t‖`. Lean knows that, too."
  Hint (strict := true) (hidden := true) "Type `exact {h3}`."
  exact h3

Conclusion "
You used the definition as a function: motions in, inequality out. Each argument removed one `∀` or one *if*, until only
the inequality was left.

Once you are used to it, you can supply everything at once:

`exact hcon a b hab x y hx hy (by simp) (by simp)`

The result is now in your inventory as `contraction_bound`. It says the same as the definition, but without the
region. We will use it in most of the following levels.
"

NewDefinition Real.exp ContinuousSystem ContinuousSystem.IsTrajectoryOn ContinuousSystem.IsContractingOn Set.Icc Set.univ
TheoremTab "Contraction"
