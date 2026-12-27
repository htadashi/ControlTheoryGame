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

In this level the interval is `Icc a b`, so `t₀` is `a` and `t₁` is `b`. The distance is $\\|x - y\\|$, which Lean
writes as `fun x y => ‖x - y‖`. The region is `univ`, the whole state space, so the two conditions about the region
are trivial. You prove them on the spot, by writing `(by simp)`.

So give `hcon`, in this order: `a`, `b`, `hab`, `x`, `y`, `hx`, `hy`, `(by simp)` and `(by simp)`.

**Stop here**, although the definition goes on with `∀ t ∈ Icc a b, …`. Your goal starts in the same way, so `exact`
can use the whole remaining statement. You would add a time `t` and a proof `ht` only to get the bound at *one*
particular time. You will do this in level 3.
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
  Hint "Use `exact`, followed by `{hcon}` and the nine arguments."
  Hint (hidden := true) "Type `exact {hcon} a b {hab} x y {hx} {hy} (by simp) (by simp)`."
  exact hcon a b hab x y hx hy (by simp) (by simp)

Conclusion "
You used the definition as a function: motions in, inequality out.

The result is now in your inventory as `contraction_bound`. It says the same as the definition, but without the
region. We will use it in most of the following levels.
"

NewDefinition Real.exp ContinuousSystem ContinuousSystem.IsTrajectoryOn ContinuousSystem.IsContractingOn Set.Icc Set.univ
TheoremTab "Contraction"
