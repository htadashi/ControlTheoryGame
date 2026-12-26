import Game.Levels.Contraction.L01_Reading

World "Contraction"
Level 6
Title "Drawn to the equilibrium"

Introduction "
Now we get back to stability. An **equilibrium** is a state `q` where the right-hand side of the differential equation
is zero at all times. In ControlLib, the right-hand side is `s.vectorField u t`, so this means

`hq : ∀ t, s.vectorField u t q = 0`

Contraction compares two motions, but `q` is only a point. The trick: a system that starts in an equilibrium stays
there. This is a motion as well, a very boring one! Its function is `fun _ => q`, which returns `q` at every time.

ControlLib knows this fact. The theorem is called `isTrajectoryOn_const`, and `isTrajectoryOn_const hq` says that this
constant function is a motion.

So compare `x` with the constant motion, using `contraction_bound`.
"

/--
`s.vectorField u t x` is the right-hand side of the differential equation: the velocity in the state `x` at the time
`t`, with the input `u`.

From ControlLib.
-/
DefinitionDoc ContinuousSystem.vectorField as "vectorField"

/--
If `hq : ∀ t, s.vectorField u t q = 0`, then `isTrajectoryOn_const hq` says that the constant function `fun _ => q` is
a motion of the system.

From ControlLib.
-/
TheoremDoc ContinuousSystem.isTrajectoryOn_const as "isTrajectoryOn_const" in "Contraction"

/--
In a contracting system, if `q` is an equilibrium, then `equilibrium_bound hcon hab hx hq` says

`∀ t ∈ Icc a b, ‖x t - q‖ ≤ Real.exp (-c * (t - a)) * ‖x a - q‖`
-/
TheoremDoc equilibrium_bound as "equilibrium_bound" in "Contraction"

open Set ContinuousSystem

/-- The distance to an equilibrium is bounded by $e^{-c(t-a)}$ times the distance at the start. -/
Statement equilibrium_bound {n m p : ℕ}
    {s : ContinuousSystem (Fin n → ℝ) (Fin m → ℝ) (Fin p → ℝ)} {u : ℝ → Fin m → ℝ} {c a b : ℝ}
    (hcon : s.IsContractingOn u univ (fun x y => ‖x - y‖) c) (hab : a < b)
    {x : ℝ → Fin n → ℝ} (hx : s.IsTrajectoryOn u x (Icc a b))
    {q : Fin n → ℝ} (hq : ∀ t, s.vectorField u t q = 0) :
    ∀ t ∈ Icc a b, ‖x t - q‖ ≤ Real.exp (-c * (t - a)) * ‖x a - q‖ := by
  Hint "In `contraction_bound hcon hab hx hy`, the last argument says that the second function is a motion. What do you
  put there? Do not forget the parentheses around it."
  Hint (hidden := true) "Type `exact contraction_bound {hcon} {hab} {hx} (isTrajectoryOn_const {hq})`."
  exact contraction_bound hcon hab hx (isTrajectoryOn_const hq)

Conclusion "
For a positive rate `c`, this is global exponential stability of the equilibrium, for *nonlinear* systems. You needed
no Lyapunov function and no eigenvalues.

The corollary is one line long, because the idea is in the statement: an equilibrium is a constant motion.
"

NewDefinition ContinuousSystem.vectorField
NewTheorem ContinuousSystem.isTrajectoryOn_const
TheoremTab "Contraction"
