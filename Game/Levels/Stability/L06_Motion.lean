import Game.Levels.Stability.L02_SpringDamper
import ControlLib.LinearSystems.Stability.Continuous.LyapunovLTI

World "Stability"
Level 6
Title "From poles to motion"

Introduction "
So far you only made statements about *matrices*. What you want to know is whether the mass comes to rest!

In ControlLib, a linear system `sys` is an object which bundles its four matrices: `sys.A`, `sys.B`, `sys.C`
and `sys.D`. With the input switched off, it is called `sys.zeroInput`.

The goal says that this system is *locally exponentially stable* at `0`. This means that there are constants
$M, \\gamma > 0$ such that

$$\\|x(t)\\| \\le M\\, \\|x(t_0)\\|\\, e^{-\\gamma (t - t_0)}$$

for *every* solution that starts near `0`, and all $t \\ge t_0$. This is a strong guarantee: the same $M$ and
$\\gamma$ work for all these solutions, and a smaller initial displacement gives a smaller bound. (The word *locally* is there because the definition also covers nonlinear systems. For linear
systems it makes no difference: you can scale any solution until it starts near `0`.)

The bridge between poles and motion is the new theorem in your inventory, under *Theorems* and
*Stability*. As its name says, the system is locally exponentially stable if and only if (*iff*) the matrix
`sys.A` is Hurwitz. Its proof needs matrix exponentials and a lot of analysis. ControlLib did this work, so you can simply
use it.
"

/--
A linear system $\dot x = Ax + Bu$, $y = Cx + Du$, with the matrices `sys.A`, `sys.B`, `sys.C` and `sys.D`.

From ControlLib.
-/
DefinitionDoc LinearSystems.ContinuousLTI as "ContinuousLTI"

/--
`sys.zeroInput.LocallyExponentiallyStable 0` says that there are $M, \gamma > 0$ such that all solutions
without input which start near `0` satisfy $\|x(t)\| \le M \|x(t_0)\| e^{-\gamma (t - t_0)}$ for $t \ge t_0$.

From ControlLib.
-/
DefinitionDoc ContinuousSystem.LocallyExponentiallyStable as "LocallyExponentiallyStable"

/--
`sys.zeroInput.LocallyExponentiallyStable 0 ↔ IsHurwitz sys.A`: a linear system is exponentially stable if
and only if its matrix is Hurwitz.

From ControlLib.
-/
TheoremDoc LinearSystems.ContinuousLTI.locallyExponentiallyStable_iff_isHurwitz as
  "ContinuousLTI.locallyExponentiallyStable_iff_isHurwitz" in "Stability"

open LinearSystems Matrix

/-- A mass on a spring with a damper comes to rest exponentially fast. -/
Statement {m p : ℕ} (sys : ContinuousLTI (Fin 2) (Fin m) (Fin p) ℝ) (k c : ℝ)
    (hA : sys.A = !![0, 1; -k, -c]) (hk : 0 < k) (hc : 0 < c) :
    sys.zeroInput.LocallyExponentiallyStable 0 := by
  Hint "Go from motion to poles, by rewriting with the new theorem. Type `rw []`, put the cursor between
  the brackets, and insert the theorem from the inventory, with the arrow next to it."
  rw [ContinuousLTI.locallyExponentiallyStable_iff_isHurwitz]
  Hint (hidden := true) "The hypothesis `{hA}` tells you what `{sys}.A` is. Substitute it: `rw [{hA}]`."
  rw [hA]
  Hint (hidden := true) "This is your theorem from level 2: `exact isHurwitz_springDamper {hk} {hc}`."
  exact isHurwitz_springDamper hk hc

Conclusion "
Three lines, and you know how an actual mass moves! Your part was to connect the pieces:

*spring and damper* → *Hurwitz matrix* → *exponential decay*.

The theorem is an *iff*, so it also answers the question from level 3. The matrix of the inverted pendulum is
not Hurwitz, whatever its friction. So its upright position is not exponentially stable.

Be aware of what you proved and what you used. The second arrow is a deep theorem, which others proved. But
nobody has to trust them: Lean has checked their proof as strictly as yours.
"

NewDefinition LinearSystems.ContinuousLTI ContinuousSystem.LocallyExponentiallyStable
NewTheorem LinearSystems.ContinuousLTI.locallyExponentiallyStable_iff_isHurwitz
TheoremTab "Stability"
