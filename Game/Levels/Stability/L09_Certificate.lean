import Game.Levels.Stability.L01_Poles
import Game.Levels.Stability.L02_SpringDamper
import Game.Levels.Stability.L07_LyapunovEquation
import Game.Levels.Stability.L08_PositiveDefinite
import ControlLib.LinearSystems.Stability.Continuous.LyapunovLTI
import ControlLib.LinearSystems.Stability.Continuous.LyapunovEquation

World "Stability"
Level 9
Title "Boss: the certificate"

Introduction "
Prove that the mass with $k = c = 1$ comes to rest, with your **certificate**.

Start with the bridge from level 6, which leads from motion to `IsHurwitz`. This time, do not compute a
determinant or a trace: the theorems for 2×2 matrices are disabled in this level. Prove the `IsHurwitz`
condition with your certificate instead.

The key is Lyapunov's theorem, which is now in your inventory. ControlLib calls it *is Hurwitz of continuous
Lyapunov equation*, where *of* stands for *follows from*. It concludes `IsHurwitz A` from three assumptions:

* `P` is positive definite,
* `Q` is positive definite,
* `ContinuousLyapunovEquation A P Q` holds.

You could collect the three proofs first, and use `exact`. But with long proofs it is easier to work
**backwards**: `apply` followed by the name of a theorem says *it suffices to check the assumptions*. The
goal is then replaced by one new goal for each of them.

Lean does not know yet which `P` and `Q` you have in mind, so it shows them as `?P` and `?Q`. It fills them in
as soon as your proofs reveal them.

You need `certificate_posDef` and `certificate_equation` from the last levels, and `PosDef.one`, which says
that the identity matrix is positive definite.
"

/--
If `P` and `Q` are positive definite, and `ContinuousLyapunovEquation A P Q` holds, then `IsHurwitz A`.

From ControlLib.
-/
TheoremDoc LinearSystems.isHurwitz_of_continuousLyapunovEquation as
  "isHurwitz_of_continuousLyapunovEquation" in "Stability"

/-- The identity matrix is positive definite. -/
TheoremDoc Matrix.PosDef.one as "PosDef.one" in "Matrices"

open LinearSystems Matrix

/-- The mass with $k = c = 1$ comes to rest exponentially fast. -/
Statement {m p : ℕ} (sys : ContinuousLTI (Fin 2) (Fin m) (Fin p) ℝ)
    (hA : sys.A = !![0, 1; -1, -1]) : sys.zeroInput.LocallyExponentiallyStable 0 := by
  Hint (hidden := true) "Start as in level 6: go from motion to poles, by rewriting with the theorem from the
  inventory."
  rw [ContinuousLTI.locallyExponentiallyStable_iff_isHurwitz]
  Hint (hidden := true) "Substitute the matrix: `rw [{hA}]`."
  rw [hA]
  Hint "Now work backwards: type `apply`, and insert Lyapunov's theorem from the inventory."
  apply isHurwitz_of_continuousLyapunovEquation
  · Hint "The first assumption is that some `P` is positive definite. By proving this for your certificate, you
    also tell Lean that this is the `P` you mean."
    Hint (hidden := true) "Type `exact certificate_posDef`."
    exact certificate_posDef
  · Hint "The matrix `Q` is the identity."
    Hint (hidden := true) "Type `exact PosDef.one`."
    exact PosDef.one
  · Hint (hidden := true) "Type `exact certificate_equation`."
    exact certificate_equation

Conclusion "
**World complete!** You proved that a system is exponentially stable without computing its poles, or a determinant,
or a trace:

*certificate* → *Hurwitz matrix* → *exponential decay*.

Nothing in the last step depends on the size: Lyapunov's theorem holds for $n$ states. ControlLib also
contains the converse, that every Hurwitz matrix has such a certificate. So the method never fails for lack
of a `P`.

And you learned to work with a library: find the theorem, check its assumptions, connect the pieces.
"

NewTactic apply
NewTheorem LinearSystems.isHurwitz_of_continuousLyapunovEquation Matrix.PosDef.one
DisabledTheorem LinearSystems.isHurwitz_fin_two_iff isHurwitz_springDamper
TheoremTab "Stability"
