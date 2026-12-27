import Game.Metadata
import ControlLib.Contraction.Systems.ContractionBound

World "Contraction"
Level 5
Title "A test without solving"

Introduction "
How do you find out that a system is contracting? The definition talks about all motions, and you usually cannot
compute them.

There is a test that uses only the right-hand side of the differential equation. For one state, $\\dot x = f(x)$, it
reads

$$(f(x) - f(y))\\,(x - y) \\le -c\\,(x - y)^2 \\quad \\text{for all } x, y.$$

The rate `c` can have any sign, and the sign tells you what the test guarantees:

* `c > 0`: the separation of two motions shrinks exponentially;
* `c = 0`: the separation cannot grow;
* `c < 0`: the separation may grow, but at most like $e^{|c|\\, t}$.

For several states, and for systems that depend on time, there is a similar condition, which must hold at *almost every*
time. ControlLib calls it `IsInfinitesimallyContractingOn`, and has two theorems about it:

* `isContractingOn`: the test implies that the system is contracting. This is the main theorem of the theory.
* `weaken`: if the test holds with the rate `c`, it also holds with any smaller rate.

The full names of the theorems are very long. But Lean has a short form: the hypothesis `hloc` says that the system
passes the test, so you can write `hloc.weaken hr` and `hloc.isContractingOn`. Lean then looks for these theorems among
those about the test.

Combine the two theorems into a new one.
"

/--
`s.IsInfinitesimallyContractingOn u C c` is a condition on the right-hand side of the differential equation, in the
region `C`. For one state, $\dot x = f(x)$, it says $(f(x) - f(y))(x - y) \le -c (x - y)^2$.

From ControlLib.
-/
DefinitionDoc ContinuousSystem.IsInfinitesimallyContractingOn as "IsInfinitesimallyContractingOn"

/--
If `hloc : s.IsInfinitesimallyContractingOn u C c`, then `hloc.isContractingOn` says that `s` is contracting:
`s.IsContractingOn u C (fun x y => ‖x - y‖) c`.

From ControlLib.
-/
TheoremDoc ContinuousSystem.IsInfinitesimallyContractingOn.isContractingOn as "….isContractingOn" in "Contraction"

/--
If `hloc : s.IsInfinitesimallyContractingOn u C c` and `hr : r ≤ c`, then `hloc.weaken hr` says that the condition also
holds with the rate `r`.

From ControlLib.
-/
TheoremDoc ContinuousSystem.IsInfinitesimallyContractingOn.weaken as "….weaken" in "Contraction"

open Set ContinuousSystem

/-- A system that passes the test with the rate $c$ is contracting with every smaller rate $r$. -/
Statement {n m p : ℕ}
    {s : ContinuousSystem (Fin n → ℝ) (Fin m → ℝ) (Fin p → ℝ)} {u : ℝ → Fin m → ℝ} {c r : ℝ}
    (hloc : s.IsInfinitesimallyContractingOn u univ c) (hr : r ≤ c) :
    s.IsContractingOn u univ (fun x y => ‖x - y‖) r := by
  Hint "First change the rate: `have h1 := {hloc}.weaken {hr}`."
  have h1 := hloc.weaken hr
  Hint "Now use the main theorem on `{h1}`."
  Hint (hidden := true) "Type `exact {h1}.isContractingOn`."
  exact h1.isContractingOn

Conclusion "
An engineer rarely needs the best rate, but one that is good enough. Your corollary provides it.

Note that `r` can even be negative. The statement remains true, but it says less: it only limits how fast two motions
can move apart.

The dot is worth remembering. `hloc.weaken hr` means: take the theorem `weaken` that belongs to the statement which `hloc`
proves. In one line, your proof is `exact (hloc.weaken hr).isContractingOn`.
"

NewDefinition ContinuousSystem.IsInfinitesimallyContractingOn
NewTheorem ContinuousSystem.IsInfinitesimallyContractingOn.isContractingOn ContinuousSystem.IsInfinitesimallyContractingOn.weaken
TheoremTab "Contraction"
