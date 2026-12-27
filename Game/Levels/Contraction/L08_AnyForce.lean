import Game.Metadata
import Game.Levels.Stability
import ControlLib.Contraction.Systems.ContractionBound

World "Contraction"
Level 8
Title "Boss: under any force"

Introduction "
Back to the mass on a spring with a damper. Now the wind pushes it, with an arbitrary force $w(t)$:

$$
\\dot x = \\begin{bmatrix} 0 & 1 \\\\ -k & -d \\end{bmatrix} x + w(t).
$$

There may be no equilibrium at all, so *exponentially stable* makes no sense here. But we can still ask whether the mass
forgets its initial state. Show that the system is **contracting**, whatever the wind does.

There is one subtlety: in the usual length $\\|x\\|$, the distance can grow for a moment. We need a better distance, and you
know it already! The energy of a Lyapunov certificate is $x^\\top P x$, and its square root
$\\sqrt{x^\\top P x}$ is a length. ControlLib calls it `weightedEuclidean hP`. Here `hP` is the proof that `P` is positive definite.

ControlLib has a theorem which finds such a `P`: `exists_isContractingOn_of_isHurwitz`. It is in your inventory, and it
wants

* the matrix `A`, but Lean can find it, so you write `_`,
* the external force, `w`,
* the differential equation, `hs`.

What remains to be proved is that the matrix is Hurwitz.
"

/--
`exists_isContractingOn_of_isHurwitz A w hs hA`: if `hs` says that the system is $\dot x = A x + w(t)$, and
`hA : IsHurwitz A`, then there are a positive definite `P` and a rate `c > 0`, such that the system is contracting in
the distance $\sqrt{(x - y)^\top P (x - y)}$.

From ControlLib.
-/
TheoremDoc ContinuousSystem.exists_isContractingOn_of_isHurwitz as "exists_isContractingOn_of_isHurwitz" in
  "Contraction"

/--
If `hP : P.PosDef`, then `VectorNorm.weightedEuclidean hP x` is the weighted length $\sqrt{x^\top P x}$.

From ControlLib.
-/
DefinitionDoc VectorNorm.weightedEuclidean as "weightedEuclidean"

open Set ContinuousSystem LinearSystems Matrix

/-- With a spring and a damper, the mass forgets its initial state, whatever force acts on it. -/
Statement {m p : ℕ} {s : ContinuousSystem (Fin 2 → ℝ) (Fin m → ℝ) (Fin p → ℝ)} {u : ℝ → Fin m → ℝ}
    {k d : ℝ} (hk : 0 < k) (hd : 0 < d) (w : ℝ → Fin 2 → ℝ)
    (hs : ∀ t x, s.vectorField u t x = !![0, 1; -k, -d] *ᵥ x + w t) :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (hP : P.PosDef), ∃ c, 0 < c ∧
      s.IsContractingOn u univ (fun x y => VectorNorm.weightedEuclidean hP (x - y)) c := by
  Hint "Work backwards: `apply`, then the theorem from the inventory, then `_ {w} {hs}`."
  apply exists_isContractingOn_of_isHurwitz _ w hs
  Hint "You proved this in the world *Continuous-Time Stability*. Which of your theorems was it?"
  Hint (hidden := true) "Type `exact isHurwitz_springDamper {hk} {hd}`."
  exact isHurwitz_springDamper hk hd

Conclusion "
**World complete!** Take two masses with the same spring, the same damper and the same wind. The wind can keep both of
them moving forever. But it acts on both in the same way, so their separation decays exponentially, wherever they
started. You showed this without knowing the wind.

The proof joins two worlds: your theorem `isHurwitz_springDamper`, and contraction theory from ControlLib.

You have also seen how a theory grows from a definition. For systems that are contracting in the usual length, with a
positive rate, you showed:

* *if* there is an equilibrium, all motions approach it exponentially;
* there cannot be a second one.

You did not show that an equilibrium exists, and in the wind there may be none. Contraction does not need one: it
compares the motions with each other.
"

NewDefinition VectorNorm.weightedEuclidean
NewTheorem ContinuousSystem.exists_isContractingOn_of_isHurwitz
TheoremTab "Contraction"
