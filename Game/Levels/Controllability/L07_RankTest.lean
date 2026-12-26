import Game.Metadata
import ControlLib.LinearSystems.Controllability.Controllability

World "Controllability"
Level 7
Title "Kalman's rank test"

Introduction "
Constructing the inputs by hand is hard for large systems. Kalman's rank test replaces it by a
computation. Stack the blocks into the **controllability matrix**

$$\\mathcal{C} = \\begin{bmatrix} B & AB & \\cdots & A^{n-1}B \\end{bmatrix}.$$

The system is controllable if and only if $\\mathcal{C}$ has rank $n$. This is the ControlLib
theorem

`isControllable_iff_controllabilityMatrix_rank_eq`.

You find it in your inventory. Its statement is an equivalence, `P ↔ Q`, and `rw` can replace `P` by
`Q`, just as with an equation.

An engineer computed the rank of $\\mathcal{C}$ for a system with $n$ states and $m$ inputs, and it
is $n$. Conclude.
"

open LinearSystems Matrix

/-- If the controllability matrix has rank $n$, the system is controllable. -/
Statement {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (h : (controllabilityMatrix A B).rank = n) : IsControllable A B := by
  Hint "Use `rw [isControllable_iff_controllabilityMatrix_rank_eq]`. You can click on the theorem in
  the inventory instead of typing its name."
  rw [isControllable_iff_controllabilityMatrix_rank_eq]
  Hint (hidden := true) "This is precisely `{h}`."
  exact h

Conclusion "
Notice that this covers systems of *every* size, with any number of states and inputs.
"

NewDefinition LinearSystems.controllabilityMatrix Matrix.rank
NewTheorem LinearSystems.isControllable_iff_controllabilityMatrix_rank_eq
TheoremTab "Control"
