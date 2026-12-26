import Game.Levels.Controllability.L04_CartControllable

World "Controllability"
Level 8
Title "A rank without elimination"

Introduction "
An equivalence can be used in both directions. Usually one computes a rank to find out whether a
system is controllable. Let us do the opposite: we know that the cart is controllable, so what is the
rank of its controllability matrix?

To rewrite from right to left, put an arrow in front of the theorem: `rw [← …]`. Type `←` as `\\l`, and
insert the rank test after it, as in the last level.
"

open LinearSystems Matrix

/-- The controllability matrix of the cart has rank $2$. -/
Statement :
    (controllabilityMatrix (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) !![0; 1]).rank = 2 := by
  Hint "Turn the rank condition back into controllability: `rw [← …]`, with the rank test from the
  inventory."
  rw [← isControllable_iff_controllabilityMatrix_rank_eq]
  Hint (hidden := true) "You proved this before: `exact cart_controllable`."
  exact cart_controllable

Conclusion "
No determinant and no Gaussian elimination: you reused a theorem which you had proved yourself.
"

TheoremTab "Control"
