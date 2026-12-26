import Game.Levels.Controllability.L02_TwoPushes
import Game.Levels.Controllability.L03_Definition

World "Controllability"
Level 4
Title "The cart is controllable"

Introduction "
Time to collect the reward. You have proved two theorems:

* `cart_two_pushes`: two pushes take the cart from the origin to any state;
* `isControllable_of_two_steps`: if two steps can reach every state, then the system is controllable.

The second one is an *if … then* statement. You use it like a function: write a proof of the *if* part
after its name, and you get a proof of the *then* part.
"

open LinearSystems Matrix

/-- The cart is controllable. -/
Statement cart_controllable :
    IsControllable (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) !![0; 1] := by
  Hint "Use `exact`, followed by the second theorem, followed by the first one."
  Hint (hidden := true) "Type `exact isControllable_of_two_steps cart_two_pushes`."
  exact isControllable_of_two_steps cart_two_pushes

Conclusion "
You reached the target twice: first with actual pushes, and now with the definition that researchers use.

This is how larger results are built, on paper and in Lean: prove the pieces once, and then combine
them. The new theorem is in your inventory as `cart_controllable`.
"

TheoremTab "Control"
