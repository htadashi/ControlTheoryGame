import Game.Metadata
import ControlLib.Contraction.Systems.ContractionBound

World "Contraction"
Level 2
Title "A smaller region"

Introduction "
Nonlinear systems are often contracting only in a part of the state space, the region `C`. Suppose that you know
this for a region `C`, but you operate the system in a smaller region `D`. Is it contracting there, too?

It should be. This is your first theorem *about* the definition. Now the definition is also in the *goal*, so
you have to build the function yourself:

* `unfold ContinuousSystem.IsContractingOn` shows what you have to prove;
* `intro` takes everything before the inequality into your context.

The hypothesis `hD : D ⊆ C` says that `D` is a *subset* of `C`. This is again an *if … then*: if a point is in `D`,
then it is in `C`. So if the goal is to be in `C`, then `apply hD` leaves you to show that you are in `D`.
"

/-- `D ⊆ C` says that every element of `D` is an element of `C`. -/
DefinitionDoc HasSubset.Subset as "⊆"

open Set ContinuousSystem

/-- A system that is contracting on $C$ is contracting on every smaller region $D$. -/
Statement {n m p : ℕ}
    {s : ContinuousSystem (Fin n → ℝ) (Fin m → ℝ) (Fin p → ℝ)} {u : ℝ → Fin m → ℝ} {c : ℝ}
    {C D : Set (Fin n → ℝ)} (hcon : s.IsContractingOn u C (fun x y => ‖x - y‖) c) (hD : D ⊆ C) :
    s.IsContractingOn u D (fun x y => ‖x - y‖) c := by
  Hint "Look at the goal: `unfold ContinuousSystem.IsContractingOn`."
  unfold ContinuousSystem.IsContractingOn
  Hint "Compare with the last level. The names are up to you, for example
  `intro a b hab x y hx hy hxD hyD`. Leave the last `∀ t ∈ …` in the goal."
  intro a b hab x y hx hy hxD hyD
  Hint "This is the conclusion of `{hcon}`! Use `apply {hcon} a b {hab} x y {hx} {hy}`. The two conditions about the region
  remain as goals."
  apply hcon a b hab x y hx hy
  · Hint "Take a time in the interval: `intro t ht`."
    intro t ht
    Hint "Since `D` is a subset of `C`, it suffices to be in `D`: `apply {hD}`."
    apply hD
    Hint (hidden := true) "The hypothesis `{hxD}` is a function: `exact {hxD} t {ht}`."
    exact hxD t ht
  · Hint (hidden := true) "The same for `y`: `intro t ht`, `apply {hD}`, and then use `{hyD}`."
    intro t ht
    apply hD
    exact hyD t ht

Conclusion "
You proved a general property of a definition. It holds for *every* system, although you know nothing about its
equations.

This pattern is common: to prove `IsContractingOn`, take the motions with `intro`. To use it, supply the motions.
"

NewDefinition HasSubset.Subset
TheoremTab "Contraction"
