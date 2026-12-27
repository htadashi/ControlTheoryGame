import Game.Levels.Contraction.L01_Reading
import Game.Levels.Contraction.L02_SmallerRegion
import Game.Levels.Contraction.L03_SameFuture
import Game.Levels.Contraction.L04_NeverApart
import Game.Levels.Contraction.L05_LocalTest
import Game.Levels.Contraction.L06_Equilibrium
import Game.Levels.Contraction.L07_OnlyOne
import Game.Levels.Contraction.L08_AnyForce

World "Contraction"
Title "Contraction"

Introduction "
So far, stability was about *one* special motion: the state of rest. **Contraction theory** compares any *two*
motions of the same system. If all motions approach each other, the system forgets where it started.

In this world you do not check examples. You read a definition of ControlLib, and prove **new theorems** about
it, which hold for every contracting system, linear or not. This is what researchers do in Lean: definitions
first, and then their consequences.

One definition stands behind all levels. In ControlLib it reads as follows. We leave out some types, and `Icc t₀ t₁`
is the interval $[t_0, t_1]$.

```
def IsContractingOn s u C d c :=
  ∀ t₀, ∀ t₁ > t₀,
  ∀ x y : ℝ → E,
  s.IsTrajectoryOn u x (Icc t₀ t₁) →
  s.IsTrajectoryOn u y (Icc t₀ t₁) →
  (∀ t ∈ Icc t₀ t₁, x t ∈ C) →
  (∀ t ∈ Icc t₀ t₁, y t ∈ C) →
  ∀ t ∈ Icc t₀ t₁,
    d (x t) (y t) ≤
      exp (-c * (t - t₀))
        * d (x t₀) (y t₀)
```

Do not worry if this looks long. You will take it apart in the first level.
"
