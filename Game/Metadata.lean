import GameApi
import Game.Doc

import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin

-- Tactics used by the levels
import Mathlib.Tactic.Cases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Have
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
This file is imported by all levels.

*Note*: Keep the structure of one Lean file per world which imports all its levels. In a different
world, you *must not* import a single level of another world; only import entire worlds!
-/

/-! These help `simp` to compute nested products of concrete matrices, such as `A *ᵥ (B *ᵥ u)`. -/

@[simp]
theorem Matrix.vecHead_comp {α β : Type*} {n : ℕ} (f : α → β) (v : Fin (n + 1) → α) :
    vecHead (f ∘ v) = f (vecHead v) := rfl

@[simp]
theorem Matrix.vecTail_comp {α β : Type*} {n : ℕ} (f : α → β) (v : Fin (n + 1) → α) :
    vecTail (f ∘ v) = f ∘ vecTail v := rfl
