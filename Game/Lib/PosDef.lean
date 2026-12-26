import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The criterion for 2×2 matrices to be positive definite. One direction is `posDef_fin_two_of` in
ControlLib, which is not imported here, because its file depends on most of ControlLib.
-/

open Matrix

/-- A symmetric 2×2 matrix is positive definite if and only if its first entry and its determinant
are positive. -/
theorem posDef_fin_two_iff (a b d : ℝ) :
    (!![a, b; b, d] : Matrix (Fin 2) (Fin 2) ℝ).PosDef ↔ 0 < a ∧ 0 < a * d - b * b := by
  constructor
  · intro h
    have h1 := h.diag_pos (i := 0)
    have h2 := h.det_pos
    simp [det_fin_two] at h1 h2
    exact ⟨h1, by linarith⟩
  · rintro ⟨ha, hd⟩
    apply PosDef.of_dotProduct_mulVec_pos
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · intro x hx
      have e : star x ⬝ᵥ !![a, b; b, d] *ᵥ x
          = ((a * x 0 + b * x 1) ^ 2 + (a * d - b * b) * x 1 ^ 2) / a := by
        simp [dotProduct, mulVec, Fin.sum_univ_two]
        field_simp
        ring
      rw [e]
      apply div_pos _ ha
      by_cases h1 : x 1 = 0
      · have h0 : x 0 ≠ 0 := by
          intro h0
          apply hx
          ext i
          fin_cases i <;> simp [h0, h1]
        rw [h1]
        simp
        positivity
      · positivity
