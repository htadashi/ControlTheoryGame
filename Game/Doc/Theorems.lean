import GameApi
import ControlLib.LinearSystems.Controllability.Controllability

/-- If the vectors `v` and `w` are equal, as `h : v = w` says, then `congrFun h i : v i = w i`. -/
TheoremDoc congrFun as "congrFun" in "Vectors"

/-- `∑ k : Fin 2, f k = f 0 + f 1` -/
TheoremDoc Fin.sum_univ_two as "Fin.sum_univ_two" in "Vectors"

/-- `a + b = b + a` -/
TheoremDoc add_comm as "add_comm" in "Vectors"

/-- `M *ᵥ (c • x) = c • (M *ᵥ x)` -/
TheoremDoc Matrix.mulVec_smul as "mulVec_smul" in "Vectors"

/-- `(c • M) *ᵥ x = c • (M *ᵥ x)` -/
TheoremDoc Matrix.smul_mulVec as "smul_mulVec" in "Vectors"

/--
**Kalman's rank test.** `IsControllable A B ↔ (controllabilityMatrix A B).rank = n`, where `n` is
the number of states.

From ControlLib.
-/
TheoremDoc LinearSystems.isControllable_iff_controllabilityMatrix_rank_eq as
  "isControllable_iff_controllabilityMatrix_rank_eq" in "Control"

/-- The cart $p_{k+1} = p_k + v_k$, $v_{k+1} = v_k + u_k$ is controllable. -/
TheoremDoc cart_controllable as "cart_controllable" in "Control"
