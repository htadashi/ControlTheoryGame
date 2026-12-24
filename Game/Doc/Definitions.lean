import GameApi
import ControlLib.LinearSystems.Controllability.Defs

/--
`M *ᵥ x` is the product of the matrix `M` with the vector `x`. Type `ᵥ` as `\_v`.

Matrices are written `!![1, 1; 0, 1]` (rows separated by `;`), and vectors `![p, v]`.
The entries of a vector `x` are `x 0`, `x 1`, …: counting starts at `0`.
-/
DefinitionDoc Matrix.mulVec as "*ᵥ" insert "*ᵥ"

/--
The system $x(t+1) = A x(t) + B u(t)$ with $n$ states is *controllable* if every state can be
reached from the origin in $n$ steps:

`IsControllable A B` means `∀ x, ∃ u, x = ∑ k, (A ^ k * B) *ᵥ u k`.

Here `u k` is the input applied `k` steps *before the end*, so `u 0` is the last input.

From ControlLib.
-/
DefinitionDoc LinearSystems.IsControllable as "IsControllable"

/--
The controllability matrix $\begin{bmatrix} B & AB & \cdots & A^{n-1}B \end{bmatrix}$.

From ControlLib.
-/
DefinitionDoc LinearSystems.controllabilityMatrix as "controllabilityMatrix"

/-- The rank of a matrix: the dimension of the space spanned by its columns. -/
DefinitionDoc Matrix.rank as "rank"
