import GameApi
import ControlLib.LinearSystems.Controllability.Defs

/--
`M *ᵥ x` is the product of the matrix `M` with the vector `x`. Type `ᵥ` as `\_v`.

Matrices are written `!![1, 1; 0, 1]` (rows separated by `;`), and vectors `![p, v]`.
In Lean, a vector is a function from indices to numbers. The entries of a vector `x` are `x 0`, `x 1`, …: counting starts at `0`.
-/
DefinitionDoc Matrix.mulVec as "*ᵥ" insert "*ᵥ"

/--
The system $x_{k+1} = A x_k + B u_k$ with $n$ states is *controllable* if every state can be
reached from the origin in $n$ steps:

`IsControllable A B` means `∀ x, ∃ u, x = ∑ k, (A ^ k * B) *ᵥ u k`.

Careful: the inputs are numbered backwards. Here `u k` is the input $u_{n-1-k}$, so `u 0` is the last one.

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
