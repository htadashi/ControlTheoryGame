import Game.Metadata
import ControlLib.LinearSystems.Controllability.Controllability

World "Controllability"
Level 6
Title "The lonely tank"

Introduction "
Two leaking tanks stand side by side. A pump feeds the first one, and no pipe leads to the second:

$$
A = \\begin{bmatrix} 1/2 & 0 \\\\ 0 & 1/3 \\end{bmatrix}, \\qquad
B = \\begin{bmatrix} 1 \\\\ 0 \\end{bmatrix}.
$$

No pumping strategy can fill the second tank, so this system is not controllable. The symbol `¬` means
*not*. To prove `¬ P`, assume `P` with `intro h`, and derive a contradiction.

So suppose the system were controllable. Then `h ![0, 1]` would provide inputs which fill only the
second tank. Unpack them with

`obtain ⟨u, hu⟩ := h ![0, 1]`

to get the inputs `u`, and the equation `hu` which they satisfy. (Type `⟨` and `⟩` as `\\<` and
`\\>`.) Then look at the coordinate of the second tank.
"

open LinearSystems Matrix

/-- A tank which is connected to nothing cannot be controlled. -/
Statement : ¬ IsControllable (!![1/2, 0; 0, 1/3] : Matrix (Fin 2) (Fin 2) ℝ) !![1; 0] := by
  Hint "Suppose the system were controllable: `intro h`."
  intro h
  Hint "Then some inputs would fill only the second tank: `obtain ⟨u, hu⟩ := {h} ![0, 1]`."
  obtain ⟨u, hu⟩ := h ![0, 1]
  Hint "Look at the second tank, the coordinate `1`. You did this in the previous level."
  Hint (hidden := true) "Use `have h1 := congrFun {hu} 1`."
  have h1 := congrFun hu 1
  Hint "Compute what `{h1}` says, with `simp [Fin.sum_univ_two] at {h1}`."
  simp [Fin.sum_univ_two] at h1

Conclusion "
`simp` reduced `h1` to `1 = 0`. That is impossible, so the system cannot be controllable.

Testing thousands of input sequences would only have shown that *those* fail. You proved that
all of them do.
"

NewTactic obtain
TheoremTab "Vectors"
