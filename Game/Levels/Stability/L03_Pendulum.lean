import Game.Metadata
import ControlLib.LinearSystems.Stability.Continuous.Hurwitz

World "Stability"
Level 3
Title "The inverted pendulum"

Introduction "
Balance a broomstick on your hand. Near the upright position, gravity pushes the stick *away* from the
equilibrium. With a gravity term $g > 0$ and a friction coefficient $c$, the angle and its velocity satisfy

$$
\\dot x = \\begin{bmatrix} 0 & 1 \\\\ g & -c \\end{bmatrix} x.
$$

Can friction alone keep it upright? Show that the matrix is *not* Hurwitz, whatever `c` is.

You know how to prove a *not*: assume the opposite, and look for a contradiction. So the first step is `intro h`, which
gives you the hypothesis `h`, saying that the matrix *is* Hurwitz. After that, two things are new.

* `rw [isHurwitz_fin_two_iff] at h` rewrites this hypothesis instead of the goal.
* `linarith` proves inequalities by combining those in your context. It also finds contradictions: if two
  hypotheses cannot both be true, `linarith` closes the goal.

The rewritten `h` is an *and*. You unpack it with `obtain ⟨hdet, htr⟩ := h`, which gives you both parts.
"

open LinearSystems Matrix

/-- Friction alone cannot make the matrix of an inverted pendulum Hurwitz. -/
Statement (g c : ℝ) (hg : 0 < g) : ¬ IsHurwitz !![0, 1; g, -c] := by
  Hint "Assume the opposite: `intro h`."
  intro h
  Hint "Find out what `{h}` says about the matrix: `rw [isHurwitz_fin_two_iff] at {h}`."
  rw [isHurwitz_fin_two_iff] at h
  Hint "Unpack both conditions: `obtain ⟨hdet, htr⟩ := {h}`."
  obtain ⟨hdet, htr⟩ := h
  Hint "One of the two conditions is impossible. Which one? Simplify it with `simp … at …`."
  Hint (hidden := true) "Use `simp [det_fin_two] at {hdet}`."
  simp [det_fin_two] at hdet
  Hint "Now `{hdet}` and `{hg}` contradict each other. Tell Lean to notice: `linarith`."
  linarith

Conclusion "
The determinant is $-g$, whatever $c$ is. So damping cannot make this matrix Hurwitz.

What does that mean for the motion of the stick? You will find out in level 6. But it is already clear that we
need something else to get a Hurwitz matrix: feedback.
"

NewTactic linarith
TheoremTab "Stability"
