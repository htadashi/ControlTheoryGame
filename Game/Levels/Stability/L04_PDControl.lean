import Game.Metadata
import ControlLib.LinearSystems.Stability.Continuous.Hurwitz

World "Stability"
Level 4
Title "Balancing with PD control"

Introduction "
Now a motor acts on the pendulum. We use **PD control**: the torque is $u = -k_p\\, x_1 - k_d\\, x_2$, where
$x_1$ is the angle and $x_2$ its velocity. We neglect the friction. Then the closed loop is

$$
\\dot x = \\begin{bmatrix} 0 & 1 \\\\ g - k_p & -k_d \\end{bmatrix} x.
$$

There is a complication: you do not know `g` exactly, since it depends on the load. The data sheet only
guarantees `hg : g ≤ 10`. To be safe, you choose a gain with `hp : 10 < kp`, and any `kd` with
`hd : 0 < kd`.

Show that this controller works for **every** load that the data sheet allows.
"

open LinearSystems Matrix

/-- One PD controller makes the closed loop Hurwitz for all pendulums with $g \le 10$. -/
Statement (g kp kd : ℝ) (hg : g ≤ 10) (hp : 10 < kp) (hd : 0 < kd) :
    IsHurwitz !![0, 1; g - kp, -kd] := by
  Hint (hidden := true) "Start with `rw [isHurwitz_fin_two_iff]` and `constructor`."
  rw [isHurwitz_fin_two_iff]
  constructor
  · Hint (hidden := true) "Compute the determinant: `simp [det_fin_two]`."
    simp [det_fin_two]
    Hint "None of your hypotheses says this directly. But `{hg}` and `{hp}` together do! This is a job for
    `linarith`."
    linarith
  · Hint (hidden := true) "Compute the trace: `simp [trace_fin_two]`."
    simp [trace_fin_two]
    Hint (hidden := true) "Use `exact {hd}`, or let `linarith` find it."
    linarith

Conclusion "
This is a **robust** design: with one controller, the closed loop is Hurwitz for every plant within the
specification, including those that nobody has tested.

The proof is the usual argument, $g \\le 10 < k_p$. You did not have to spell it out, since `linarith`
combines such inequalities for you.
"

TheoremTab "Stability"
