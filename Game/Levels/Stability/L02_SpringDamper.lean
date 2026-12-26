import Game.Metadata
import ControlLib.LinearSystems.Stability.Continuous.Hurwitz

World "Stability"
Level 2
Title "Every spring, every damper"

Introduction "
The last level was about one particular mass. A manufacturer sells thousands of variants, with different
springs and dampers. For a unit mass, a spring constant $k$ and a damping coefficient $c$,

$$
\\dot x = \\begin{bmatrix} 0 & 1 \\\\ -k & -c \\end{bmatrix} x.
$$

Show that *all* of them are Hurwitz. You know only that `k` and `c` are positive: these are the hypotheses
`hk : 0 < k` and `hc : 0 < c`.

Start as in the last level. This time, `simp` cannot finish on its own: it does not know that `k` is
positive. It simplifies the goal as far as it can, and leaves the rest to you.
"

/-- The mass-spring-damper `!![0, 1; -k, -c]` is Hurwitz if `0 < k` and `0 < c`. -/
TheoremDoc isHurwitz_springDamper as "isHurwitz_springDamper" in "Stability"

open LinearSystems Matrix

/-- With a spring and a damper, a mass always has stable poles. -/
Statement isHurwitz_springDamper {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
    IsHurwitz !![0, 1; -k, -c] := by
  Hint (hidden := true) "Start with `rw [isHurwitz_fin_two_iff]`."
  rw [isHurwitz_fin_two_iff]
  Hint (hidden := true) "Split the goal with `constructor`."
  constructor
  · Hint (hidden := true) "Compute the determinant: `simp [det_fin_two]`."
    simp [det_fin_two]
    Hint "What remains is one of your hypotheses."
    exact hk
  · Hint (hidden := true) "Compute the trace: `simp [trace_fin_two]`."
    simp [trace_fin_two]
    Hint (hidden := true) "What remains is one of your hypotheses."
    exact hc

Conclusion "
You proved infinitely many systems stable at once. Look at which hypothesis was used where: the
determinant needs the spring, and the trace needs the damper.

The theorem is now in your inventory as `isHurwitz_springDamper`.
"

TheoremTab "Stability"
