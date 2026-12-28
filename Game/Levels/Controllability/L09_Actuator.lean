import Game.Metadata
import ControlLib.LinearSystems.Controllability.Controllability

World "Controllability"
Level 9
Title "Boss: the replacement motor"

Introduction "
The motor of a controllable machine breaks. The replacement delivers `c` times the force for the same
command, so that $B$ becomes $cB$, which Lean writes as `c • B`. Here $c$ can be small, large, or even
negative (somebody swapped the wires), but not zero.

Show that the machine is still controllable, whatever its size.

**Idea.** Take a target `x`. The old motor could reach it with some inputs `u`. Which commands make the
new motor do the same?

A sequence of inputs is a function of `k`. You write it as `fun k => …`, for example
`fun k => 2 • u k` to double every input.

Two theorems let you move a scalar out of the product of a matrix `M` and a vector `v`:

* `mulVec_smul` says `M *ᵥ (c • v) = c • (M *ᵥ v)`;
* `smul_mulVec` says `(c • M) *ᵥ v = c • (M *ᵥ v)`.

The names list the operations from the outside to the inside: `mulVec` is `*ᵥ`, and `smul` is `•`. Give both to
`simp`, together with the hypothesis that `c` is not zero.
"

open LinearSystems Matrix

/-- Scaling the actuator by `c ≠ 0` preserves controllability. -/
Statement {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (c : ℝ)
    (hc : c ≠ 0) (h : IsControllable A B) : IsControllable A (c • B) := by
  Hint (hidden := true) "Take an arbitrary target state: `intro x`."
  intro x
  Hint "How did the old motor reach `{x}`? The fact `{h} {x}` says that suitable inputs exist. Unpack
  them with `obtain`, as you did for the lonely tank."
  Hint (hidden := true) "Use `obtain ⟨u, hu⟩ := {h} {x}`."
  obtain ⟨u, hu⟩ := h x
  Hint "The new motor multiplies everything by `{c}`, so divide the old inputs `{u}` by `{c}`."
  Hint (hidden := true) "Use `use fun k => {c}⁻¹ • {u} k`. Type `⁻¹` as `\\-1` and `•` as `\\smul`."
  use fun k => c⁻¹ • u k
  Hint (hidden := true) "Substitute the old formula for the target: `rw [{hu}]`."
  rw [hu]
  Hint "The factors `{c}` and `{c}⁻¹` cancel. Use
  `simp [mulVec_smul, smul_mulVec, {hc}]`."
  simp [mulVec_smul, smul_mulVec, hc]

Conclusion "
**World complete!** You proved a robustness result for linear systems of every size: multiplying $B$ by a
nonzero number preserves controllability, because dividing every old command by $c$ reproduces its effect.

Other changes of the actuator can destroy controllability. Imagine a motor that moves the *position* of
the cart, but not its velocity: it certainly does something, but the velocity is now out of reach.

You can now read and use the definition of controllability as researchers formalize it, prove that a
system has the property, prove that a system lacks it, and apply the rank test.
"

NewTheorem Matrix.mulVec_smul Matrix.smul_mulVec
TheoremTab "Vectors"
