import Game.Levels.Stability.L02_SpringDamper

World "Stability"
Level 5
Title "The exact limits"

Introduction "
You showed that `0 < k` and `0 < c` are *sufficient* for the mass on a spring to be stable. But are these
conditions also *necessary*? Perhaps some other parameters work as well, and we are too careful.

This is an *if and only if*, written `↔`. To prove `P ↔ Q`, use `constructor` again. It gives you two goals:
`P → Q`, and `Q → P`.

You have already proved one direction, so do not prove it again: use `isHurwitz_springDamper`.
"

open LinearSystems Matrix

/-- The mass on a spring has stable poles exactly when $k$ and $c$ are positive. -/
Statement (k c : ℝ) : IsHurwitz !![0, 1; -k, -c] ↔ 0 < k ∧ 0 < c := by
  Hint "Split the equivalence with `constructor`."
  constructor
  · Hint "First direction: assume that the matrix is Hurwitz, with `intro h`."
    intro h
    Hint (hidden := true) "Use the two conditions, as for the pendulum:
    `rw [isHurwitz_fin_two_iff] at {h}`."
    rw [isHurwitz_fin_two_iff] at h
    Hint (hidden := true) "Give both theorems to `simp`: `simp [det_fin_two, trace_fin_two] at {h}`."
    simp [det_fin_two, trace_fin_two] at h
    Hint (hidden := true) "Now `{h}` is precisely the goal."
    exact h
  · Hint "Second direction: assume that both parameters are positive, with `intro h`."
    intro h
    Hint (hidden := true) "Unpack the *and*: `obtain ⟨hk, hc⟩ := {h}`."
    obtain ⟨hk, hc⟩ := h
    Hint "You have proved this before! Use `isHurwitz_springDamper` like a function, followed by the proofs
    of its two hypotheses."
    Hint (hidden := true) "Type `exact isHurwitz_springDamper {hk} {hc}`."
    exact isHurwitz_springDamper hk hc

Conclusion "
Now you know the *exact* region of stable parameters, not only a safe part of it. Outside of it, there is
nothing to be found.

You have used `∧` and `↔` in both roles:

* in the *goal*, you split them with `constructor`;
* in a *hypothesis*, you unpack an `∧` with `obtain`, and you rewrite with an `↔`.
"

TheoremTab "Stability"
