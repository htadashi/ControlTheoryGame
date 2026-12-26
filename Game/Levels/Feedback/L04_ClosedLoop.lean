import Game.Metadata

World "Feedback"
Level 4
Title "The closed-loop pole"

Introduction "
On paper, you would now collect the terms in $x_k$:

$$x_{k+1} = a x_k + b u_k = a x_k - b K x_k = (a - bK)\\, x_k.$$

The number $a - bK$ is the **closed-loop pole**.

The first step is the substitution you already know. After that, the two sides are equal but not
identical, so `rfl` will not do. The tactic `ring` does the algebra: expanding, collecting and
reordering.
"

/-- Under the feedback $u_k = -K x_k$, the closed-loop pole is $a - bK$. -/
Statement (a b K x u : ℝ) (hu : u = -K * x) : a * x + b * u = (a - b * K) * x := by
  Hint "Substitute the control law first."
  rw [hu]
  Hint "Only algebra is left: use `ring`."
  ring

Conclusion "
Feedback changed the dynamics: the pole moved from $a$ to $a - bK$, and you choose $K$.

Note that `ring` knows nothing about your hypotheses. That is why you had to substitute `hu` first.
"

NewTactic ring
