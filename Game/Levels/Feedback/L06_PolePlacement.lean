import Game.Metadata

World "Feedback"
Level 6
Title "Pole placement"

Introduction "
Time to design something. The plant

$$x_{k+1} = 2\\, x_k + u_k$$

is unstable: its pole is $2$, so the deviation doubles at every step. With $u_k = -K x_k$, the pole
becomes $2 - K$. We want it at $1/2$, so that the deviation *halves* instead.

The goal `∃ K : ℝ, 2 - K = 1 / 2` says that a suitable gain exists. To prove it, supply one: work out
`K` by hand, and type `use` followed by your value.

You are then left with a statement about concrete numbers. The tactic `norm_num` checks those.
"

/-- Some gain $K$ moves the pole from $2$ to $1/2$. -/
Statement : ∃ K : ℝ, 2 - K = 1 / 2 := by
  Hint "Which `K` solves `2 - K = 1 / 2`? Type `use`, then your value."
  use 3 / 2
  Hint "Let Lean check your design with `norm_num`."
  norm_num

Conclusion "
A design problem is an *existence* statement, and its proof has two parts:

* `use 3 / 2` *chose* the gain. The goal that remained, `2 - 3 / 2 = 1 / 2`, was its specification.
* `norm_num` *proved* that the gain meets the specification.

Lean accepts any choice in the first part. But a wrong gain leaves you with a goal that cannot be proved.
"

NewTactic use norm_num
