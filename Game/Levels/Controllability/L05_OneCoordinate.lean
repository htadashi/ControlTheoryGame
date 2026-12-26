import Game.Metadata

World "Controllability"
Level 5
Title "Looking at one coordinate"

Introduction "
Next we want to show that some systems are **not** controllable. The trick is to look at one
well-chosen coordinate. Let us practice it on the cart.

The cart coasts for one step, without a push. Afterwards, you observe the state `![1, 3]`. What was the
velocity before?

Remember that a vector is a function of the index. If two functions are equal, so are their values at
each index:

* `have h1 := congrFun h 1` takes the equation `h` between vectors, and gives the name `h1` to the
  equation between their entries number `1`.
* `simp at h1` simplifies the hypothesis `h1` instead of the goal.
"

open Matrix

/-- If the cart coasts for one step, its velocity can be recovered from the next state. -/
Statement (p v : ℝ) (h : !![1, 1; 0, 1] *ᵥ ![p, v] = ![1, 3]) : v = 3 := by
  Hint "The velocity is the entry number `1`. Use `have h1 := congrFun {h} 1`."
  have h1 := congrFun h 1
  Hint "Clean it up with `simp at {h1}`."
  simp at h1
  Hint (hidden := true) "Now `{h1}` is precisely the goal."
  exact h1

Conclusion "
`ext` and `congrFun` are opposites: `ext` *proves* an equation between vectors entry by entry, and
`congrFun` *uses* such an equation at one entry.
"

NewTactic «have»
NewTheorem congrFun
TheoremTab "Vectors"
