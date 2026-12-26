import GameApi

/-- `exact h` closes the goal when `h` is precisely a proof of it. -/
TacticDoc exact

/-- `rfl` closes a goal of the form `A = A`, where both sides are the same. -/
TacticDoc rfl insert "rfl"

/--
If `h : A = B`, then `rw [h]` replaces every `A` in the goal by `B`.

* `rw [h₁, h₂]` rewrites with `h₁` first, then with `h₂`.
* `rw [← h]` rewrites backwards, from `B` to `A`. Type `←` as `\l`.
* `rw [h] at h'` rewrites in the hypothesis `h'` instead of the goal.

`rw` also works when `h` is an equivalence `P ↔ Q`. After rewriting, it tries `rfl`.
-/
TacticDoc rw insert "rw [$,]"

/--
`ring` proves equalities that follow from the rules of algebra (expanding, collecting terms,
reordering). It does not look at your hypotheses, so rewrite with those first.
-/
TacticDoc ring

/--
`intro x` moves the first thing after `∀`, or the assumption before a `→`, into your context
under the name `x`. `intro x hx` does it twice.

To prove `¬ P`, use `intro h` to assume `P`; you then have to find a contradiction.
-/
TacticDoc intro

/--
If the goal is `∃ K, P K`, then `use 5` claims that `K = 5` works, and leaves `P 5` to prove.
`use a, b` supplies two values in a row.
-/
TacticDoc use

/--
`norm_num` proves statements about concrete numbers, such as `2 - 3 / 2 = 1 / 2`.

`norm_num [h]` also uses `h`, like `simp [h]`.
-/
TacticDoc norm_num

/--
`induction' k with k ih` proves a statement for all times `k : ℕ`. It leaves two goals:

* the statement at time `0`;
* the statement at time `k + 1`, where `ih` says that it holds at time `k`.
-/
TacticDoc induction' insert "induction' $_ with $_ $_"

/-- To prove that two vectors are equal, `ext i` asks you to prove that their `i`-th entries are. For two
matrices, use `ext i j`. -/
TacticDoc ext

/-- If `i : Fin 2`, then `fin_cases i` splits the goal in two: one for `i = 0`, one for `i = 1`. -/
TacticDoc fin_cases

/--
`simp` simplifies the goal, and closes it if it becomes trivial. It knows how to multiply concrete
matrices.

* `simp [h]` also uses `h`, which can be a hypothesis or a theorem.
* `simp at h` simplifies the hypothesis `h`. If `h` becomes `False`, the goal is closed.
-/
TacticDoc simp insert "simp [$,]"

/--
`have h := proof` adds the fact shown by `proof` to your context, under the name `h`.

`have h : P` states an intermediate result `P`. You prove it first, and then it is in your context as `h`.
-/
TacticDoc «have» insert "have $_ := $"

/--
If `h : ∃ u, P u`, then `obtain ⟨u, hu⟩ := h` gives you such a `u`, together with `hu : P u`.
For `h : ∃ u v, P u v`, use `obtain ⟨u, v, hu⟩ := h`.
If `h : P ∧ Q`, then `obtain ⟨hP, hQ⟩ := h` gives you both parts.
Type `⟨` and `⟩` as `\<` and `\>`.
-/
TacticDoc obtain insert "obtain ⟨$_, $_⟩ := $"

/--
`constructor` splits a goal that consists of two parts:

* `P ∧ Q` becomes the goals `P` and `Q`;
* `P ↔ Q` becomes the goals `P → Q` and `Q → P`.
-/
TacticDoc constructor

/--
`linarith` proves equalities and inequalities by adding up multiples of those in your context. It also
closes any goal if your hypotheses contradict each other in this way.

It treats products of variables, such as `x * y`, as unknowns.
-/
TacticDoc linarith

/-- `unfold f` replaces the name `f` by its definition. `unfold f at h` does it in the hypothesis `h`. -/
TacticDoc unfold

/--
If the theorem `h` concludes what the goal says, then `apply h` replaces the goal by the assumptions of `h`
which remain to be proved.
-/
TacticDoc apply

/--
`nlinarith` is like `linarith`, but it also multiplies your hypotheses with each other. You can give it further facts, as
in `nlinarith [norm_nonneg x, sq_nonneg y]`.
-/
TacticDoc nlinarith
