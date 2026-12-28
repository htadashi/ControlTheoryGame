import Game.Levels.Contraction.L01_Reading

World "Contraction"
Level 4
Title "Never further apart"

Introduction "
Suppose the rate satisfies only `0 ≤ c`. Then the distance of two motions may not shrink, but it never becomes larger
than it was at the start.

On paper: $e^{-c(t - a)} \\le 1$, because the exponent is not positive. So

$$\\|x(t) - y(t)\\| \\le e^{-c (t-a)}\\, \\|x(a) - y(a)\\| \\le \\|x(a) - y(a)\\|.$$

Start as in the last level, with `intro t ht` and `contraction_bound`. Then this proof has an intermediate result, and you
can state it as its own goal:

`have h2 : Real.exp (-c * (t - a)) ≤ 1`

You prove it first, and then it is in your context as `h2`. For the proof, there is the theorem `Real.exp_le_one_iff`.
It says `Real.exp x ≤ 1 ↔ x ≤ 0`, so `rw` turns the claim into one about the exponent.

The last step multiplies an inequality by a length. This is beyond `linarith`, which only *adds* inequalities. Its
stronger brother `nlinarith` also tries products. You can give it facts that help, in brackets. Here it needs to know
that a length is not negative, which is the theorem
`norm_nonneg v : 0 ≤ ‖v‖`.
"

/-- `Real.exp x ≤ 1 ↔ x ≤ 0` -/
TheoremDoc Real.exp_le_one_iff as "Real.exp_le_one_iff" in "Real"

/-- `norm_nonneg v : 0 ≤ ‖v‖`: the length of a vector is not negative. -/
TheoremDoc norm_nonneg as "norm_nonneg" in "Real"

open Set ContinuousSystem

/-- If the rate is not negative, two motions never move further apart than at the start. -/
Statement {n m p : ℕ}
    {s : ContinuousSystem (Fin n → ℝ) (Fin m → ℝ) (Fin p → ℝ)} {u : ℝ → Fin m → ℝ} {c a b : ℝ}
    (hcon : s.IsContractingOn u univ (fun x y => ‖x - y‖) c) (hc : 0 ≤ c) (hab : a < b)
    {x y : ℝ → Fin n → ℝ} (hx : s.IsTrajectoryOn u x (Icc a b)) (hy : s.IsTrajectoryOn u y (Icc a b)) :
    ∀ t ∈ Icc a b, ‖x t - y t‖ ≤ ‖x a - y a‖ := by
  Hint "Start as in the last level: `intro t ht`."
  intro t ht
  Hint (strict := true) (hidden := true) "Use `have h1 := contraction_bound {hcon} {hab} {hx} {hy} {t} {ht}`."
  have h1 := contraction_bound hcon hab hx hy t ht
  Hint (strict := true) "Now state the intermediate result: `have h2 : Real.exp (-c * ({t} - a)) ≤ 1`."
  have h2 : Real.exp (-c * (t - a)) ≤ 1
  · Hint "Turn this into a statement about the exponent: `rw [Real.exp_le_one_iff]`."
    rw [Real.exp_le_one_iff]
    Hint "You need `a ≤ {t}`, which is hidden in `{ht}`. Unpack it: `obtain ⟨hat, htb⟩ := {ht}`."
    obtain ⟨hat, htb⟩ := ht
    Hint "This is a product of two inequalities, `{hc}` and `{hat}`. Use `nlinarith`."
    nlinarith
  Hint (strict := true) "Combine `{h1}` and `{h2}`: `nlinarith [norm_nonneg (x a - y a)]`."
  nlinarith [norm_nonneg (x a - y a)]

Conclusion "
Two motions that start close to each other stay close. In practice this means that a small error in the initial state
stays small, for all times.

You wrote a proof with an intermediate result. In longer proofs you will see many of them: each `have` is a small
theorem of its own.
"

NewTactic nlinarith
NewTheorem Real.exp_le_one_iff norm_nonneg
TheoremTab "Contraction"
