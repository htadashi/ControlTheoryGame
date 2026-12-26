import Game.Metadata
import ControlLib.LinearSystems.Controllability.Controllability

World "Controllability"
Level 3
Title "From pushes to a definition"

Introduction "
A system is called **controllable** if its inputs can take it from the origin to every state. For $n$
states, we allow $n$ steps. Unrolling the recurrence $x_{k+1} = A x_k + B u_k$ from $x_0 = 0$ gives

$$x_n = B\\, u_{n-1} + A B\\, u_{n-2} + \\cdots + A^{n-1} B\\, u_0.$$

ControlLib takes this sum as its definition. There, `IsControllable A B` means

`∀ x, ∃ u, x = ∑ k, (A ^ k * B) *ᵥ u k`.

No recurrence is in sight! Does this really say what we want? Let us check it for two states: if two
steps of the recurrence can reach every `z`, then the system is controllable in the sense of ControlLib.

You need two new tools.

* **Using an existence statement.** The hypothesis `h` says that inputs exist for *every* target, so
  `h z` says that they exist for `z`. To get hold of them, unpack this fact with

  `obtain ⟨u₀, u₁, hu⟩ := h z`

  which gives you `u₀`, `u₁`, and the equation `hu` which they satisfy. Type `⟨`, `⟩`, `₀` and `₁` as
  `\\<`, `\\>`, `\\0` and `\\1`.
* **Giving facts to `simp`.** The definition contains a sum `∑ k`. For two steps, it is the term for
  `k = 0` plus the term for `k = 1`. This is a theorem in Lean's library, called `Fin.sum_univ_two`. Put
  it in brackets, as you did with `rw`, and `simp` will use it: `simp [Fin.sum_univ_two]`.
"

/--
If two steps of $x_{k+1} = A x_k + B u_k$ can take a system with two states from the origin to every
state, then it is controllable.
-/
TheoremDoc isControllable_of_two_steps as "isControllable_of_two_steps" in "Control"

open LinearSystems Matrix

/-- If a system with two states can reach every state in two steps, then it is controllable. -/
Statement isControllable_of_two_steps {m : ℕ} {A : Matrix (Fin 2) (Fin 2) ℝ}
    {B : Matrix (Fin 2) (Fin m) ℝ}
    (h : ∀ z, ∃ u₀ u₁, z = A *ᵥ (A *ᵥ 0 + B *ᵥ u₀) + B *ᵥ u₁) : IsControllable A B := by
  Hint "The definition of `IsControllable` starts with `∀`. You do not see it in the goal, but
  `intro z` works anyway."
  intro z
  Hint "How can the recurrence reach `{z}`? Unpack `{h} {z}` with
  `obtain ⟨u₀, u₁, hu⟩ := {h} {z}`."
  obtain ⟨u₀, u₁, hu⟩ := h z
  Hint "Now supply the inputs of the sum, as `use ![…, …]`. The first one belongs to `k = 0`, where it
  is multiplied by `A ^ 0 * B`. Which of `{u₀}` and `{u₁}` is that?"
  Hint (hidden := true) "In the recurrence, the *last* input is multiplied by `B` alone. So type
  `use ![{u₁}, {u₀}]`."
  Branch
    use ![u₀, u₁]
    Hint "Are you sure about the order? In the sum, the first input is multiplied by `B`, and the second
    one by `A * B`. Compare this with `{hu}`. You can go back with *Retry*."
  use ![u₁, u₀]
  Hint "Substitute the formula for the target: `rw [{hu}]`."
  rw [hu]
  Hint "On the left is the recurrence, and on the right is the sum. Expand the sum with
  `Fin.sum_univ_two`. After simplification, both sides have the same two terms, but in opposite orders.
  The theorem `add_comm`, which says that `a + b = b + a`, takes care of that. Give both theorems to
  `simp`."
  Hint (hidden := true) "Type `simp [Fin.sum_univ_two, add_comm]`."
  simp [Fin.sum_univ_two, add_comm]

Conclusion "
The definition does say what we want. You also found out how to read it: ControlLib numbers the
inputs **backwards**. Its `u 0` is multiplied by $B$ alone, so it is the *last* input, $u_1$, and its
`u 1` is the *first* one, $u_0$.

The same is true for $n$ states and $n$ steps, where `u k` is the input $u_{n-1-k}$. The converse holds
as well: a controllable system can reach every state through the recurrence.
"

NewTactic obtain
NewDefinition LinearSystems.IsControllable
NewTheorem Fin.sum_univ_two add_comm
TheoremTab "Vectors"
