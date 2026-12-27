import Game.Levels.Feedback
import Game.Levels.Controllability
import Game.Levels.Stability
import Game.Levels.Contraction

Title "Control Theory Game"

Introduction "
# Welcome to the Control Theory Game!

Engineers trust controllers to fly aircraft and to run power plants. Simulations and tests show that a
controller worked in the cases that were tried. A **proof** shows that it works in all of them.

In this game you prove results of control theory in **Lean**, a programming language which checks every
step. You should have seen linear systems before, but you need no experience with Lean: you will learn
it on the way, while solving control problems.

Click on **Closing the Loop** to start.
"

Conclusion "
You completed all the worlds. Thank you for playing!
"

Info "
# Control Theory Game

**Repository:** [htadashi/ControlTheoryGame](https://github.com/htadashi/ControlTheoryGame)

## Credits

* The definitions of controllability, stability and contraction, and the main theorems about them, come from
  [ControlLib](https://github.com/AnandGokhale/ControlLib), by Anand Gokhale, George J. Pappas and
  Francesco Bullo (Apache 2.0 license).
* The way Lean is introduced along with the subject is inspired by the
  [Real Analysis Game](https://github.com/alexkontorovich/realanalysisgame), by Alex Kontorovich.
* The game runs on [lean4game](https://github.com/leanprover-community/lean4game), and uses
  [Mathlib](https://github.com/leanprover-community/mathlib4).
"

Languages "en"
CaptionShort "Prove that your controller works."
CaptionLong "Learn Lean by doing control theory: close a feedback loop, stabilize an unstable plant, find out which systems can be controlled, prove stability with poles and Lyapunov certificates, and develop contraction theory from its definition. No experience with Lean needed."
Prerequisites "Basic linear systems: states, inputs, feedback, matrices"
CoverImage "images/cover.png"

Dependency Feedback → Controllability → Stability → Contraction

open LinearSystems Matrix Set ContinuousSystem

/-! Build the game. Show's warnings if it found a problem with your game. -/
MakeGame
