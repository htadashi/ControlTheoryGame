import Game.Levels.Feedback.L01_Setpoint
import Game.Levels.Feedback.L02_Prediction
import Game.Levels.Feedback.L03_ControlLaw
import Game.Levels.Feedback.L04_ClosedLoop
import Game.Levels.Feedback.L05_Equilibrium
import Game.Levels.Feedback.L06_PolePlacement
import Game.Levels.Feedback.L07_Simulation
import Game.Levels.Feedback.L08_FreeResponse
import Game.Levels.Feedback.L09_Stabilization

World "Feedback"
Title "Closing the Loop"

Introduction "
A plant with one state $x$ and one input $u$ evolves in discrete time:

$$x(t+1) = a \\, x(t) + b \\, u(t).$$

Think of $x$ as how far a room is from its desired temperature, and of $u$ as the heating power.
If $|a| > 1$, the plant is unstable: left alone, a small error grows.

By the end of this world you will have designed a controller that tames such a plant, and a computer
will have checked that it works **for every initial state and at every time**. That is more than any
simulation can tell you.

You need no experience with Lean. Each level introduces one new tool, when the control problem
calls for it.
"
