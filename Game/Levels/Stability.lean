import Game.Levels.Stability.L01_Poles
import Game.Levels.Stability.L02_SpringDamper
import Game.Levels.Stability.L03_Pendulum
import Game.Levels.Stability.L04_PDControl
import Game.Levels.Stability.L05_ExactLimits
import Game.Levels.Stability.L06_Motion
import Game.Levels.Stability.L07_LyapunovEquation
import Game.Levels.Stability.L08_PositiveDefinite
import Game.Levels.Stability.L09_Certificate

World "Stability"
Title "Continuous-Time Stability"

Introduction "
Many plants do not move in steps. A mass on a spring or a pendulum moves continuously, and is described
by a differential equation:

$$\\dot x(t) = A\\, x(t).$$

Does it come to rest? In this world you will answer this for a mass on a spring, balance a pendulum
although you do not know its parameters exactly, and prove stability in two ways: with the **poles**, and
with a **Lyapunov certificate**.

You will also work differently. The deep theorems, such as the one that connects the poles to the motion,
are already proved in [ControlLib](https://github.com/AnandGokhale/ControlLib). Your job is to find the
right theorem, to check that its assumptions hold, and to connect it with others. This is how most proofs
in Lean are written.
"
