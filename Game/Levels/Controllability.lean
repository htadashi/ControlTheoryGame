import Game.Levels.Controllability.L01_Push
import Game.Levels.Controllability.L02_TwoPushes
import Game.Levels.Controllability.L03_Definition
import Game.Levels.Controllability.L04_CartControllable
import Game.Levels.Controllability.L05_OneCoordinate
import Game.Levels.Controllability.L06_LonelyTank
import Game.Levels.Controllability.L07_RankTest
import Game.Levels.Controllability.L08_RankOfCart
import Game.Levels.Controllability.L09_Actuator

World "Controllability"
Title "Controllability"

Introduction "
A cart has two states, position and velocity, but only one input: a push. Can you bring it to *any*
position with *any* velocity, using pushes alone?

Now the state is a vector and the model uses matrices:

$$x_{k+1} = A\\, x_k + B\\, u_k.$$

In this world you will steer a cart, find a tank that no pump can fill, and use Kalman's rank test.
The definition of controllability and the rank test come from
[ControlLib](https://github.com/AnandGokhale/ControlLib), a library of formalized control theory.
"
