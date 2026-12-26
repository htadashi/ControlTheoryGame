# Control Theory Game

**[▶ Play online](https://adam.math.hhu.de/g/htadashi/controltheorygame)**, in your browser, with nothing to
install.

Learn the [Lean](https://lean-lang.org) proof assistant by doing control theory. The game is meant for
people who have seen linear systems, but not Lean. Each tactic is introduced when a control problem
calls for it.

| World | Contents |
|---|---|
| Closing the Loop | Feedback, equilibria, pole placement, free response, stabilizing an unstable plant |
| Controllability | Steering a cart, an uncontrollable tank, Kalman's rank test, changing an actuator |

The definitions of the second world come from [ControlLib](https://github.com/AnandGokhale/ControlLib).
The game runs on [lean4game](https://github.com/leanprover-community/lean4game).

## Running the game locally

Open the repository in VS Code and choose `Dev Containers: Reopen in Container` (this needs Docker). The
game is then at http://localhost:3000. After changing a level, run `lake build` and reload the page.
There are [other ways to run it](https://github.com/leanprover-community/lean4game/blob/main/doc/game/running_locally.md).

## Publishing

Push to `main` and wait for the `build-and-deploy` action to finish. Then import the repository at
https://adam.math.hhu.de/import. Repeat this for every update.

## Notes for developers

- Levels are in `Game/Levels/<World>/`, and the inventory texts are in `Game/Doc/`.
- **Versions:** ControlLib is pinned to `v1.0`, which needs Lean `v4.36.0`. Update `lean-toolchain` and the
  ControlLib version in `lakefile.lean` together.
- **Mathlib imports:** when a level imports a new ControlLib file, also list the Mathlib files it imports
  in `Game/Metadata.lean`. The comment there explains why.
- **Formulas:** if a `$$` formula spans several lines, put both `$$` on lines of their own. Otherwise the
  game does not render it.
- **Notation:** discrete-time systems are written $x_{k+1} = A x_k + B u_k$, and time is called `k` in Lean,
  too. ControlLib's `IsControllable` numbers the inputs backwards: its `u k` is $u_{n-1-k}$.
