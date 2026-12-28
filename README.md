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
| Continuous-Time Stability | Poles, an inverted pendulum with PD control, exponential stability, Lyapunov certificates |
| Contraction | Reading a definition, and deriving its consequences: uniqueness, equilibria, arbitrary external forces |

The definitions of controllability, stability and contraction, and the main theorems about them, come from
[ControlLib](https://github.com/AnandGokhale/ControlLib).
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
- **Downloading Mathlib:** use `lake exe cache get $(python3 scripts/mathlib_imports.py)`, as the CI does. With
  this version of Mathlib, `lake exe cache get Game` finds nothing, and Mathlib would be compiled from source.
- **Theorems:** when a theorem from the library first appears, the level says what it states. The inventory alone is
  not enough, since beginners do not know that they should look there.
- **Formulas:** if a `$$` formula spans several lines, put both `$$` on lines of their own. Otherwise the
  game does not render it.
- **Not equal:** write `x ≠ 0` as code. The game displays `\neq` in formulas incorrectly.
- **Notation:** discrete-time systems are written $x_{k+1} = A x_k + B u_k$, and time is called `k` in Lean,
  too. Continuous-time systems are written $\dot x = A x + B u$. ControlLib's `IsControllable`
  numbers the inputs backwards: its `u k` is $u_{n-1-k}$.

## Credits and citation

The game builds on ControlLib. If you use the game in your work, please also cite the library:

```bibtex
@misc{AG-GJP-FB:26-ControlLib,
  author       = {Anand Gokhale and George J. Pappas and Francesco Bullo},
  title        = {{ControlLib}: A Formal Library for Control Theory in {Lean 4}},
  year         = {2026},
  howpublished = {\url{https://github.com/AnandGokhale/ControlLib}},
  note         = {Version 1.0.0}
}
```

The game runs on [lean4game](https://github.com/leanprover-community/lean4game), developed by Alexander Bentkamp, Jon
Eugster and Marcus Zibrowius. It is hosted on the public [Lean Game Server](https://adam.math.hhu.de) at Heinrich Heine
University Düsseldorf. Many thanks to them for making both available to the community!

The way Lean is introduced along with the subject is inspired by the
[Real Analysis Game](https://github.com/alexkontorovich/realanalysisgame), by Alex Kontorovich.

This is an independent project. It is not affiliated with or endorsed by the projects and institutions named above.

## License

The game is available under the MIT license, see [LICENSE](LICENSE). It started from the
[GameSkeleton](https://github.com/hhu-adam/GameSkeleton) template, by Jon Eugster. ControlLib is a separate project,
under the Apache 2.0 license.
