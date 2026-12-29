# Tuttminx: an upper bound for God's number

The Tuttminx is a twisty puzzle in the shape of a truncated icosahedron, with 12 pentagons and 20 hexagons.

| Metric | Bound | Previously listed | Here | Proof | In Lean 4 |
|---|---|---|---|---|---|
| Face turns | upper | none found | **453** | [face-turns/PROOF.md](face-turns/PROOF.md) | only the weaker 465, with no search result assumed; Lean's compiler is trusted too ([lean](face-turns/lean/README.md)) |

One move turns one face by any amount. "None found": the row in the [God's Algorithm table](https://www.speedsolving.com/wiki/index.php/God%27s_Algorithm) of the speedsolving.com wiki had no upper bound on 26 December 2026, and we found none elsewhere. There may be one that we missed. We have no lower bound.

**Status.** Computer proof. All 27 stages were searched in full by two separately written programs. Nobody outside has reviewed it. The programs, the Lean files and this text were written with an AI system.

## Credits

Names are the ones shown on the posts. None of these people took part in this work or has reviewed it.

- **Ben Whitmore**: the idea of turning fewer and fewer faces, proposed for the Megaminx in the thread [Development of a Megaminx solver](https://www.speedsolving.com/threads/development-of-a-megaminx-solver.93202/) (post 10, August 2024).
- Solving a puzzle in stages through smaller and smaller groups goes back to **Morwen Thistlethwaite** and **Herbert Kociemba**, on the 3x3x3.

The stages, the way they are linked, the detours and all programs were made for this project. Someone may have used similar ideas before. No code or tables were copied.
