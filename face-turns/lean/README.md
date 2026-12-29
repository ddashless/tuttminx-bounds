# Lean proof: every Tuttminx position can be solved in 465 face turns

One move turns one of the 32 faces by any amount.

    theorem Tuttminx.tuttminx_upper_bound : SolvableWithin all all 465

The theorem has no hypotheses: **no search result is assumed**. Lean runs all the searches itself.

The number is weaker than the 453 that our C++ searches give, see [the proof](../PROOF.md). **The 453 is not proved in Lean.**

## What has to be trusted

The searches are too large for Lean's kernel, so this is **not** a kernel-only proof.
They are checked with `native_decide`: Lean compiles the program, runs it, and accepts the answer. Some small tables are checked the same way.

So the result relies on Lean's kernel and also on Lean's compiler, its runtime (with the GMP number library), and the C compiler that comes with Lean.
Lean reports this as the axiom `Lean.ofReduceBool`. The other axioms are the three standard ones: `propext`, `Classical.choice` and `Quot.sound`.
There is no `sorry` and no axiom of our own.

That the search programs are right (if the program says yes, the bound holds) is proved in Lean: `link_ok` for a link, `full_ok` for the last stage.

A reader also has to check that `Tuttminx/Defs.lean` describes the real puzzle.

## How it works

The puzzle is solved in 27 stages. Each stage brings some more pieces home, using only faces that keep the finished pieces in place.

A *cap* of a stage is a number of moves that is enough for every position in which all earlier stages are finished. The last stage has 1,371,686,400 positions, and Lean searches all of them: its cap is 32. The end position after it has cap 0.

The caps then follow backwards, one link at a time. Let the next two stages have caps `c` and `e`. A link tries to show that `T + e` is a cap for this stage:
1. Positions of this stage that need at most `d` moves are fine if `d + c` is at most `T + e`.
2. For each of the other positions, the program looks for several sequences that finish this stage. Each of them also moves the pieces of the next stage. The program stops when, whatever the position of the next stage is, one of the sequences leaves a position that finishes both stages within `T` moves in total.

The sequences are found with random choices, but Lean tests every one that it uses. A poor choice can only make a run fail.

The caps from the first stage to the last:

465, 455, 436, 419, 400, 379, 363, 341, 322, 302, 284, 264, 247, 228, 211, 193, 177, 157, 142, 128, 106, 93, 78, 70, 57, 41, 32.

Why 465 and not 453: the C++ search keeps a separate value for every position of a stage, and it searched longer. Lean uses one cap for the whole stage.

## Credits

- **Ben Whitmore** proposed solving the Megaminx in stages with fewer and fewer faces, in the thread [Development of a Megaminx solver](https://www.speedsolving.com/threads/development-of-a-megaminx-solver.93202/) (post 10, August 2024). The idea is used here.

The stages, the linking of the stages and all programs are our own.

## Files

| File | Content |
|---|---|
| `Defs.lean` | the puzzle, and what "solvable within n moves" means |
| `Engine.lean` | the search program |
| `Data.lean` | the 27 stages |
| `Bits`, `Perm`, `Points`, `Coords`, `Flip`, `Parity` | tables, numbering of positions, and what they mean |
| `Sound`, `Join`, `Bound` | the program is right |
| `Runs/` | the 27 runs |
| `Main.lean` | the final theorem |
| `lakefile.lean` | build settings; the runs are kept uncompiled there, because loading a compiled run would repeat its search |

## Is it the same puzzle as in our programs?

This was tested, not proved. All 88 moves agree with those of the C++ programs (`check/moves.txt`) on all 180 points, up to the names of the points. After `lake build Programs`:

    lake env lean check/turns.lean > turns.out
    python3 check/cmp.py turns.out check/moves.txt

It should print `88 88 0` and `True True`.

## Build

Install [Lean](https://lean-lang.org) through `elan`, then build the runs one at a time, because they share the memory:

    bash build.sh

The 27 runs took about 106 minutes on 4 processors with 15 GB of memory, the longest (`R25`) 81 minutes. No library is needed.
The version is fixed in `lean-toolchain` (4.10.0); newer versions have not been tried.
