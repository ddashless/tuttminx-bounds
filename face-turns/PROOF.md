# Tuttminx: at most 453 face turns

One move turns one of the 32 faces by any amount: a pentagon by any multiple of a fifth, a hexagon by any multiple of a third. There are 88 moves. The puzzle has 60 corners, 60 edges between a pentagon and a hexagon, and 30 edges between two hexagons, which can be flipped.

**Status.** Computer proof. All 27 stages were searched in full, and all 27 were confirmed by a second, separately written program. Nobody outside has reviewed it. The second program was written in the same project with the same AI system, so it is not an outside review.

**In Lean 4** a weaker bound is proved: 465, with no search result assumed. That proof also trusts Lean's compiler. See [lean/README.md](lean/README.md). The 453 is not proved in Lean.

## Argument

1. Turn fewer and fewer faces. Each stage solves the pieces that the faces of the next stage can no longer reach. There are 27 stages, listed in `search/chain.txt`. Each entry is a set of faces as a hexadecimal mask; bits 0 to 11 are the pentagons and bits 12 to 31 the hexagons.
2. The stage sizes multiply to exactly (60!/2)² x (30!/2) x 2^29, the number of positions. So a position with all stages solved is the solved puzzle.
3. The last stage (one pentagon and one hexagon) has 1,371,686,400 positions and needs at most 32 moves, by a full search.
4. The stages are then linked, from the solved end upwards. For a stage S and a position x of its pieces, V(x) is a number of moves that is enough for **every** position of the puzzle that looks like x in stage S, with all earlier stages solved. To show V(x), the program finds several solutions of x. For each state y of the next stage, one of them has to leave a state y' such that its length plus the next V(y') is at most V(x).
5. The largest V of the first stage is the bound: **453**.

Adding up the longest cases of separate stages would be much weaker, because it assumes that every stage hits its worst case. Some solutions use short detours of 3 or 4 turns through faces that were already given up. They leave every finished piece in place, and their full length is counted.

The solutions are found with random choices. That cannot make the result wrong: a solution that is not found only makes V larger.

## The second program

It is in `search/ck/`, with the log `search/ck/recheck.log`.

- `pts.py` builds the solid in space and shows that all 88 turns match the first program's model.
- `chk.cpp` has its own numbering of the positions. It searches every stage again and finds the same sizes.
- It takes three things from the first program: the list of stages, the list of detours and the claimed values V. It trusts none of them. It checks that every detour keeps the earlier stages solved. It accepts a value only if a turn leads to a lower one, or if its own solutions show it.
- In some stages it raised some values by a few moves, where it found too few solutions. The largest value of every stage stayed the same, and it ends at 453 as well.

Also, 100 random positions were solved down the stages and replayed on the model in space. All ended solved and within their bound. The longest solution had 352 moves and the mean was 330.4 (`logs/solutions.txt`, `logs/down.log`). This is a sample.

## About the log

`logs/links.log` is the log of the first program, from the last stage to the first. `VJOIN` lines give the result of each link. Three runs were stopped by hand or by a script and started again with a smaller time budget; the log says where. The lines of one link (000d1007) were lost, and only the range of its values was read back from the table. The second program confirms that link in full.

`python3 check_logs.py` checks in a second that both logs cover all 27 stages, that the sizes multiply to the number of positions, and that both programs give the same largest values. It does not repeat the search.

## Running it again

The first program needs a processor with AVX-512 VBMI. Both need about 15 GB of memory and 4 cores. The value tables are not saved here, because they are too large. The random choices differ from run to run, so a new run can end a little higher or lower.

    cd search
    for x in macgen bfsq vjoin down dump; do g++ -O3 -march=native -w $x.cpp -o $x -lpthread; done
    for x in chk conv; do g++ -O3 -march=native -w ck/$x.cpp -o ck/$x -lpthread; done
    mkdir -p V VC mac
    TR=200 ./drive.sh chain.txt VC "2500 120 10"      # links all stages, many hours; the budgets used are in the TRY lines of the log
    ./dump > moves.txt && python3 ck/pts.py           # the model in space; writes ck/moves.txt
    ./ck/run.sh chain.txt VC                          # the second program, about 3 hours
    ./down chain.txt VC 100 1 out && python3 replay.py out

To replay the saved solutions (needs `numpy`): `./dump > moves.txt && python3 replay.py ../logs/solutions.txt`.

The list of stages was chosen by measuring several hundred possible stages. Those programs are not included, and the proof does not depend on how the list was chosen.
