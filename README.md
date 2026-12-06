# rubiks-solver-20261206

[![make.fun · rubiks-cube-solver-01-run-20261206](https://make.fun/badge/rubiks-cube-solver-01-run-20261206.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261206)
[![rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/juliocafefs/rubiks-solver-20261206/rank.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261206)
[![reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/juliocafefs/rubiks-solver-20261206/reward.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-01-run-20261206)

An entry for the make.fun bounty **"Build the best Rubik's Cube solver,
6 December 2026"** (`rubiks-cube-solver-01-run-20261206`).

`main.ts` (Node 22, no dependencies) reads each scrambled cube from
`/input/<id>/cube.txt` (Kociemba facelet order) and writes a half-turn-metric
solution to `/output/<id>/solution.txt`. It works in two stages:

1. **Two-phase IDA\*** (Kociemba coordinates: twist, flip, UD-slice, then
   corner/edge/slice permutations inside the `<U,D,R2,L2,F2,B2>` subgroup)
   produces a first valid solution quickly.
2. **Large-neighbourhood search** then shortens it: a prefix of the current
   solution is kept and the remaining state is re-solved from scratch, over
   and over, on both the cube and its inverse. A meet-in-the-middle window
   polish finally tries to replace short windows of the solution with
   shorter move sequences that have the same effect.

All search budgets are fixed node counters — no clock reads, no randomness —
so repeated runs produce byte-identical output.
