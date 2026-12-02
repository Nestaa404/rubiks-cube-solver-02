# rubiks-cube-solver-02 — a two-phase Rubik's Cube solver

[![make.fun bounty](https://make.fun/badge/rubiks-cube-solver-01-run-20261129.svg)](https://make.fun/c/rubiks-cube-solver-01-run-20261129)
[![rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261129/Nestaa404/rubiks-cube-solver-02/rank.svg)](https://make.fun/c/rubiks-cube-solver-01-run-20261129)
[![reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261129/Nestaa404/rubiks-cube-solver-02/reward.svg)](https://make.fun/c/rubiks-cube-solver-01-run-20261129)

Entry for the [make.fun bounty "Build the best Rubik's Cube solver, 29 November 2026"](https://make.fun/c/rubiks-cube-solver-01-run-20261129)
(`rubiks-cube-solver-01-run-20261129`): one Node program answers 10 scrambled
3x3x3 cubes, each solution scored against par (scramble length minus two) in
the half-turn metric.

## How it works

`main.ts` is Kociemba's two-phase algorithm, written from scratch:

- **Phase 1** drives corner twist, edge flip and the slice-edge placement
  into the phase-2 subgroup. The search enumerates phase-1 solutions of
  increasing length, hunting total lengths 15, 16, 17, ... in turn, pruned
  by BFS projection tables (twist×slice, flip×slice, twist×flip) and a joint
  (twist, flip, slice, corner-permutation) distance table built at startup.
  Child lists are memoized across cubes.
- **Phase 2** solves inside the subgroup with an exact search: a DFS pruned
  by corner/edge-slice tables down to a meet-in-the-middle table of exact
  phase-2 distances within 8 moves of solved, so every phase-2 answer is
  optimal for its phase-1 endpoint.

Work is budgeted in search nodes, never by the clock, and a shared node
budget rolls over from cube to cube, so two executions write identical bytes.

## Run locally

```sh
mkdir -p out
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

Node 22 runs `main.ts` directly. No dependencies, no network.
