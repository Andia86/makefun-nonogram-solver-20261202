# Nonogram Solver — Exact Line DP, Probing, Row-Placement Search

An entry for the make.fun bounty [Build the best nonogram solver](https://make.fun/bounty/nonogram-solver-01-run-20261202).

![make.fun bounty](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)
![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/Andia86/makefun-nonogram-solver-20261202/rank.svg)
![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/Andia86/makefun-nonogram-solver-20261202/reward.svg)

## How it solves

Each instance scores 1,000 only for a grid satisfying every clue, and the whole set of ten shares one 60-second wall, so the solver is built to bank certainties fast and never gamble the wall:

- **Exact line solving.** For each row and column, a forward/backward pass over the placement automaton (position × block × run length) decides which cells can still be black or white and counts the surviving placements. It reasons about all placements at once — no enumeration ever explodes — and runs off a worklist so a changed cell only re-solves its own row and column. Line results are memoized, since probing revisits the same line states constantly.
- **Probing.** When propagation stalls, cells of the most constrained line are tried both ways on clones: a value that contradicts itself is impossible, so the opposite is set for real, and cells both probes agree on are set too.
- **Row-placement search.** The loose puzzles (dense with 1- and 2-blocks, millions of placements per line) give propagation almost no grip, so the search commits whole rows top to bottom — enumerate the row's surviving placements, apply one, propagate, recurse — with a single-cell split for rows whose placements overflow the cap.
- **Deterministic budgets.** All search is metered in nodes, never by the clock, so two executions answer byte for byte identically. Instances run smallest first; unsolved instances still answer with their propagated partial grid. On the practice set the solver finishes 4 of 10 (the house line-guess baseline finishes 2) in about 19 seconds of the 60-second wall. The budget split is deliberate: the four small puzzles are the bankable points, and the capped budgets on the big grids exist so a hard final draw can never time the whole run out.

## Layout

- `main.ts` — the whole solver (Node 22, no dependencies).
