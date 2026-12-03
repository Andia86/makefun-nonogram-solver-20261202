// Nonogram solver: exact line propagation (an automaton DP per line)
// plus depth-first search with a deterministic work budget.
//
// Each instance in the set scores 1,000 only for a grid that satisfies
// every clue, so the solver's job is to fully solve as many instances
// as possible inside one shared wall. The puzzles are planted at
// random and filtered so that line solving alone cannot finish them:
// propagation must be paired with search, and the search is budgeted
// by work (a node count), never by the clock, so two runs of the same
// set answer byte for byte the same.
//
// Line solving: for one line (length n, block lengths b[0..k-1], and
// the cells already forced black or white), a forward/backward pass
// over the placement automaton — states (position, block index, run
// length) — decides for every cell whether it can still be black and
// whether it can still be white, and counts the placements that
// remain (capped). A cell that can only be one colour is forced; a
// cell that can be neither is a contradiction. This is exact (it
// reasons about all placements at once) and polynomial, so no
// placement enumeration ever explodes.
//
// Propagation runs off a worklist seeded with just the lines a change
// touches: setting a cell dirties only its row and column, and lines
// are re-solved until a fixpoint or a contradiction. When the
// fixpoint leaves unknowns, search branches on an unknown cell of the
// line with the fewest remaining placements — the most constrained
// line first — tries black, and backtracks on contradiction.
// Instances are solved smallest first so the cheap certainties are
// banked before the big grids spend the budget.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const INPUT = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

interface Puzzle {
  w: number;
  h: number;
  rows: number[][];
  cols: number[][];
}

function parsePuzzle(text: string): Puzzle {
  const lines = text.split('\n');
  const [w, h] = lines[0]!.split(' ').map(Number) as [number, number];
  const clue = (s: string | undefined): number[] =>
    (s ?? '').trim() === '' ? [] : (s ?? '').trim().split(/\s+/).map(Number);
  const rows: number[][] = [];
  const cols: number[][] = [];
  for (let y = 0; y < h; y++) rows.push(clue(lines[1 + y]));
  for (let x = 0; x < w; x++) cols.push(clue(lines[1 + h + x]));
  return { w, h, rows, cols };
}

const COUNT_CAP = 100000;

// For one line: given length n, blocks, and bitmasks of cells forced
// black (bit i set) and forced white, return the newly forced cells
// and the (capped) number of placements still consistent, or null on
// contradiction.
function lineSolve(
  n: number,
  blocks: number[],
  mustB: bigint,
  mustW: bigint,
): { fb: bigint; fw: bigint; count: number } | null {
  const k = blocks.length;
  const maxRun = Math.max(1, ...blocks);
  const stride = (k + 1) * (maxRun + 1);
  const idx = (pos: number, j: number, r: number) => pos * stride + j * (maxRun + 1) + r;
  const size = (n + 1) * stride;
  const fwd = new Uint8Array(size);
  const bwd = new Uint8Array(size);
  const cnt = new Float64Array(size);
  const bit = (i: number) => 1n << BigInt(i);
  const canBlackCell = (i: number) => ((mustW >> BigInt(i)) & 1n) === 0n;
  const canWhiteCell = (i: number) => ((mustB >> BigInt(i)) & 1n) === 0n;

  fwd[idx(0, 0, 0)] = 1;
  cnt[idx(0, 0, 0)] = 1;
  for (let pos = 0; pos < n; pos++) {
    for (let j = 0; j <= k; j++) {
      const rMax = j < k ? blocks[j]! : 0;
      for (let r = 0; r <= rMax; r++) {
        const at = idx(pos, j, r);
        if (!fwd[at]) continue;
        const c = cnt[at]!;
        if (canWhiteCell(pos)) {
          if (r === 0) { const t = idx(pos + 1, j, 0); fwd[t] = 1; cnt[t] = Math.min(COUNT_CAP, cnt[t]! + c); }
          else if (j < k && r === blocks[j]) { const t = idx(pos + 1, j + 1, 0); fwd[t] = 1; cnt[t] = Math.min(COUNT_CAP, cnt[t]! + c); }
        }
        if (j < k && r < blocks[j]! && canBlackCell(pos)) {
          const t = idx(pos + 1, j, r + 1); fwd[t] = 1; cnt[t] = Math.min(COUNT_CAP, cnt[t]! + c);
        }
      }
    }
  }
  let count = 0;
  let anyTerminal = false;
  for (let j = 0; j <= k; j++) {
    for (let r = 0; r <= (j < k ? blocks[j]! : 0); r++) {
      const terminal = (j === k && r === 0) || (j === k - 1 && r === blocks[j]);
      if (terminal && fwd[idx(n, j, r)]) { bwd[idx(n, j, r)] = 1; anyTerminal = true; count += cnt[idx(n, j, r)]!; }
    }
  }
  if (!anyTerminal) return null;
  for (let pos = n - 1; pos >= 0; pos--) {
    for (let j = 0; j <= k; j++) {
      const rMax = j < k ? blocks[j]! : 0;
      for (let r = 0; r <= rMax; r++) {
        let ok = 0;
        if (canWhiteCell(pos)) {
          if (r === 0 && bwd[idx(pos + 1, j, 0)]) ok = 1;
          else if (j < k && r === blocks[j] && bwd[idx(pos + 1, j + 1, 0)]) ok = 1;
        }
        if (!ok && j < k && r < blocks[j]! && canBlackCell(pos) && bwd[idx(pos + 1, j, r + 1)]) ok = 1;
        if (ok) bwd[idx(pos, j, r)] = 1;
      }
    }
  }
  if (!bwd[idx(0, 0, 0)]) return null;

  let fb = 0n;
  let fw = 0n;
  for (let pos = 0; pos < n; pos++) {
    let canB = false;
    let canW = false;
    for (let j = 0; j <= k && !(canB && canW); j++) {
      const rMax = j < k ? blocks[j]! : 0;
      for (let r = 0; r <= rMax; r++) {
        if (!fwd[idx(pos, j, r)]) continue;
        if (!canW && canWhiteCell(pos)) {
          if (r === 0 && bwd[idx(pos + 1, j, 0)]) canW = true;
          else if (j < k && r === blocks[j] && bwd[idx(pos + 1, j + 1, 0)]) canW = true;
        }
        if (!canB && j < k && r < blocks[j]! && canBlackCell(pos) && bwd[idx(pos + 1, j, r + 1)]) canB = true;
        if (canB && canW) break;
      }
    }
    if (!canB && !canW) return null;
    if (canB && !canW) fb |= bit(pos);
    if (canW && !canB) fw |= bit(pos);
  }
  return { fb, fw, count: Math.min(COUNT_CAP, count) };
}

// Line-solve cache: probing revisits the same line states across
// sibling probes, so memoize by (line kind, index, forced masks).
const lineCache = new Map<string, { fb: bigint; fw: bigint; count: number } | null>();

function lineSolveCached(
  kind: string,
  lineIdx: number,
  n: number,
  blocks: number[],
  mustB: bigint,
  mustW: bigint,
): { fb: bigint; fw: bigint; count: number } | null {
  const key = `${kind}${lineIdx}|${mustB}|${mustW}`;
  const hit = lineCache.get(key);
  if (hit !== undefined) return hit;
  const res = lineSolve(n, blocks, mustB, mustW);
  if (lineCache.size > 400000) lineCache.clear();
  lineCache.set(key, res);
  return res;
}

interface State {
  rowB: bigint[];
  rowW: bigint[];
  colB: bigint[];
  colW: bigint[];
  rowCount: number[];
  colCount: number[];
}

function newState(p: Puzzle): State {
  return {
    rowB: new Array(p.h).fill(0n),
    rowW: new Array(p.h).fill(0n),
    colB: new Array(p.w).fill(0n),
    colW: new Array(p.w).fill(0n),
    rowCount: new Array(p.h).fill(COUNT_CAP),
    colCount: new Array(p.w).fill(COUNT_CAP),
  };
}

function cloneState(s: State): State {
  return {
    rowB: [...s.rowB], rowW: [...s.rowW], colB: [...s.colB], colW: [...s.colW],
    rowCount: [...s.rowCount], colCount: [...s.colCount],
  };
}

const bitAt = (i: number) => 1n << BigInt(i);

// Enumerate up to `cap` placements (black-cell masks) of one line that
// are consistent with the forced cells, walking only automaton states
// that lie on a complete path.
function linePlacements(
  n: number,
  blocks: number[],
  mustB: bigint,
  mustW: bigint,
  cap: number,
): bigint[] {
  const k = blocks.length;
  const maxRun = Math.max(1, ...blocks);
  const stride = (k + 1) * (maxRun + 1);
  const idx = (pos: number, j: number, r: number) => pos * stride + j * (maxRun + 1) + r;
  const size = (n + 1) * stride;
  const fwd = new Uint8Array(size);
  const bwd = new Uint8Array(size);
  const canBlackCell = (i: number) => ((mustW >> BigInt(i)) & 1n) === 0n;
  const canWhiteCell = (i: number) => ((mustB >> BigInt(i)) & 1n) === 0n;
  fwd[idx(0, 0, 0)] = 1;
  for (let pos = 0; pos < n; pos++) {
    for (let j = 0; j <= k; j++) {
      const rMax = j < k ? blocks[j]! : 0;
      for (let r = 0; r <= rMax; r++) {
        if (!fwd[idx(pos, j, r)]) continue;
        if (canWhiteCell(pos)) {
          if (r === 0) fwd[idx(pos + 1, j, 0)] = 1;
          else if (j < k && r === blocks[j]) fwd[idx(pos + 1, j + 1, 0)] = 1;
        }
        if (j < k && r < blocks[j]! && canBlackCell(pos)) fwd[idx(pos + 1, j, r + 1)] = 1;
      }
    }
  }
  for (let j = 0; j <= k; j++) {
    for (let r = 0; r <= (j < k ? blocks[j]! : 0); r++) {
      const terminal = (j === k && r === 0) || (j === k - 1 && r === blocks[j]);
      if (terminal && fwd[idx(n, j, r)]) bwd[idx(n, j, r)] = 1;
    }
  }
  for (let pos = n - 1; pos >= 0; pos--) {
    for (let j = 0; j <= k; j++) {
      const rMax = j < k ? blocks[j]! : 0;
      for (let r = 0; r <= rMax; r++) {
        let ok = 0;
        if (canWhiteCell(pos)) {
          if (r === 0 && bwd[idx(pos + 1, j, 0)]) ok = 1;
          else if (j < k && r === blocks[j] && bwd[idx(pos + 1, j + 1, 0)]) ok = 1;
        }
        if (!ok && j < k && r < blocks[j]! && canBlackCell(pos) && bwd[idx(pos + 1, j, r + 1)]) ok = 1;
        if (ok) bwd[idx(pos, j, r)] = 1;
      }
    }
  }
  const out: bigint[] = [];
  const walk = (pos: number, j: number, r: number, mask: bigint) => {
    if (out.length >= cap) return;
    if (pos === n) { out.push(mask); return; }
    if (canWhiteCell(pos)) {
      if (r === 0 && bwd[idx(pos + 1, j, 0)]) walk(pos + 1, j, 0, mask);
      else if (j < k && r === blocks[j] && bwd[idx(pos + 1, j + 1, 0)]) walk(pos + 1, j + 1, 0, mask);
    }
    if (out.length >= cap) return;
    if (j < k && r < blocks[j]! && canBlackCell(pos) && bwd[idx(pos + 1, j, r + 1)]) {
      walk(pos + 1, j, r + 1, mask | (1n << BigInt(pos)));
    }
  };
  if (bwd[idx(0, 0, 0)]) walk(0, 0, 0, 0n);
  return out;
}

// Propagate to a fixpoint from the seeded lines. Returns false on
// contradiction.
function propagate(p: Puzzle, s: State, seedRows: number[], seedCols: number[]): boolean {
  const rowQueue: number[] = [];
  const colQueue: number[] = [];
  const inRow = new Uint8Array(p.h);
  const inCol = new Uint8Array(p.w);
  const pushRow = (y: number) => { if (!inRow[y]) { inRow[y] = 1; rowQueue.push(y); } };
  const pushCol = (x: number) => { if (!inCol[x]) { inCol[x] = 1; colQueue.push(x); } };
  for (const y of seedRows) pushRow(y);
  for (const x of seedCols) pushCol(x);

  while (rowQueue.length || colQueue.length) {
    while (rowQueue.length) {
      const y = rowQueue.pop()!;
      inRow[y] = 0;
      const res = lineSolveCached('r', y, p.w, p.rows[y]!, s.rowB[y]!, s.rowW[y]!);
      if (res === null) return false;
      s.rowCount[y] = res.count;
      const newB = res.fb & ~s.rowB[y]!;
      const newW = res.fw & ~s.rowW[y]!;
      if (newB === 0n && newW === 0n) continue;
      s.rowB[y] |= res.fb;
      s.rowW[y] |= res.fw;
      for (let x = 0; x < p.w; x++) {
        if ((newB >> BigInt(x)) & 1n) { s.colB[x] |= bitAt(y); pushCol(x); }
        if ((newW >> BigInt(x)) & 1n) { s.colW[x] |= bitAt(y); pushCol(x); }
      }
    }
    while (colQueue.length) {
      const x = colQueue.pop()!;
      inCol[x] = 0;
      const res = lineSolveCached('c', x, p.h, p.cols[x]!, s.colB[x]!, s.colW[x]!);
      if (res === null) return false;
      s.colCount[x] = res.count;
      const newB = res.fb & ~s.colB[x]!;
      const newW = res.fw & ~s.colW[x]!;
      if (newB === 0n && newW === 0n) continue;
      s.colB[x] |= res.fb;
      s.colW[x] |= res.fw;
      for (let y = 0; y < p.h; y++) {
        if ((newB >> BigInt(y)) & 1n) { s.rowB[y] |= bitAt(x); pushRow(y); }
        if ((newW >> BigInt(y)) & 1n) { s.rowW[y] |= bitAt(x); pushRow(y); }
      }
    }
  }
  return true;
}

// Set one cell in a state (both its row and column masks).
function setCell(p: Puzzle, s: State, y: number, x: number, black: boolean) {
  if (black) {
    s.rowB[y] |= bitAt(x);
    s.colB[x] |= bitAt(y);
  } else {
    s.rowW[y] |= bitAt(x);
    s.colW[x] |= bitAt(y);
  }
}

// Probing: tentatively set cells of the most constrained line both
// ways on clones. A value that contradicts itself is impossible, so
// the opposite is set for real; a cell the two probes agree on is set
// too. Returns false on contradiction, true if it set anything.
function probeRound(p: Puzzle, s: State, budget: { nodes: number }): boolean | null {
  const fullRow = (1n << BigInt(p.w)) - 1n;
  const fullCol = (1n << BigInt(p.h)) - 1n;
  let bestIsRow = true;
  let bestLine = -1;
  let bestCount = Infinity;
  for (let y = 0; y < p.h; y++) {
    if ((s.rowB[y]! | s.rowW[y]!) !== fullRow && s.rowCount[y]! < bestCount) {
      bestCount = s.rowCount[y]!; bestLine = y; bestIsRow = true;
    }
  }
  for (let x = 0; x < p.w; x++) {
    if ((s.colB[x]! | s.colW[x]!) !== fullCol && s.colCount[x]! < bestCount) {
      bestCount = s.colCount[x]!; bestLine = x; bestIsRow = false;
    }
  }
  if (bestLine < 0) return false; // solved already
  const cells: [number, number][] = [];
  if (bestIsRow) {
    const known = s.rowB[bestLine]! | s.rowW[bestLine]!;
    for (let x = 0; x < p.w; x++) if (!((known >> BigInt(x)) & 1n)) cells.push([bestLine, x]);
  } else {
    const known = s.colB[bestLine]! | s.colW[bestLine]!;
    for (let y = 0; y < p.h; y++) if (!((known >> BigInt(y)) & 1n)) cells.push([y, bestLine]);
  }
  let changed = false;
  for (const [cy, cx] of cells) {
    if (budget.nodes <= 0) return changed;
    // The cell may have been set by an earlier probe in this round.
    if (((s.rowB[cy]! | s.rowW[cy]!) >> BigInt(cx)) & 1n) continue;
    budget.nodes--;
    const probeB = cloneState(s);
    setCell(p, probeB, cy, cx, true);
    const okB = propagate(p, probeB, [cy], [cx]);
    const probeW = cloneState(s);
    setCell(p, probeW, cy, cx, false);
    const okW = propagate(p, probeW, [cy], [cx]);
    if (!okB && !okW) return null;
    if (!okB || !okW) {
      setCell(p, s, cy, cx, !okB ? false : true);
      if (!propagate(p, s, [cy], [cx])) return null;
      changed = true;
      continue;
    }
    // Agreement: cells both probes forced the same way are certain.
    const seedRows: number[] = [];
    const seedCols: number[] = [];
    let anyAgree = false;
    for (let y = 0; y < p.h; y++) {
      const ab = (probeB.rowB[y]! & probeW.rowB[y]!) & ~s.rowB[y]!;
      const aw = (probeB.rowW[y]! & probeW.rowW[y]!) & ~s.rowW[y]!;
      if (ab === 0n && aw === 0n) continue;
      anyAgree = true;
      seedRows.push(y);
      for (let x = 0; x < p.w; x++) {
        if ((ab >> BigInt(x)) & 1n) { setCell(p, s, y, x, true); seedCols.push(x); }
        if ((aw >> BigInt(x)) & 1n) { setCell(p, s, y, x, false); seedCols.push(x); }
      }
    }
    if (anyAgree) {
      if (!propagate(p, s, seedRows, seedCols)) return null;
      changed = true;
    }
  }
  return changed;
}

// Row-order placement search: the fallback that cracks loose puzzles.
// Branching on one cell at a time gains nothing when propagation has
// no grip, so instead commit whole rows, top to bottom: enumerate the
// current row's surviving placements, apply one, propagate (the
// columns bite harder with every committed row), and recurse. A row
// with too many placements falls back to a single-cell branch.
const PLACEMENT_CAP = 2000;

function dfsRows(p: Puzzle, s: State, budget: { nodes: number }): State | null {
  const fullRow = (1n << BigInt(p.w)) - 1n;
  let y = -1;
  for (let r = 0; r < p.h; r++) {
    if ((s.rowB[r]! | s.rowW[r]!) !== fullRow) { y = r; break; }
  }
  if (y < 0) return s; // every row committed and consistent: solved
  const placements = linePlacements(p.w, p.rows[y]!, s.rowB[y]!, s.rowW[y]!, PLACEMENT_CAP);
  if (placements.length === 0) return null;
  if (placements.length >= PLACEMENT_CAP) {
    // Too many placements: split the row on its middle unknown cell.
    const known = s.rowB[y]! | s.rowW[y]!;
    let bx = -1;
    let bestDist = Infinity;
    for (let x = 0; x < p.w; x++) {
      if ((known >> BigInt(x)) & 1n) continue;
      const d = Math.abs(x - p.w / 2);
      if (d < bestDist) { bestDist = d; bx = x; }
    }
    for (const black of [true, false]) {
      if (budget.nodes <= 0) return null;
      budget.nodes--;
      const next = cloneState(s);
      setCell(p, next, y, bx, black);
      if (!propagate(p, next, [y], [bx])) continue;
      const solved = dfsRows(p, next, budget);
      if (solved) return solved;
    }
    return null;
  }
  for (const mask of placements) {
    if (budget.nodes <= 0) return null;
    budget.nodes--;
    const next = cloneState(s);
    const seedCols: number[] = [];
    for (let x = 0; x < p.w; x++) {
      setCell(p, next, y, x, ((mask >> BigInt(x)) & 1n) === 1n);
      seedCols.push(x);
    }
    if (!propagate(p, next, [y], seedCols)) continue;
    const solved = dfsRows(p, next, budget);
    if (solved) return solved;
  }
  return null;
}

// Entry point for one puzzle: propagate, probe while the probes keep
// teaching, then hand over to the row-order placement search.
function search(p: Puzzle, s: State, budget: { nodes: number }, seedRows: number[], seedCols: number[]): State | null {
  if (!propagate(p, s, seedRows, seedCols)) return null;
  while (budget.nodes > 0) {
    const pr = probeRound(p, s, budget);
    if (pr === null) return null;
    if (!pr) break;
  }
  return dfsRows(p, s, budget);
}


function nodeBudget(p: Puzzle): number {
  const side = Math.max(p.w, p.h);
  if (side <= 30) return 1500;
  if (side <= 50) return 2500;
  return 3500;
}

function render(p: Puzzle, s: State): string {
  const lines: string[] = [];
  for (let y = 0; y < p.h; y++) {
    let row = '';
    for (let x = 0; x < p.w; x++) row += ((s.rowB[y]! >> BigInt(x)) & 1n) ? '#' : '.';
    lines.push(row);
  }
  return lines.join('\n') + '\n';
}

function allRows(p: Puzzle): number[] {
  return Array.from({ length: p.h }, (_, i) => i);
}
function allCols(p: Puzzle): number[] {
  return Array.from({ length: p.w }, (_, i) => i);
}

function main() {
  const ids = readdirSync(INPUT).sort();
  const jobs = ids.map((id) => {
    const p = parsePuzzle(readFileSync(join(INPUT, id, 'puzzle.txt'), 'utf8'));
    return { id, p };
  });
  // Smallest first: bank the certain solves before the big grids.
  jobs.sort((a, b) => a.p.w * a.p.h - b.p.w * b.p.h);
  for (const { id, p } of jobs) {
    lineCache.clear();
    const budget = { nodes: nodeBudget(p) };
    const solved = search(p, newState(p), budget, allRows(p), allCols(p));
    // Unsolved within budget: still answer with the propagated partial
    // grid (unknowns as '.'), which the checker scores 0 but accepts.
    const state = solved ?? (() => { const s = newState(p); propagate(p, s, allRows(p), allCols(p)); return s; })();
    mkdirSync(join(OUTPUT, id), { recursive: true });
    writeFileSync(join(OUTPUT, id, 'solution.txt'), render(p, state));
  }
}

main();
