// Rubik's Cube solver for make.fun's rubiks-cube-solver-01 (run 20261206).
//
// Design: a Kociemba-style two-phase solver with layered improvement.
//   Core: two-phase IDA* (phase 1 into the <U,D,R2,L2,F2,B2> subgroup,
//   phase 2 inside it) enumerates phase-1 prefixes at increasing depth
//   bounds and completes each G1 leaf inside the incumbent total, so the
//   best solution seen only shrinks. The inverse cube is solved the same
//   way and the better of the two is kept.
//   Axes: the same pipeline also runs on the cube conjugated by two
//   whole-cube rotations, which puts the R/L and F/B face pairs on the
//   phase-1 axis and reaches decompositions the U/D frame cannot.
//   Improvement: large-neighbourhood re-solves (fix a prefix, re-solve the
//   tail against a strict length target; likewise for suffixes via the
//   inverse), window re-solves (replace a middle window by a shorter
//   sequence with the same net transformation) and an exact
//   meet-in-the-middle window polish. Every search is told the length it
//   must beat, which prunes the enumeration hard.
//   Everything is budgeted by node counters only: no clock, no
//   randomness, so two runs write identical bytes.
//
// The cube model is the standard cubie model: corners URF UFL ULB UBR DFR DLF
// DBL DRB, edges UR UF UL UB DR DF DL DB FR FL BL BR, facelet order U R F D L
// B (Kociemba's), moves numbered face*3+power with power 0/1/2 = CW/half/CCW.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------- cube core

const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // U
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // R
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] }, // F
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // D
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // L
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] }, // B
];
const FACE_NAME = 'URFDLB';
const MOVE_NAME: string[] = [];
for (let f = 0; f < 6; f++) for (let p = 0; p < 3; p++) MOVE_NAME.push(FACE_NAME[f] + (p === 0 ? '' : p === 1 ? '2' : "'"));
const OPP = [3, 4, 5, 0, 1, 2]; // opposite face of each face
const P2_MOVES = [0, 1, 2, 9, 10, 11, 4, 7, 13, 16]; // U,U2,U',D,D2,D',R2,F2,L2,B2

interface Cubie { cp: number[]; co: number[]; ep: number[]; eo: number[] }
const solvedCubie = (): Cubie => ({
  cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
  ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
});

const _tcp = new Array<number>(8), _tco = new Array<number>(8);
const _tep = new Array<number>(12), _teo = new Array<number>(12);
/** c := c * m (apply m after c), in place via scratch buffers. */
function multiply(c: Cubie, m: { cp: number[]; co: number[]; ep: number[]; eo: number[] }): void {
  for (let i = 0; i < 8; i++) { const s = m.cp[i]; _tcp[i] = c.cp[s]; _tco[i] = (c.co[s] + m.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { const s = m.ep[i]; _tep[i] = c.ep[s]; _teo[i] = (c.eo[s] + m.eo[i]) & 1; }
  for (let i = 0; i < 8; i++) { c.cp[i] = _tcp[i]; c.co[i] = _tco[i]; }
  for (let i = 0; i < 12; i++) { c.ep[i] = _tep[i]; c.eo[i] = _teo[i]; }
}
// All 18 moves as single cubies, so applyMove is one multiply, not up to 3.
const MOVE_CUBIE: Cubie[] = (() => {
  const out: Cubie[] = [];
  for (let f = 0; f < 6; f++) {
    const acc = solvedCubie();
    for (let p = 0; p < 3; p++) {
      multiply(acc, BASIC[f]);
      out.push({ cp: acc.cp.slice(), co: acc.co.slice(), ep: acc.ep.slice(), eo: acc.eo.slice() });
    }
  }
  return out;
})();
function applyMove(c: Cubie, mv: number): void {
  multiply(c, MOVE_CUBIE[mv]);
}
const invMove = (mv: number): number => (mv - (mv % 3)) + ((mv % 3) === 1 ? 1 : 2 - (mv % 3));

// Facelet parsing: facelet indices of each cubie's stickers, Kociemba order.
const f9 = (face: number, n: number) => 9 * face + n - 1; // n is 1-based
const CORNER_FACELET = [
  [f9(0, 9), f9(1, 1), f9(2, 3)], [f9(0, 7), f9(2, 1), f9(4, 3)],
  [f9(0, 1), f9(4, 1), f9(5, 3)], [f9(0, 3), f9(5, 1), f9(1, 3)],
  [f9(3, 3), f9(2, 9), f9(1, 7)], [f9(3, 1), f9(4, 9), f9(2, 7)],
  [f9(3, 7), f9(5, 9), f9(4, 7)], [f9(3, 9), f9(1, 9), f9(5, 7)],
];
const EDGE_FACELET = [
  [f9(0, 6), f9(1, 2)], [f9(0, 8), f9(2, 2)], [f9(0, 4), f9(4, 2)], [f9(0, 2), f9(5, 2)],
  [f9(3, 6), f9(1, 8)], [f9(3, 2), f9(2, 8)], [f9(3, 4), f9(4, 8)], [f9(3, 8), f9(5, 8)],
  [f9(2, 6), f9(1, 4)], [f9(2, 4), f9(4, 6)], [f9(5, 6), f9(4, 4)], [f9(5, 4), f9(1, 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

function fromFacelets(s: string): Cubie {
  const c = solvedCubie();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    for (; ori < 3; ori++) { const ch = s[CORNER_FACELET[i][ori]]; if (ch === 'U' || ch === 'D') break; }
    const a = s[CORNER_FACELET[i][ori]], b = s[CORNER_FACELET[i][(ori + 1) % 3]], d = s[CORNER_FACELET[i][(ori + 2) % 3]];
    for (let j = 0; j < 8; j++) if (CORNER_COLOR[j] === a + b + d) { c.cp[i] = j; break; }
    c.co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    for (let j = 0; j < 12; j++) {
      if (EDGE_COLOR[j] === s[EDGE_FACELET[i][0]] + s[EDGE_FACELET[i][1]]) { c.ep[i] = j; c.eo[i] = 0; break; }
      if (EDGE_COLOR[j] === s[EDGE_FACELET[i][1]] + s[EDGE_FACELET[i][0]]) { c.ep[i] = j; c.eo[i] = 1; break; }
    }
  }
  return c;
}

function inverseOf(c: Cubie): Cubie {
  const inv = solvedCubie();
  for (let i = 0; i < 8; i++) inv.cp[c.cp[i]] = i;
  for (let i = 0; i < 8; i++) { const j = inv.cp[i]; inv.co[i] = (3 - c.co[j]) % 3; }
  for (let i = 0; i < 12; i++) inv.ep[c.ep[i]] = i;
  for (let i = 0; i < 12; i++) { const j = inv.ep[i]; inv.eo[i] = c.eo[j]; }
  return inv;
}

// ------------------------------------------------------- coordinates & ranks

const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
function permRank(p: ArrayLike<number>, n: number): number {
  let r = 0;
  for (let i = 0; i < n; i++) {
    let cnt = 0;
    for (let j = i + 1; j < n; j++) if (p[j] < p[i]) cnt++;
    r += cnt * FACT[n - 1 - i];
  }
  return r;
}
function permUnrank(r: number, n: number): number[] {
  const p = new Array<number>(n);
  const free = Array.from({ length: n }, (_, i) => i);
  for (let i = 0; i < n; i++) {
    const k = (r / FACT[n - 1 - i]) | 0;
    r -= k * FACT[n - 1 - i];
    p[i] = free[k];
    free.splice(k, 1);
  }
  return p;
}
const CNK: number[][] = Array.from({ length: 13 }, () => new Array<number>(13).fill(0));
for (let n = 0; n < 13; n++) { CNK[n][0] = 1; for (let k = 1; k <= n; k++) CNK[n][k] = CNK[n - 1][k - 1] + CNK[n - 1][k]; }

const twistOf = (co: ArrayLike<number>): number => {
  let t = 0; for (let i = 0; i < 7; i++) t = t * 3 + co[i]; return t;
};
const flipOf = (eo: ArrayLike<number>): number => {
  let t = 0; for (let i = 0; i < 11; i++) t = t * 2 + eo[i]; return t;
};
/** Combination rank (colex) of the positions holding the four slice edges. */
function sliceOf(ep: ArrayLike<number>): number {
  let r = 0, seen = 0;
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) { seen++; r += CNK[i][seen]; }
  return r;
}
function slicePositions(rank: number): number[] {
  const pos = new Array<number>(4);
  let s = rank;
  for (let k = 4; k >= 1; k--) {
    let p = k - 1;
    while (CNK[p + 1][k] <= s) p++;
    pos[k - 1] = p;
    s -= CNK[p][k];
  }
  return pos;
}
/** Rank of the positions of six tracked edges among the 12 slots (12P6). */
function tupleRank(t: ArrayLike<number>): number {
  let r = 0, used = 0;
  for (let i = 0; i < 6; i++) {
    const v = t[i];
    const below = used & ((1 << v) - 1);
    let bits = 0; for (let x = below; x; x &= x - 1) bits++;
    r = r * (12 - i) + (v - bits);
    used |= 1 << v;
  }
  return r;
}

// ------------------------------------------------------------------- tables

const N_TWIST = 2187, N_FLIP = 2048, N_SLICE = 495, N_CPERM = 40320, N_SLICE24 = 24, N_TUPLE = 665280;
let twistMove: Uint16Array, flipMove: Uint16Array, sliceMove: Uint16Array;
let cpermMove: Uint16Array, udpermMove: Uint16Array, slicePermMove: Uint16Array;
let pruneSliceTwist: Uint8Array, pruneSliceFlip: Uint8Array;
let pruneCpermSlice: Uint8Array, pruneUdpermSlice: Uint8Array;
let GOAL_SLICE = 0;

function repCube(kind: string, coord: number): Cubie {
  const c = solvedCubie();
  if (kind === 'twist') {
    let t = coord, sum = 0;
    const co = new Array<number>(8).fill(0);
    for (let i = 6; i >= 0; i--) { co[i] = t % 3; t = (t / 3) | 0; sum += co[i]; }
    co[7] = (3 - (sum % 3)) % 3;
    c.co = co;
  } else if (kind === 'flip') {
    const eo = new Array<number>(12).fill(0);
    let sum = 0;
    for (let i = 10; i >= 0; i--) { eo[i] = (coord >> (10 - i)) & 1; sum += eo[i]; }
    eo[11] = sum & 1;
    c.eo = eo;
  } else if (kind === 'slice') {
    const pos = slicePositions(coord);
    const ep = new Array<number>(12).fill(-1);
    pos.forEach((p, i) => { ep[p] = 8 + i; });
    let nxt = 0;
    for (let i = 0; i < 12; i++) if (ep[i] < 0) ep[i] = nxt++;
    c.ep = ep;
  } else if (kind === 'cperm') {
    c.cp = permUnrank(coord, 8);
  } else if (kind === 'udperm') {
    const p = permUnrank(coord, 8);
    for (let i = 0; i < 8; i++) c.ep[i] = p[i];
  } else if (kind === 'sliceperm') {
    const p = permUnrank(coord, 4);
    for (let i = 0; i < 4; i++) c.ep[8 + i] = 8 + p[i];
  }
  return c;
}

function bfsPair(sizeA: number, sizeB: number, moveA: Uint16Array, moveB: Uint16Array, moves: number[], startA: number, startB: number): Uint8Array {
  const dist = new Uint8Array(sizeA * sizeB).fill(255);
  const queue = new Int32Array(sizeA * sizeB);
  let qh = 0, qt = 0;
  const start = startA * sizeB + startB;
  dist[start] = 0; queue[qt++] = start;
  while (qh < qt) {
    const cur = queue[qh++];
    const a = (cur / sizeB) | 0, b = cur - a * sizeB;
    const d = dist[cur] + 1;
    for (const m of moves) {
      const na = moveA[a * 18 + m], nb = moveB[b * 18 + m];
      const ni = na * sizeB + nb;
      if (dist[ni] === 255) { dist[ni] = d; queue[qt++] = ni; }
    }
  }
  return dist;
}
const ALL_MOVES = Array.from({ length: 18 }, (_, i) => i);

function buildTables(): void {
  const id = solvedCubie();
  GOAL_SLICE = sliceOf(id.ep);
  const fill = (kind: string, n: number, extract: (c: Cubie) => number): Uint16Array => {
    const tab = new Uint16Array(n * 18);
    for (let coord = 0; coord < n; coord++) {
      for (let m = 0; m < 18; m++) {
        const c = repCube(kind, coord);
        applyMove(c, m);
        tab[coord * 18 + m] = extract(c);
      }
    }
    return tab;
  };
  twistMove = fill('twist', N_TWIST, (c) => twistOf(c.co));
  flipMove = fill('flip', N_FLIP, (c) => flipOf(c.eo));
  sliceMove = fill('slice', N_SLICE, (c) => sliceOf(c.ep));
  cpermMove = fill('cperm', N_CPERM, (c) => permRank(c.cp, 8));
  udpermMove = fill('udperm', N_CPERM, (c) => permRank(c.ep.slice(0, 8), 8));
  slicePermMove = fill('sliceperm', N_SLICE24, (c) => {
    const q = [c.ep[8] - 8, c.ep[9] - 8, c.ep[10] - 8, c.ep[11] - 8];
    return permRank(q, 4);
  });
  pruneSliceTwist = bfsPair(N_SLICE, N_TWIST, sliceMove, twistMove, ALL_MOVES, GOAL_SLICE, 0);
  pruneSliceFlip = bfsPair(N_SLICE, N_FLIP, sliceMove, flipMove, ALL_MOVES, GOAL_SLICE, 0);
  pruneCpermSlice = bfsPair(N_CPERM, N_SLICE24, cpermMove, slicePermMove, P2_MOVES, 0, 0);
  pruneUdpermSlice = bfsPair(N_CPERM, N_SLICE24, udpermMove, slicePermMove, P2_MOVES, 0, 0);
}

// ------------------------------------------------------------ search helpers

/** Move filter shared by the searches: no same face twice, opposite faces in canonical order only. */
function allowed(mv: number, lastFace: number): boolean {
  const f = (mv / 3) | 0;
  if (f === lastFace) return false;
  if (lastFace >= 0 && OPP[f] === lastFace && f < lastFace) return false;
  return true;
}

/** Merge adjacent same-face moves (used at the phase1/phase2 junction). */
function simplify(moves: number[]): number[] {
  const out: number[] = [];
  for (const mv of moves) {
    const f = (mv / 3) | 0, p = mv % 3;
    if (out.length && ((out[out.length - 1] / 3) | 0) === f) {
      const q = out[out.length - 1] % 3;
      const sum = ((q + 1) + (p + 1)) % 4; // quarter-turn counts
      out.pop();
      if (sum !== 0) out.push(f * 3 + (sum - 1));
    } else out.push(mv);
  }
  return out;
}

// ------------------------------------------------------------- stage A: two-phase

let stageANodes = 0;
let stageABudget = 0;

let P2_ATTEMPT_CAP = 250000;
function phase2Search(cperm: number, udperm: number, slicePerm: number, limit: number, out: number[]): boolean {
  // IDA* inside G1; returns true and fills `out` when a completion of length <= limit exists.
  // One attempt may burn at most ATTEMPT_CAP stage-A nodes, so a single hard
  // phase-1 leaf cannot eat the whole stage-A budget.
  const ATTEMPT_CAP = P2_ATTEMPT_CAP;
  const startNodes = stageANodes;
  let bound = Math.max(
    pruneCpermSlice[cperm * 24 + slicePerm],
    pruneUdpermSlice[udperm * 24 + slicePerm],
  );
  const path: number[] = [];
  const dfs = (cp: number, up: number, sp: number, g: number, lastFace: number): boolean => {
    if (stageANodes > stageABudget || stageANodes - startNodes > ATTEMPT_CAP) return false;
    stageANodes++;
    const h = Math.max(pruneCpermSlice[cp * 24 + sp], pruneUdpermSlice[up * 24 + sp]);
    if (g + h > bound) return false;
    if (cp === 0 && up === 0 && sp === 0) { out.push(...path); return true; }
    if (g === bound) return false;
    for (const m of P2_MOVES) {
      if (!allowed(m, lastFace)) continue;
      path.push(m);
      if (dfs(cpermMove[cp * 18 + m], udpermMove[up * 18 + m], slicePermMove[sp * 18 + m], g + 1, (m / 3) | 0)) return true;
      path.pop();
    }
    return false;
  };
  while (bound <= limit) {
    path.length = 0;
    if (dfs(cperm, udperm, slicePerm, 0, -1)) return true;
    bound++;
  }
  return false;
}

function twoPhase(cube: Cubie, maxLen = 25): number[] | null {
  const startTwist = twistOf(cube.co), startFlip = flipOf(cube.eo), startSlice = sliceOf(cube.ep);
  const h0 = Math.max(
    pruneSliceTwist[startSlice * N_TWIST + startTwist],
    pruneSliceFlip[startSlice * N_FLIP + startFlip],
  );
  const work: Cubie = { cp: cube.cp.slice(), co: cube.co.slice(), ep: cube.ep.slice(), eo: cube.eo.slice() };
  const path: number[] = [];
  const result: number[] = [];
  let found = false;

  // Enumerate phase-1 prefixes reaching G1 at increasing depth bounds; at
  // each G1 leaf, try to complete phase 2 strictly inside the incumbent
  // total. The incumbent only shrinks, so later attempts are cheaper.
  // maxLen is an exclusive bound: only solutions shorter than it are kept.
  let bestLen = maxLen;
  const dfs = (twist: number, flip: number, slice: number, g: number, d1: number, lastFace: number): void => {
    if (stageANodes > stageABudget) return;
    stageANodes++;
    const h = Math.max(pruneSliceTwist[slice * N_TWIST + twist], pruneSliceFlip[slice * N_FLIP + flip]);
    if (g + h > d1) return;
    if (twist === 0 && flip === 0 && slice === GOAL_SLICE) {
      const cp = permRank(work.cp, 8);
      const up = permRank(work.ep.slice(0, 8), 8);
      const sp = permRank([work.ep[8] - 8, work.ep[9] - 8, work.ep[10] - 8, work.ep[11] - 8], 4);
      const lb2 = Math.max(pruneCpermSlice[cp * 24 + sp], pruneUdpermSlice[up * 24 + sp]);
      if (g + lb2 < bestLen) {
        const tail: number[] = [];
        if (phase2Search(cp, up, sp, bestLen - 1 - g, tail)) {
          result.length = 0;
          result.push(...path, ...tail);
          bestLen = g + tail.length;
          found = true;
        }
      }
      return;
    }
    if (g === d1) return;
    for (let m = 0; m < 18; m++) {
      if (!allowed(m, lastFace)) continue;
      applyMove(work, m);
      path.push(m);
      dfs(twistMove[twist * 18 + m], flipMove[flip * 18 + m], sliceMove[slice * 18 + m], g + 1, d1, (m / 3) | 0);
      path.pop();
      applyMove(work, invMove(m));
      if (stageANodes > stageABudget) return;
    }
  };

  // Enumerate until the stage-A node budget runs out; the best complete
  // solution seen is kept (the first one found already guarantees an answer).
  // A phase-1 prefix of depth >= bestLen can never complete inside the
  // bound, so the depth loop stops there too.
  for (let d1 = h0; d1 <= 12 && d1 < bestLen; d1++) {
    dfs(startTwist, startFlip, startSlice, 0, d1, -1);
    if (stageANodes > stageABudget) break;
  }
  return found ? simplify(result) : null;
}

// ------------------------------------------------- improvement: LNS re-solves

function invertSolution(moves: number[]): number[] {
  const out: number[] = [];
  for (let i = moves.length - 1; i >= 0; i--) out.push(invMove(moves[i]));
  return out;
}

const cloneCube = (c: Cubie): Cubie => ({ cp: c.cp.slice(), co: c.co.slice(), ep: c.ep.slice(), eo: c.eo.slice() });

// One deterministic work pool (two-phase search nodes) for the whole run,
// plus a per-cube cap so early cubes cannot starve the later ones.
let workLeft = 0;
let cubeCap = 0;

/** Enumerated two-phase solve of `cube`, spending at most `want` nodes.
 *  With maxLen set, only a solution strictly shorter than maxLen counts. */
function enumSolve(cube: Cubie, want: number, maxLen?: number): number[] | null {
  const budget = Math.min(want, workLeft, cubeCap);
  if (budget <= 0) return null;
  stageANodes = 0;
  stageABudget = budget;
  const sol = twoPhase(cube, maxLen);
  workLeft -= stageANodes;
  cubeCap -= stageANodes;
  return sol;
}

/** Best enumerated two-phase solution of the cube or its inverse. */
function bestTwoPhase(cube: Cubie, want: number, maxLen?: number): number[] | null {
  let best = enumSolve(cube, want, maxLen);
  const inv = enumSolve(inverseOf(cube), want, maxLen);
  if (inv) {
    const converted = invertSolution(inv);
    if (!best || converted.length < best.length) best = converted;
  }
  return best ? simplify(best) : null;
}

/**
 * Large-neighbourhood improvement: fix a prefix of the incumbent, re-solve
 * the remaining state from scratch (a fresh two-phase decomposition of the
 * tail, which is generally NOT a two-phase split of the whole cube), keep
 * the result when the total shrinks. Run on the inverse cube as well, which
 * amounts to suffix-fixing in the original orientation.
 */
function lns(cube: Cubie, incumbent: number[]): number[] {
  let best = incumbent;
  let improved = true;
  while (improved && cubeCap > 0) {
    improved = false;
    const lens = [best.length - 5, best.length - 7, best.length - 9, best.length - 11, best.length - 13, 4, 6, 8];
    for (const k of lens) {
      if (cubeCap <= 0) break;
      if (k <= 0 || k >= best.length) continue;
      const state = cloneCube(cube);
      for (let i = 0; i < k; i++) applyMove(state, best[i]);
      const tail = bestTwoPhase(state, 220000, best.length - k);
      if (tail && k + tail.length < best.length) {
        best = simplify(best.slice(0, k).concat(tail));
        improved = true;
        break;
      }
    }
  }
  return best;
}

/**
 * Window re-solve: replace a contiguous window of the incumbent by a
 * shorter sequence with the same net transformation. The window's
 * transformation W is computed on a solved cube; solving the cube
 * inverseOf(W) yields exactly the sequences whose net effect is W, and
 * the two-phase search is told to accept only lengths below the window
 * size. Unlike the prefix re-solves in lns(), this reaches the middle of
 * the solution too. Exact: the spliced sequence solves the same cube.
 */
function windowResolve(sol: number[]): number[] {
  let best = sol;
  let improved = true;
  let attempts = 0;
  while (improved && cubeCap > 0 && attempts < 48) {
    improved = false;
    outer:
    for (const w of [15, 13, 11, 9]) {
      if (w >= best.length) continue;
      for (let i = 0; i + w <= best.length; i++) {
        if (cubeCap <= 0 || attempts >= 48) break outer;
        attempts++;
        const W = solvedCubie();
        for (let j = i; j < i + w; j++) applyMove(W, best[j]);
        const rep = bestTwoPhase(inverseOf(W), 160000, w);
        if (rep && rep.length < w) {
          const cand = simplify(best.slice(0, i).concat(rep, best.slice(i + w)));
          if (cand.length < best.length) {
            best = cand;
            improved = true;
            break outer;
          }
        }
      }
    }
  }
  return best;
}

// ------------------------------------------- window polish (meet-in-middle)

// Every cube transformation reachable in <= 4 moves (BFS, shortest first),
// plus the list of those reachable in <= 3 moves. Built once, lazily.
let polishMap: Map<string, number[]> | null = null;
let polishEntries3: { seq: number[]; cube: Cubie }[] = [];

const keyOf = (c: Cubie): string =>
  c.cp.join(',') + '|' + c.co.join(',') + '|' + c.ep.join(',') + '|' + c.eo.join(',');

function ensurePolish(): void {
  if (polishMap) return;
  polishMap = new Map();
  const id = solvedCubie();
  polishMap.set(keyOf(id), []);
  polishEntries3 = [{ seq: [], cube: id }];
  let frontier: { seq: number[]; cube: Cubie }[] = [{ seq: [], cube: id }];
  for (let depth = 1; depth <= 4; depth++) {
    const next: { seq: number[]; cube: Cubie }[] = [];
    for (const { seq, cube } of frontier) {
      const lastFace = seq.length ? (seq[seq.length - 1] / 3) | 0 : -1;
      for (let m = 0; m < 18; m++) {
        if (!allowed(m, lastFace)) continue;
        const nc = cloneCube(cube);
        applyMove(nc, m);
        const key = keyOf(nc);
        if (!polishMap.has(key)) {
          const nseq = seq.concat(m);
          polishMap.set(key, nseq);
          next.push({ seq: nseq, cube: nc });
          if (depth <= 3) polishEntries3.push({ seq: nseq, cube: nc });
        }
      }
    }
    frontier = next;
  }
}

/**
 * Replace any window of 5..8 moves by a strictly shorter sequence with the
 * same net transformation (meet in the middle: <=3 moves + <=4 moves).
 * Exact and deterministic; can only shorten the solution.
 */
function polish(moves: number[]): number[] {
  ensurePolish();
  const map = polishMap!;
  let sol = moves.slice();
  let changed = true;
  while (changed) {
    changed = false;
    for (let w = 8; w >= 5 && !changed; w--) {
      for (let i = 0; i + w <= sol.length && !changed; i++) {
        const W = solvedCubie();
        for (let j = i; j < i + w; j++) applyMove(W, sol[j]);
        const direct = map.get(keyOf(W));
        if (direct && direct.length < w) {
          sol = simplify(sol.slice(0, i).concat(direct, sol.slice(i + w)));
          changed = true;
          break;
        }
        for (const A of polishEntries3) {
          if (A.seq.length === 0 || A.seq.length >= w) continue;
          const Bc = inverseOf(A.cube);
          multiply(Bc, W); // Bc = A^-1 . W  ->  A . Bc = W
          const bSeq = map.get(keyOf(Bc));
          if (bSeq && A.seq.length + bSeq.length < w) {
            sol = simplify(sol.slice(0, i).concat(A.seq, bSeq, sol.slice(i + w)));
            changed = true;
            break;
          }
        }
      }
    }
  }
  return sol;
}

// ------------------------------------- whole-cube rotations (axis variants)

// The two-phase decomposition is tied to the U/D axis. Solving the same
// cube conjugated by a whole-cube rotation puts a different pair of faces
// on that axis and reaches decompositions the identity frame cannot.
// A rotation is applied at the facelet level: permute the stickers by
// where each one lands under the rotation, then rename the colours by
// where each face's centre landed, which turns the physical rotation
// into a fixed-frame conjugation (a valid cube again). Solutions found
// in the rotated frame map back through the face permutation.
const ROT_LAND: Record<string, number[]> = {
  Rz: [42, 39, 36, 43, 40, 37, 44, 41, 38, 6, 3, 0, 7, 4, 1, 8, 5, 2, 24, 21, 18, 25, 22, 19, 26, 23, 20, 15, 12, 9, 16, 13, 10, 17, 14, 11, 33, 30, 27, 34, 31, 28, 35, 32, 29, 47, 50, 53, 46, 49, 52, 45, 48, 51],
  Rx: [18, 19, 20, 21, 22, 23, 24, 25, 26, 15, 12, 9, 16, 13, 10, 17, 14, 11, 27, 28, 29, 30, 31, 32, 33, 34, 35, 53, 52, 51, 50, 49, 48, 47, 46, 45, 38, 41, 44, 37, 40, 43, 36, 39, 42, 8, 7, 6, 5, 4, 3, 2, 1, 0],
};
const ROT_RENAME: Record<string, number[]> = { Rz: [4, 0, 2, 1, 3, 5], Rx: [2, 1, 3, 5, 4, 0] };
const ROT_FACEBACK: Record<string, number[]> = { Rz: [1, 3, 2, 4, 0, 5], Rx: [5, 1, 0, 2, 4, 3] };

function toFacelets(c: Cubie): string {
  const s = new Array<string>(54).fill('');
  for (let i = 0; i < 8; i++) {
    for (let k = 0; k < 3; k++) s[CORNER_FACELET[i][(c.co[i] + k) % 3]] = CORNER_COLOR[c.cp[i]][k];
  }
  for (let i = 0; i < 12; i++) {
    const a = EDGE_COLOR[c.ep[i]][0], b = EDGE_COLOR[c.ep[i]][1];
    s[EDGE_FACELET[i][c.eo[i]]] = a;
    s[EDGE_FACELET[i][1 - c.eo[i]]] = b;
  }
  for (let f = 0; f < 6; f++) s[9 * f + 4] = FACE_NAME[f];
  return s.join('');
}

function rotateCube(c: Cubie, frame: string): Cubie {
  const s = toFacelets(c);
  const land = ROT_LAND[frame], rename = ROT_RENAME[frame];
  const out = new Array<string>(54);
  for (let i = 0; i < 54; i++) out[land[i]] = s[i];
  for (let j = 0; j < 54; j++) out[j] = FACE_NAME[rename[FACE_NAME.indexOf(out[j])]];
  return fromFacelets(out.join(''));
}

const mapBackMoves = (sol: number[], frame: string): number[] => {
  const fm = ROT_FACEBACK[frame];
  return sol.map((m) => fm[(m / 3) | 0] * 3 + (m % 3));
};

/** Run fn with the per-cube node cap temporarily lowered to `cap`. */
function spendCap<T>(cap: number, fn: () => T): T {
  const before = cubeCap;
  cubeCap = Math.min(before, cap);
  const r = fn();
  const spent = Math.min(before, cap) - cubeCap;
  cubeCap = before - spent;
  return r;
}

/** Two-phase solve plus prefix/suffix re-solve improvement, one frame. */
function pipeline(cube: Cubie): number[] | null {
  let best = bestTwoPhase(cube, 600000);
  if (!best) return null;
  best = lns(cube, best);
  const invCube = inverseOf(cube);
  const invBest = lns(invCube, invertSolution(best));
  const converted = invertSolution(invBest);
  if (converted.length < best.length) best = converted;
  return best;
}

const STAGE_ID = 3400000;
const STAGE_FRAME = 700000;
function solveCube(cube: Cubie): number[] {
  // Identity frame first, with the largest share of the cube's budget.
  let best = spendCap(STAGE_ID, () => pipeline(cube));
  if (!best) throw new Error('two-phase found no solution');
  best = polish(best);
  // The same cube on the other two phase-1 axes, with smaller shares;
  // their incumbents compete with the identity frame's.
  for (const frame of ['Rz', 'Rx']) {
    if (cubeCap <= 0) break;
    const solF = spendCap(STAGE_FRAME, () => pipeline(rotateCube(cube, frame)));
    if (solF) {
      const sol = mapBackMoves(solF, frame);
      if (sol.length < best.length) best = polish(sol);
    }
  }
  // Whatever budget remains goes to the winner, in the identity frame.
  best = lns(cube, best);
  best = windowResolve(best);
  const again = polish(best);
  if (again.length < best.length) best = again;
  return simplify(best);
}

function main(): void {
  const inDir = process.argv[2] ?? process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const outDir = process.argv[3] ?? process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  buildTables();
  // (RUBIKS_BUDGET overrides the pool size for local tuning.)
  const POOL = Number(process.env.RUBIKS_BUDGET ?? '42000000');
  workLeft = POOL;
  const ids = readdirSync(inDir).sort();
  ids.forEach((id, idx) => {
    // Per-cube cap: an equal share of the pool, plus whatever earlier cubes
    // saved, but never so much that a later cube loses its stage-A reserve.
    const fairShare = Math.floor(POOL / ids.length);
    const spentBefore = POOL - workLeft;
    const carry = Math.max(0, fairShare * idx - spentBefore);
    const reserve = 1300000 * (ids.length - idx - 1);
    cubeCap = Math.max(0, Math.min(workLeft - reserve, fairShare + carry));
    const cube = fromFacelets(readFileSync(join(inDir, id, 'cube.txt'), 'utf8').trim());
    const sol = solveCube(cube);
    mkdirSync(join(outDir, id), { recursive: true });
    writeFileSync(join(outDir, id, 'solution.txt'), sol.map((m) => MOVE_NAME[m]).join(' ') + '\n');
  });
}
main();

