// Rubik's Cube solver for the make.fun rubiks-cube-solver-01 bounty (run 20261206).
//
// A from-scratch implementation of Kociemba's two-phase algorithm: phase 1
// drives a scrambled cube into the subgroup <U,D,R2,F2,L2,B2>, phase 2 solves
// inside it. Both phases are iterative-deepening depth-first searches pruned
// by exact distance tables, built at startup from the cubie model. The search
// is budgeted by a fixed node count, never by the clock, so two runs print
// byte-identical output. Six views of each cube (three phase-1 axes, each on
// the cube and its inverse) are searched and the shortest solution kept.
// Plain JavaScript, Node 22, no dependencies, nothing installed.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FACES = 'URFDLB';

// The six quarter turns, as cubie permutations plus orientation deltas.
// Entry [cp, co, ep, eo]: the cubie now at position `to` is the one the turn
// sends there, taken from the old cube, its twist changed by co[to]/eo[to].
// Corners 0..7 are URF UFL ULB UBR DFR DLF DBL DRB; edges 0..11 are
// UR UF UL UB DR DF DL DB FR FL BL BR.
const QT = [
  [[3, 0, 1, 2, 4, 5, 6, 7], [0, 0, 0, 0, 0, 0, 0, 0],
   [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  [[4, 1, 2, 0, 7, 5, 6, 3], [2, 0, 0, 1, 1, 0, 0, 2],
   [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  [[1, 5, 2, 3, 0, 4, 6, 7], [1, 2, 0, 0, 2, 1, 0, 0],
   [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0]],
  [[0, 1, 2, 3, 5, 6, 7, 4], [0, 0, 0, 0, 0, 0, 0, 0],
   [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  [[0, 2, 6, 3, 4, 1, 5, 7], [0, 1, 2, 0, 0, 2, 1, 0],
   [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
  [[0, 1, 3, 7, 4, 5, 2, 6], [0, 0, 1, 2, 0, 0, 2, 1],
   [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1]],
];

// Facelet indices of each corner / edge position, and the colour names.
// Facelet index = 9 * face + (n - 1), faces in U R F D L B order.
const CF = [[8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51]];
const EF = [[5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25],
  [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14]];
const CN = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EN = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

function newCube() {
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
}

function qturn(c, f) {
  const q = QT[f];
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[i] = c.cp[q[0][i]]; co[i] = (c.co[q[0][i]] + q[1][i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[i] = c.ep[q[2][i]]; eo[i] = (c.eo[q[2][i]] + q[3][i]) % 2; }
  c.cp = cp; c.co = co; c.ep = ep; c.eo = eo;
}

// Apply move m (face * 3 + power: 0 quarter, 1 half, 2 counter-quarter).
function turn(c, m) {
  const f = (m / 3) | 0, n = (m % 3) + 1;
  for (let k = 0; k < n; k++) qturn(c, f);
}

function isSolved(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}

function toFacelets(c) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++)
    for (let n = 0; n < 3; n++) out[CF[i][(n + c.co[i]) % 3]] = CN[c.cp[i]][n];
  for (let i = 0; i < 12; i++)
    for (let n = 0; n < 2; n++) out[EF[i][(n + c.eo[i]) % 2]] = EN[c.ep[i]][n];
  return out.join('');
}

function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = newCube();
  const seenC = new Set();
  for (let i = 0; i < 8; i++) {
    let o = 0;
    while (o < 3 && s[CF[i][o]] !== 'U' && s[CF[i][o]] !== 'D') o++;
    if (o === 3) return null;
    const j = CN.findIndex((cc) => cc[0] === s[CF[i][o]] && cc[1] === s[CF[i][(o + 1) % 3]] && cc[2] === s[CF[i][(o + 2) % 3]]);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j); c.cp[i] = j; c.co[i] = o;
  }
  const seenE = new Set();
  for (let i = 0; i < 12; i++) {
    const a = s[EF[i][0]], b = s[EF[i][1]];
    let j = EN.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) { j = EN.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j); c.ep[i] = j; c.eo[i] = o;
  }
  if (toFacelets(c) !== s) return null;
  return c;
}

function invertCube(c) {
  const v = newCube();
  for (let i = 0; i < 8; i++) { v.cp[c.cp[i]] = i; v.co[c.cp[i]] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { v.ep[c.ep[i]] = i; v.eo[c.ep[i]] = c.eo[i]; }
  return v;
}

function invertMoves(ms) {
  const out = new Array(ms.length);
  for (let k = ms.length - 1; k >= 0; k--) {
    const m = ms[k], p = m % 3;
    out[ms.length - 1 - k] = ((m / 3) | 0) * 3 + (p === 1 ? 1 : 2 - p);
  }
  return out;
}

function moveName(m) { return FACES[(m / 3) | 0] + ['', '2', "'"][m % 3]; }

// ---- Coordinates ----------------------------------------------------------
// twist 0..2186 (corner twists, base 3), flip 0..2047 (edge flips, base 2),
// and partial-permutation coordinates: a run of cubies lo..hi among the
// positions, indexed as (combination rank) * k! + (order rank), combination
// rank in colex order, order rank as a Lehmer code.

const FACT = [1, 1, 2, 6, 24, 120, 720, 5040];
function C(n, k) {
  if (k < 0 || k > n) return 0;
  if (k > n - k) k = n - k;
  let s = 1;
  for (let i = 0; i < k; i++) s = (s * (n - i)) / (i + 1);
  return s;
}

function twistOf(co) { let v = 0; for (let i = 0; i < 7; i++) v = 3 * v + co[i]; return v; }
function flipOf(eo) { let v = 0; for (let i = 0; i < 11; i++) v = 2 * v + eo[i]; return v; }
function setTwist(co, v) {
  let s = 0;
  for (let i = 6; i >= 0; i--) { co[i] = v % 3; v = (v / 3) | 0; s += co[i]; }
  co[7] = (3 - (s % 3)) % 3;
}
function setFlip(eo, v) {
  let s = 0;
  for (let i = 10; i >= 0; i--) { eo[i] = v % 2; v = (v / 2) | 0; s += eo[i]; }
  eo[11] = (2 - (s % 2)) % 2;
}

function ppGet(p, lo, hi, top = false) {
  // Combination rank counts positions from the bottom, except with top=true
  // it counts from the top, so the solved combination (slice edges in the
  // slice) ranks 0. The order rank is always the Lehmer code of the tracked
  // cubies in ascending-position order.
  const n = p.length, k = hi - lo + 1, ord = [];
  let comb = 0, seen = 0;
  if (top) {
    for (let j = n - 1; j >= 0; j--) {
      const v = p[j];
      if (v >= lo && v <= hi) { comb += C(n - 1 - j, seen + 1); seen++; }
    }
    for (let j = 0; j < n; j++) { const v = p[j]; if (v >= lo && v <= hi) ord.push(v); }
  } else {
    for (let j = 0; j < n; j++) {
      const v = p[j];
      if (v >= lo && v <= hi) { comb += C(j, seen + 1); ord.push(v); seen++; }
    }
  }
  let r = 0;
  const rem = [];
  for (let v = lo; v <= hi; v++) rem.push(v);
  for (let i = 0; i < k; i++) { const ix = rem.indexOf(ord[i]); r = r * (k - i) + ix; rem.splice(ix, 1); }
  return comb * FACT[k] + r;
}

function ppSet(p, lo, hi, idx, top = false) {
  const n = p.length, k = hi - lo + 1;
  let rank = idx % FACT[k], comb = (idx / FACT[k]) | 0;
  const rem = [];
  for (let v = lo; v <= hi; v++) rem.push(v);
  const ord = new Array(k);
  for (let i = 0; i < k; i++) {
    const f = FACT[k - 1 - i], d = (rank / f) | 0;
    rank %= f; ord[i] = rem.splice(d, 1)[0];
  }
  const rest = [];
  for (let v = 0; v < n; v++) if (v < lo || v > hi) rest.push(v);
  let ri = 0;
  if (top) {
    let x = k - 1, c = comb;
    for (let j = 0; j < n; j++) {
      const cc = C(n - 1 - j, x + 1);
      if (c - cc >= 0) { p[j] = ord[k - 1 - x]; c -= cc; x--; }
      else p[j] = rest[ri++];
    }
    return;
  }
  const pos = new Array(k);
  let c = comb;
  for (let i = k - 1; i >= 0; i--) {
    let s = i;
    while (C(s + 1, i + 1) <= c) s++;
    pos[i] = s; c -= C(s, i + 1);
  }
  const inSet = new Set(pos);
  let oi = 0;
  for (let j = 0; j < n; j++) {
    if (inSet.has(j)) p[j] = ord[oi++];
    else p[j] = rest[ri++];
  }
}

function cornerParity(cp) {
  let s = 0;
  for (let i = 7; i >= 1; i--) for (let j = i - 1; j >= 0; j--) if (cp[j] > cp[i]) s++;
  return s % 2;
}

// ---- Tables ---------------------------------------------------------------
// Move tables: coordinate value after each of the 18 moves. Pruning tables:
// exact distances by breadth-first search from solved, for the (flip, slice)
// and (twist, slice) pairs in phase 1 and the (coordinate, slice-order,
// parity) triples in phase 2. The slice coordinate is the combination half
// of the FRtoBR coordinate (slice edges FR..BR among the 12 positions).

const N_TWIST = 2187, N_FLIP = 2048, N_SLICE = 495;
const N_FRTOBR = 11880, N_URFTODLF = 20160, N_URTODF = 20160;
const N_URTOUL = 1320, N_UBTODF = 1320, N_SLICE_ORD = 24;

// Phase-2 moves: U U2 U' R2 F2 D D2 D' L2 B2.
const P2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const IS_P2 = new Uint8Array(18);
for (const m of P2) IS_P2[m] = 1;

const ALL = Array.from({ length: 18 }, (_, m) => m);
// Moves allowed after a move of face `last` (6 = none yet): never the same
// face twice running, opposite faces only in U-then-D, R-then-L, F-then-B
// order, so no sequence is tried twice.
function nextMoves(set, last) {
  const out = [];
  for (const m of set) {
    const f = (m / 3) | 0;
    if (last === 6 || (f !== last && f !== last - 3)) out.push(m);
  }
  return out;
}
const NEXT1 = Array.from({ length: 7 }, (_, l) => nextMoves(ALL, l));
const NEXT2 = Array.from({ length: 7 }, (_, l) => nextMoves(P2, l));

// Coordinate descriptors for move-table building.
const DESCS = [
  { n: N_TWIST, kind: 'twist' },
  { n: N_FLIP, kind: 'flip' },
  { n: N_FRTOBR, lo: 8, hi: 11, corner: false, top: true },
  { n: N_URFTODLF, lo: 0, hi: 5, corner: true },
  { n: N_URTODF, lo: 0, hi: 5, corner: false },
  { n: N_URTOUL, lo: 0, hi: 2, corner: false },
  { n: N_UBTODF, lo: 3, hi: 5, corner: false },
];

function coordOf(c, d) {
  if (d.kind === 'twist') return twistOf(c.co);
  if (d.kind === 'flip') return flipOf(c.eo);
  return ppGet(d.corner ? c.cp : c.ep, d.lo, d.hi, d.top);
}

function buildMoveTable(d) {
  const t = new Int32Array(d.n * 18);
  const c = newCube();
  for (let i = 0; i < d.n; i++) {
    const s = newCube();
    if (d.kind === 'twist') setTwist(s.co, i);
    else if (d.kind === 'flip') setFlip(s.eo, i);
    else if (d.corner) ppSet(s.cp, d.lo, d.hi, i, d.top);
    else ppSet(s.ep, d.lo, d.hi, i, d.top);
    c.cp = s.cp; c.co = s.co; c.ep = s.ep; c.eo = s.eo;
    for (let f = 0; f < 6; f++) {
      for (let p = 0; p < 3; p++) { qturn(c, f); t[i * 18 + f * 3 + p] = coordOf(c, d); }
      qturn(c, f);
    }
  }
  return t;
}

function buildPrune(size, moves, next) {
  const dist = new Uint8Array(size).fill(255);
  dist[0] = 0;
  const q = new Int32Array(size);
  let h = 0, t = 0;
  q[t++] = 0;
  while (h < t) {
    const i = q[h++], dd = dist[i];
    for (const m of moves) {
      const j = next(i, m);
      if (dist[j] === 255) { dist[j] = dd + 1; q[t++] = j; }
    }
  }
  return dist;
}

const T = {};
function buildTables() {
  const [tw, fl, fr, uc, ud, ul, ub] = DESCS.map(buildMoveTable);
  T.twist = tw; T.flip = fl; T.frToBr = fr;
  T.urfToDlf = uc; T.urToDf = ud; T.urToUl = ul; T.ubToDf = ub;
  T.slice = new Int32Array(N_SLICE * 18);
  for (let s = 0; s < N_SLICE; s++)
    for (let m = 0; m < 18; m++) T.slice[s * 18 + m] = (T.frToBr[s * 24 * 18 + m] / 24) | 0;
  T.sliceFlip = buildPrune(N_FLIP * N_SLICE, ALL, (i, m) =>
    T.flip[((i / N_SLICE) | 0) * 18 + m] * N_SLICE + T.slice[(i % N_SLICE) * 18 + m]);
  T.sliceTwist = buildPrune(N_TWIST * N_SLICE, ALL, (i, m) =>
    T.twist[((i / N_SLICE) | 0) * 18 + m] * N_SLICE + T.slice[(i % N_SLICE) * 18 + m]);
  const p2next = (ct) => (i, m) => {
    const par = i % 2, fr2 = ((i / 2) | 0) % N_SLICE_ORD, cc = ((i / 2 / N_SLICE_ORD) | 0);
    return (ct[cc * 18 + m] * N_SLICE_ORD + T.frToBr[fr2 * 18 + m]) * 2 + (par ^ (m % 3 === 1 ? 0 : 1));
  };
  T.p2urf = buildPrune(N_SLICE_ORD * N_URFTODLF * 2, P2, p2next(T.urfToDlf));
  T.p2urd = buildPrune(N_SLICE_ORD * N_URTODF * 2, P2, p2next(T.urToDf));
  // Merge the two half-coordinates of phase 2 (edges UR..UL and UB..DF) into
  // URtoDF. Inside the subgroup those six edges sit in the eight non-slice
  // positions, so each half-coordinate stays under 336 and the table is
  // 336 x 336; -1 marks a pair no cube has.
  T.merge = new Int32Array(336 * 336);
  const a = newCube(), b = newCube();
  for (let x = 0; x < 336; x++) for (let y = 0; y < 336; y++) {
    const sa = newCube(), sb = newCube();
    ppSet(sa.ep, 0, 2, x); ppSet(sb.ep, 3, 5, y);
    a.ep = sa.ep; b.ep = sb.ep;
    const ep = new Array(12).fill(-1);
    for (let i = 0; i < 12; i++) if (a.ep[i] <= 2) ep[i] = a.ep[i];
    let bad = false;
    for (let i = 0; i < 12; i++) {
      if (b.ep[i] >= 3 && b.ep[i] <= 5) {
        if (ep[i] !== -1) { bad = true; break; }
        ep[i] = b.ep[i];
      }
    }
    if (bad) { T.merge[x * 336 + y] = -1; continue; }
    let r = 6;
    for (let i = 0; i < 12; i++) if (ep[i] === -1) ep[i] = r++;
    T.merge[x * 336 + y] = ppGet(ep, 0, 5);
  }
  // Cache table references in locals for the hot search loops.
  M_FLIP = T.flip; M_TWIST = T.twist; M_SLICE = T.slice; M_FR = T.frToBr;
  M_UC = T.urfToDlf; M_UD = T.urToDf; M_UL = T.urToUl; M_UB = T.ubToDf;
  M_MERGE = T.merge; P_SF = T.sliceFlip; P_ST = T.sliceTwist;
  P_P2U = T.p2urf; P_P2D = T.p2urd;
}

// ---- Search ---------------------------------------------------------------
// One budgeted two-phase search. State shared by the nested searches, reset
// by solveOne for every call. `spent` counts nodes; crossing `limit` stops.
// Table references are cached in locals: the search is hot enough that
// property lookups on T cost real time.

let spent = 0, limit = 0, stop = false, firstOnly = false;
let best = null, bestLen = 0;
const path = new Int8Array(32);
let fl0, tw0, sl0, pa0, uc0, ul0, ub0, fr0;
let M_FLIP, M_TWIST, M_SLICE, M_FR, M_UC, M_UD, M_UL, M_UB, M_MERGE;
let P_SF, P_ST, P_P2U, P_P2D;

function d1(fl, tw, sl) {
  const a = P_SF[fl * N_SLICE + sl], b = P_ST[tw * N_SLICE + sl];
  return a > b ? a : b;
}
function d2(ud, uc, fr, pa) {
  const a = P_P2D[(ud * N_SLICE_ORD + fr) * 2 + pa];
  const b = P_P2U[(uc * N_SLICE_ORD + fr) * 2 + pa];
  return a > b ? a : b;
}

function search2(depth, togo, ud, uc, fr, pa, last) {
  if (++spent > limit) { stop = true; return false; }
  const dd = d2(ud, uc, fr, pa);
  if (togo === 0) return dd === 0;
  if (dd > togo) return false;
  const ms = NEXT2[last];
  for (let k = 0; k < ms.length; k++) {
    const m = ms[k];
    path[depth] = m;
    if (search2(depth + 1, togo - 1, M_UD[ud * 18 + m], M_UC[uc * 18 + m],
      M_FR[fr * 18 + m], pa ^ (m % 3 === 1 ? 0 : 1), (m / 3) | 0)) return true;
    if (stop) return false;
  }
  return false;
}

function tryPhase2(d1len) {
  let uc = uc0, fr = fr0, pa = pa0, ul = ul0, ub = ub0;
  for (let i = 0; i < d1len; i++) {
    const m = path[i];
    uc = M_UC[uc * 18 + m]; fr = M_FR[fr * 18 + m];
    pa ^= m % 3 === 1 ? 0 : 1;
    ul = M_UL[ul * 18 + m]; ub = M_UB[ub * 18 + m];
  }
  const ud = M_MERGE[ul * 336 + ub];
  const last = d1len === 0 ? 6 : (path[d1len - 1] / 3) | 0;
  for (let d2len = d2(ud, uc, fr, pa); d1len + d2len < bestLen; d2len++) {
    if (search2(d1len, d2len, ud, uc, fr, pa, last)) {
      best = Array.from(path.subarray(0, d1len + d2len));
      bestLen = d1len + d2len;
      if (firstOnly) stop = true;
      return;
    }
    if (stop) return;
  }
}

function search1(depth, togo, fl, tw, sl, last) {
  if (++spent > limit) { stop = true; return; }
  const dd = d1(fl, tw, sl);
  if (togo === 0) {
    if (dd === 0 && (depth === 0 || !IS_P2[path[depth - 1]])) tryPhase2(depth);
    return;
  }
  if (dd > togo) return;
  const ms = NEXT1[last];
  for (let k = 0; k < ms.length; k++) {
    const m = ms[k];
    path[depth] = m;
    search1(depth + 1, togo - 1, M_FLIP[fl * 18 + m], M_TWIST[tw * 18 + m],
      M_SLICE[sl * 18 + m], (m / 3) | 0);
    if (stop) return;
  }
}

// One two-phase search of `cube`. maxLen: longest solution worth finding.
// nodeBudget: fixed node budget (Infinity spends until the search is done).
// d1Cap: deepest phase 1 worth enumerating. first: stop at first solution.
function solveOne(cube, { maxLen = 22, nodeBudget = Infinity, d1Cap = 22, first = false } = {}) {
  fl0 = flipOf(cube.eo); tw0 = twistOf(cube.co);
  fr0 = ppGet(cube.ep, 8, 11, true); sl0 = (fr0 / 24) | 0;
  pa0 = cornerParity(cube.cp);
  uc0 = ppGet(cube.cp, 0, 5); ul0 = ppGet(cube.ep, 0, 2); ub0 = ppGet(cube.ep, 3, 5);
  best = null; bestLen = maxLen + 1;
  spent = 0; stop = false; firstOnly = first; limit = nodeBudget;
  for (let d1len = 0; d1len < bestLen && d1len <= d1Cap && !stop; d1len++)
    search1(0, d1len, fl0, tw0, sl0, 6);
  return best;
}

// ---- Views ----------------------------------------------------------------
// The two-phase search depends on which faces are U and D and on the cube
// versus its inverse, so the same cube searched from several views finds
// different solutions. Six views: the three phase-1 axes (U, R, F on top),
// each on the cube and its inverse. Built from 3D geometry: every facelet
// has a position and an outward normal, the 24 rotations are the signed
// permutation matrices with determinant +1.

function faceGeom(face, row, col) {
  switch (face) {
    case 0: return [[-1 + col, 1, -1 + row], [0, 1, 0]];
    case 1: return [[1, 1 - row, 1 - col], [1, 0, 0]];
    case 2: return [[-1 + col, 1 - row, 1], [0, 0, 1]];
    case 3: return [[-1 + col, -1, 1 - row], [0, -1, 0]];
    case 4: return [[-1, 1 - row, -1 + col], [-1, 0, 0]];
    default: return [[1 - col, 1 - row, -1], [0, 0, -1]];
  }
}

function buildViews() {
  const geom = new Array(54), byKey = new Map();
  for (let f = 0; f < 6; f++) for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) {
    const [p, n] = faceGeom(f, r, c);
    const i = 9 * f + 3 * r + c;
    geom[i] = [p, n];
    byKey.set(p.join(',') + '|' + n.join(','), i);
  }
  const normalToFace = new Map();
  for (let f = 0; f < 6; f++) normalToFace.set(geom[9 * f + 4][1].join(','), f);
  const matVec = (m, v) => [
    m[0][0] * v[0] + m[0][1] * v[1] + m[0][2] * v[2],
    m[1][0] * v[0] + m[1][1] * v[1] + m[1][2] * v[2],
    m[2][0] * v[0] + m[2][1] * v[1] + m[2][2] * v[2]];
  const perms = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]];
  const permSign = [1, -1, -1, 1, 1, -1];
  const matrices = [];
  for (let pi = 0; pi < 6; pi++) for (let s0 = -1; s0 <= 1; s0 += 2)
    for (let s1 = -1; s1 <= 1; s1 += 2) for (let s2 = -1; s2 <= 1; s2 += 2) {
      if (permSign[pi] * s0 * s1 * s2 !== 1) continue;
      const m = [[0, 0, 0], [0, 0, 0], [0, 0, 0]];
      const p = perms[pi], s = [s0, s1, s2];
      for (let r = 0; r < 3; r++) m[r][p[r]] = s[r];
      matrices.push(m);
    }
  const mapsFor = (m) => {
    const posPerm = new Array(54);
    for (let i = 0; i < 54; i++)
      posPerm[i] = byKey.get(matVec(m, geom[i][0]).join(',') + '|' + matVec(m, geom[i][1]).join(','));
    const faceMap = new Array(6);
    for (let f = 0; f < 6; f++) faceMap[f] = normalToFace.get(matVec(m, geom[9 * f + 4][1]).join(','));
    return { posPerm, faceMap };
  };
  const axisMaps = [];
  for (const face of [0, 1, 2]) {
    for (const m of matrices) {
      const maps = mapsFor(m);
      if (maps.faceMap[face] === 0) { axisMaps.push(maps); break; }
    }
  }
  return axisMaps.flatMap((maps) => {
    const invFace = new Array(6);
    for (let f = 0; f < 6; f++) invFace[maps.faceMap[f]] = f;
    const rotateString = (s) => {
      const out = new Array(54);
      for (let i = 0; i < 54; i++) out[maps.posPerm[i]] = FACES[maps.faceMap[FACES.indexOf(s[i])]];
      return out.join('');
    };
    const mapBack = (moves) => moves.map((m) => invFace[(m / 3) | 0] * 3 + (m % 3));
    return [{ rotateString, mapBack, invert: false }, { rotateString, mapBack, invert: true }];
  });
}

// ---- Driver ---------------------------------------------------------------
// Two stages per cube, six views each (three axes, each on the cube and its
// inverse). Stage A hunts only for solutions at or under 16 moves (par tops
// out at 16), so its whole budget is spent on short solutions; stage B falls
// back to any solution up to 22 moves when stage A finds nothing. A 14-move
// solution scores 1,000 whatever the par (par is at least 14), so the view
// loop stops there.

const NODES_A = 4000000;
const NODES_B = 20000000;

function solveStage(cube, views, maxLen, budget) {
  let bestSol = null;
  for (const view of views) {
    const rotated = fromFacelets(view.rotateString(toFacelets(cube)));
    const target = view.invert ? invertCube(rotated) : rotated;
    const found = solveOne(target, { maxLen, nodeBudget: budget, d1Cap: 12 });
    if (found) {
      const back = view.mapBack(view.invert ? invertMoves(found) : found);
      if (!bestSol || back.length < bestSol.length) bestSol = back;
      if (bestSol.length <= 14) break;
    }
  }
  return bestSol;
}

function solveBest(cube, views) {
  // Stage A over all six views hunts for a short (<=16) solution; stage B
  // over the three axis views (a cube and its inverse share a two-phase
  // minimum, so the inverse views add nothing once the budget is deep)
  // falls back to any solution up to 22 moves.
  let bestSol = solveStage(cube, views, 16, NODES_A);
  if (!bestSol) bestSol = solveStage(cube, views.filter((v) => !v.invert), 22, NODES_B);
  if (!bestSol) bestSol = solveOne(cube, { maxLen: 22, nodeBudget: Infinity, d1Cap: 22, first: true });
  return bestSol;
}

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

buildTables();
const views = buildViews();
for (const id of readdirSync(INPUT_DIR).sort()) {
  const text = readFileSync(join(INPUT_DIR, id, 'cube.txt'), 'utf8').trim();
  const cube = fromFacelets(text);
  const moves = cube ? solveBest(cube, views) : null;
  mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
  writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'),
    moves ? moves.map(moveName).join(' ') + '\n' : '');
}
