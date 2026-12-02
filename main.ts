// Two-phase Rubik's Cube solver (Kociemba's algorithm), implemented from the
// published algorithm: phase 1 brings the cube into the <U,D,R2,F2,L2,B2>
// subgroup (orientations solved, UD-slice edges in the slice), phase 2 solves
// it inside that subgroup. All search budgets are counted in nodes, never in
// wall-clock time, so two runs on the same input give byte-identical output.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------------------
// Cubie model. Corners: URF UFL ULB UBR DFR DLF DBL DRB.
// Edges: UR UF UL UB DR DF DL DB FR FL BL BR. Faces in the order U R F D L B.
// A move id is face * 3 + power, power 0 = quarter clockwise, 1 = half,
// 2 = quarter counter-clockwise.
// ---------------------------------------------------------------------------
const BASIC_CP = [
  [3, 0, 1, 2, 4, 5, 6, 7],
  [4, 1, 2, 0, 7, 5, 6, 3],
  [1, 5, 2, 3, 0, 4, 6, 7],
  [0, 1, 2, 3, 5, 6, 7, 4],
  [0, 2, 6, 3, 4, 1, 5, 7],
  [0, 1, 3, 7, 4, 5, 2, 6],
];
const BASIC_CO = [
  [0, 0, 0, 0, 0, 0, 0, 0],
  [2, 0, 0, 1, 1, 0, 0, 2],
  [1, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 2, 0, 0, 2, 1, 0],
  [0, 0, 1, 2, 0, 0, 2, 1],
];
const BASIC_EP = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11],
  [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0],
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11],
  [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11],
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11],
  [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7],
];
const BASIC_EO = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];

// The 18 move cubies, built by repeating each basic turn.
const MOVE_CP = [], MOVE_CO = [], MOVE_EP = [], MOVE_EO = [];
for (let f = 0; f < 6; f++) {
  let cp = [0, 1, 2, 3, 4, 5, 6, 7], co = [0, 0, 0, 0, 0, 0, 0, 0];
  let ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo = new Array(12).fill(0);
  for (let p = 0; p < 3; p++) {
    const ncp = new Array(8), nco = new Array(8), nep = new Array(12), neo = new Array(12);
    for (let i = 0; i < 8; i++) { const s = BASIC_CP[f][i]; ncp[i] = cp[s]; nco[i] = (co[s] + BASIC_CO[f][i]) % 3; }
    for (let i = 0; i < 12; i++) { const s = BASIC_EP[f][i]; nep[i] = ep[s]; neo[i] = (eo[s] + BASIC_EO[f][i]) % 2; }
    cp = ncp; co = nco; ep = nep; eo = neo;
    MOVE_CP.push(cp); MOVE_CO.push(co); MOVE_EP.push(ep); MOVE_EO.push(eo);
  }
}

function applyMove(st, m) {
  const mcp = MOVE_CP[m], mco = MOVE_CO[m], mep = MOVE_EP[m], meo = MOVE_EO[m];
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { const s = mcp[i]; cp[i] = st.cp[s]; co[i] = (st.co[s] + mco[i]) % 3; }
  for (let i = 0; i < 12; i++) { const s = mep[i]; ep[i] = st.ep[s]; eo[i] = (st.eo[s] + meo[i]) % 2; }
  return { cp, co, ep, eo };
}

// ---------------------------------------------------------------------------
// Facelet string -> cubie state. Facelet layout follows the usual net:
// faces U R F D L B, nine facelets each, row by row seen from outside.
// ---------------------------------------------------------------------------
const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46],
  [32, 16], [28, 25], [30, 43], [34, 52],
  [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

function fromFacelets(str) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    for (let n = 0; n < 3; n++) {
      const c = str[CORNER_FACELET[i][n]];
      if (c === 'U' || c === 'D') { ori = n; break; }
    }
    co[i] = ori;
    const a = str[CORNER_FACELET[i][0]], b = str[CORNER_FACELET[i][1]], c = str[CORNER_FACELET[i][2]];
    for (let j = 0; j < 8; j++) {
      const col = CORNER_COLOR[j];
      if (col.includes(a) && col.includes(b) && col.includes(c)) { cp[i] = j; break; }
    }
  }
  for (let i = 0; i < 12; i++) {
    const a = str[EDGE_FACELET[i][0]], b = str[EDGE_FACELET[i][1]];
    for (let j = 0; j < 12; j++) {
      const col = EDGE_COLOR[j];
      if ((col[0] === a && col[1] === b) || (col[0] === b && col[1] === a)) {
        ep[i] = j;
        eo[i] = col[0] === a ? 0 : 1;
        break;
      }
    }
  }
  return { cp, co, ep, eo };
}

function inverseState(st) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[st.cp[i]] = i; co[st.cp[i]] = (3 - st.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[st.ep[i]] = i; eo[st.ep[i]] = st.eo[i]; }
  return { cp, co, ep, eo };
}

// ---------------------------------------------------------------------------
// Coordinates.
// ---------------------------------------------------------------------------
const Cnk = [];
for (let n = 0; n <= 12; n++) { Cnk.push(new Array(13).fill(0)); Cnk[n][0] = 1; Cnk[n][n] = 1; for (let k = 1; k < n; k++) Cnk[n][k] = Cnk[n - 1][k - 1] + Cnk[n - 1][k]; }

function twistCoord(co) { let c = 0; for (let i = 6; i >= 0; i--) c = c * 3 + co[i]; return c; }
function flipCoord(eo) { let c = 0; for (let i = 10; i >= 0; i--) c = c * 2 + eo[i]; return c; }
// Colex rank of the set of positions holding the four slice edges (8..11).
function sliceCoord(ep) {
  let c = 0, k = 0;
  for (let p = 0; p < 12; p++) if (ep[p] >= 8) { k++; c += Cnk[p][k]; }
  return c;
}
const SLICE_GOAL = sliceCoord([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]); // 494
function permCoord(p) { // permutation of 0..n-1 -> factorial rank
  const n = p.length; let c = 0;
  for (let i = 0; i < n; i++) { let cnt = 0; for (let j = i + 1; j < n; j++) if (p[j] < p[i]) cnt++; c = c * (n - i) + cnt; }
  return c;
}
function unrankPerm(coord, n) {
  const p = new Array(n); const avail = []; for (let i = 0; i < n; i++) avail.push(i);
  for (let i = n - 1; i >= 0; i--) { const f = fact(i); const idx = Math.floor(coord / f); coord -= idx * f; p[n - 1 - i] = avail.splice(idx, 1)[0]; }
  return p;
}
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
function fact(n) { return FACT[n]; }

// Representatives for coordinate move-table construction.
function twistRep(coord) {
  const co = new Array(8); let s = 0;
  for (let i = 0; i < 7; i++) { co[i] = coord % 3; coord = (coord / 3) | 0; s += co[i]; }
  co[7] = (3 - (s % 3)) % 3;
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co, ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: new Array(12).fill(0) };
}
function flipRep(coord) {
  const eo = new Array(12); let s = 0;
  for (let i = 0; i < 11; i++) { eo[i] = coord % 2; coord = (coord / 2) | 0; s += eo[i]; }
  eo[11] = s % 2;
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: new Array(8).fill(0), ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo };
}
function sliceRep(coord) {
  // Unrank colex positions of the four slice edges.
  const pos = [];
  let c = coord;
  for (let k = 4; k >= 1; k--) { let p = k - 1; while (Cnk[p + 1][k] <= c) p++; pos.push(p); c -= Cnk[p][k]; }
  pos.reverse();
  const ep = new Array(12); let si = 8, ui = 0;
  const inPos = new Set(pos);
  for (let p = 0; p < 12; p++) ep[p] = inPos.has(p) ? si++ : ui++;
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: new Array(8).fill(0), ep, eo: new Array(12).fill(0) };
}
function cpRep(coord) {
  return { cp: unrankPerm(coord, 8), co: new Array(8).fill(0), ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: new Array(12).fill(0) };
}
function epRep(coord) { // phase-2 UD edge permutation; slice edges stay home
  const p = unrankPerm(coord, 8);
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: new Array(8).fill(0), ep: [...p, 8, 9, 10, 11], eo: new Array(12).fill(0) };
}
function spRep(coord) { // permutation of the slice edges inside the slice
  const p = unrankPerm(coord, 4).map(x => x + 8);
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: new Array(8).fill(0), ep: [0, 1, 2, 3, 4, 5, 6, 7, ...p], eo: new Array(12).fill(0) };
}
function spCoord(ep) { return permCoord([ep[8] - 8, ep[9] - 8, ep[10] - 8, ep[11] - 8]); }
function epCoord(ep) { return permCoord(ep.slice(0, 8)); }

// ---------------------------------------------------------------------------
// Move tables.
// ---------------------------------------------------------------------------
function buildTable(size, rep, extract, moves) {
  const t = new Uint16Array(size * moves.length);
  for (let c = 0; c < size; c++) {
    const st = rep(c);
    for (let i = 0; i < moves.length; i++) t[c * moves.length + i] = extract(applyMove(st, moves[i]));
  }
  return t;
}
const ALL = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17];
const P2 = [0, 1, 2, 9, 10, 11, 4, 7, 13, 16]; // U U2 U' D D2 D' R2 F2 L2 B2
const twistMove = buildTable(2187, twistRep, s => twistCoord(s.co), ALL);
const flipMove = buildTable(2048, flipRep, s => flipCoord(s.eo), ALL);
const sliceMove = buildTable(495, sliceRep, s => sliceCoord(s.ep), ALL);
const cpMove = buildTable(40320, cpRep, s => permCoord(s.cp), P2);
const epMove = buildTable(40320, epRep, s => epCoord(s.ep), P2);
const spMove = buildTable(24, spRep, s => spCoord(s.ep), P2);

// ---------------------------------------------------------------------------
// Pruning tables by breadth-first search from the goal.
// ---------------------------------------------------------------------------
// The tables are built on the product of two coordinates with JOINT moves:
// one move changes both coordinates at once, exactly as on the real cube.
function prunePair(sizeA, sizeB, tabA, tabB, movesPerState, goalB) {
  const size = sizeA * sizeB;
  const t = new Uint8Array(size).fill(255);
  const q = new Int32Array(size);
  let qh = 0, qt = 0;
  t[goalB] = 0; q[qt++] = goalB; // coordinate A of the goal is 0
  while (qh < qt) {
    const cur = q[qh++];
    const a = (cur / sizeB) | 0, b = cur - a * sizeB;
    const d = t[cur] + 1;
    const aBase = a * movesPerState, bBase = b * movesPerState;
    for (let m = 0; m < movesPerState; m++) {
      const nidx = tabA[aBase + m] * sizeB + tabB[bBase + m];
      if (t[nidx] === 255) { t[nidx] = d; q[qt++] = nidx; }
    }
  }
  return t;
}
const pruneTS = prunePair(2187, 495, twistMove, sliceMove, 18, SLICE_GOAL);
const pruneFS = prunePair(2048, 495, flipMove, sliceMove, 18, SLICE_GOAL);
const pruneCP = prunePair(40320, 24, cpMove, spMove, 10, 0);
const pruneEP = prunePair(40320, 24, epMove, spMove, 10, 0);

// ---------------------------------------------------------------------------
// Search.
// ---------------------------------------------------------------------------
const OPP = [3, 4, 5, 0, 1, 2];
const FACE = m => (m / 3) | 0;
const BUDGET_EX = { budget: true };
let nodes = 0, nodeBudget = 0;
let bestPath = null, bestLen = 99;
let rootState = null;
const path1 = [], path2 = [];
let order1 = ALL, order2 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9];
function setOrders(r) {
  const faces = [0, 1, 2, 3, 4, 5].map(i => (i + r) % 6);
  order1 = [];
  for (const f of faces) for (let p = 0; p < 3; p++) order1.push(f * 3 + p);
  order2 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].slice().sort((a, b) => faces.indexOf(FACE(P2[a])) - faces.indexOf(FACE(P2[b])));
}

function dfs2(cp, ep, sp, depth, lastFace) {
  if (cp === 0 && ep === 0 && sp === 0) {
    bestPath = path1.concat(path2);
    bestLen = bestPath.length;
    return true;
  }
  if (depth === 0) return false;
  const h = Math.max(pruneCP[cp * 24 + sp], pruneEP[ep * 24 + sp]);
  if (h > depth) return false;
  for (let k = 0; k < 10; k++) {
    const i = order2[k];
    const m = P2[i], f = FACE(m);
    if (f === lastFace) continue;
    if (lastFace >= 0 && f === OPP[lastFace] && f < lastFace) continue;
    if (++nodes > nodeBudget) throw BUDGET_EX;
    path2.push(m);
    if (dfs2(cpMove[cp * 10 + i], epMove[ep * 10 + i], spMove[sp * 10 + i], depth - 1, f)) return true;
    path2.pop();
  }
  return false;
}

let maxP2 = 24;
function tryPhase2() {
  let st = rootState;
  for (const m of path1) st = applyMove(st, m);
  const cp = permCoord(st.cp), ep = epCoord(st.ep), sp = spCoord(st.ep);
  const lb2 = Math.max(pruneCP[cp * 24 + sp], pruneEP[ep * 24 + sp]);
  const cap = Math.min(bestLen - 1 - path1.length, maxP2);
  if (lb2 > cap) return;
  path2.length = 0;
  const lastFace = path1.length ? FACE(path1[path1.length - 1]) : -1;
  for (let d2 = lb2; d2 <= cap; d2++) {
    if (dfs2(cp, ep, sp, d2, lastFace)) return;
  }
}

function dfs1(tw, fl, sl, depth, lastFace) {
  if (tw === 0 && fl === 0 && sl === SLICE_GOAL) { tryPhase2(); return; }
  if (depth === 0) return;
  const h = Math.max(pruneTS[tw * 495 + sl], pruneFS[fl * 495 + sl]);
  if (h > depth) return;
  for (let k = 0; k < 18; k++) {
    const m = order1[k];
    const f = FACE(m);
    if (f === lastFace) continue;
    if (lastFace >= 0 && f === OPP[lastFace] && f < lastFace) continue;
    if (++nodes > nodeBudget) throw BUDGET_EX;
    path1.push(m);
    dfs1(twistMove[tw * 18 + m], flipMove[fl * 18 + m], sliceMove[sl * 18 + m], depth - 1, f);
    path1.pop();
  }
}

function solveState(st, budget) {
  rootState = st;
  nodes = 0; nodeBudget = budget;
  bestPath = null; bestLen = 99;
  const tw = twistCoord(st.co), fl = flipCoord(st.eo), sl = sliceCoord(st.ep);
  const lb = Math.max(pruneTS[tw * 495 + sl], pruneFS[fl * 495 + sl]);
  try {
    let round = 0;
    while (true) {
      setOrders(round);
      const maxD1 = 12 + (round % 7); // cycle 12..18: deeper phase 1 sometimes pays
      for (let d1 = lb; d1 <= maxD1; d1++) {
        path1.length = 0;
        dfs1(tw, fl, sl, d1, -1);
        if (bestPath && bestLen <= lb + 1) return bestPath;
      }
      if (!bestPath) { round++; if (round > 6) break; continue; }
      if (nodes > nodeBudget - 1) break;
      round++;
    }
  } catch (e) { if (e !== BUDGET_EX) throw e; }
  if (!bestPath) { // last resort: allow a longer phase 2
    try {
      maxP2 = 32;
      for (let d1 = lb; d1 <= 14; d1++) { path1.length = 0; dfs1(tw, fl, sl, d1, -1); if (bestPath) break; }
    } catch (e) { if (e !== BUDGET_EX) throw e; }
  }
  return bestPath;
}

const MOVE_NAME = [];
for (let f = 0; f < 6; f++) for (let p = 0; p < 3; p++) MOVE_NAME.push('URFDLB'[f] + (p === 0 ? '' : p === 1 ? '2' : "'"));
function invertPath(path) {
  const out = [];
  for (let i = path.length - 1; i >= 0; i--) { const m = path[i]; out.push(FACE(m) * 3 + (2 - (m % 3))); }
  return out;
}

function solveCube(facelets, budget) {
  const st = fromFacelets(facelets);
  let best = solveState(st, Math.floor(budget * 0.55));
  if (!best) { // extremely defensive: retry the plain state with full budget
    best = solveState(st, budget);
    return best;
  }
  // Also try the inverse cube with the remaining budget; its inverted
  // solution often comes out shorter.
  const usedNodes = nodes;
  const inv = solveState(inverseState(st), budget - usedNodes);
  if (inv) {
    const invBack = invertPath(inv);
    if (!best || invBack.length < best.length) best = invBack;
  }
  return best;
}

// ---------------------------------------------------------------------------
// Main: answer every instance of the set.
// ---------------------------------------------------------------------------
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const PER_CUBE_BUDGET = 14000000;
for (const id of readdirSync(I).sort()) {
  const facelets = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  const sol = solveCube(facelets, PER_CUBE_BUDGET);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), sol ? sol.map(m => MOVE_NAME[m]).join(' ') + '\n' : '\n');
}
