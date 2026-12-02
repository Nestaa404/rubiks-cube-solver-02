// Two-phase Rubik's Cube solver (Kociemba's algorithm), written from scratch.
// Phase 1 drives corner twist, edge flip and the slice-edge placement to the
// phase-2 subgroup; phase 2 solves inside that subgroup. To get short
// solutions the search enumerates phase-1 solutions of increasing length and,
// for each one, runs a bounded phase-2 IDA* that only accepts a strictly
// shorter total. The work budget is a fixed node count, never the clock, so
// two executions write identical bytes.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------- cubie model
// Corners: URF UFL ULB UBR DFR DLF DBL DRB (0..7)
// Edges:   UR UF UL UB DR DF DL DB FR FL BL BR (0..11)
// Faces:   U R F D L B (0..5). Move m = face*3 + power, power 0/1/2 = CW/half/CCW.
const CP0 = [
  [3, 0, 1, 2, 4, 5, 6, 7], [4, 1, 2, 0, 7, 5, 6, 3], [1, 5, 2, 3, 0, 4, 6, 7],
  [0, 1, 2, 3, 5, 6, 7, 4], [0, 2, 6, 3, 4, 1, 5, 7], [0, 1, 3, 7, 4, 5, 2, 6],
];
const CO0 = [
  [0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 1, 1, 0, 0, 2], [1, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 2, 0, 0, 2, 1, 0], [0, 0, 1, 2, 0, 0, 2, 1],
];
const EP0 = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0],
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11],
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7],
];
const EO0 = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];

// 18 moves as cubie permutations (quarter turn applied power+1 times).
const MCP = [], MCO = [], MEP = [], MEO = [];
for (let f = 0; f < 6; f++) {
  let cp = [0, 1, 2, 3, 4, 5, 6, 7], co = [0, 0, 0, 0, 0, 0, 0, 0];
  let ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  for (let p = 0; p < 3; p++) {
    const ncp = new Array(8), nco = new Array(8), nep = new Array(12), neo = new Array(12);
    for (let t = 0; t < 8; t++) { const s = CP0[f][t]; ncp[t] = cp[s]; nco[t] = (co[s] + CO0[f][t]) % 3; }
    for (let t = 0; t < 12; t++) { const s = EP0[f][t]; nep[t] = ep[s]; neo[t] = (eo[s] + EO0[f][t]) % 2; }
    cp = ncp; co = nco; ep = nep; eo = neo;
    MCP.push(cp.slice()); MCO.push(co.slice()); MEP.push(ep.slice()); MEO.push(eo.slice());
  }
}
function applyMove(c, m) {
  const mp = MCP[m], mo = MCO[m], me = MEP[m], mf = MEO[m];
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let t = 0; t < 8; t++) { const s = mp[t]; cp[t] = c.cp[s]; co[t] = (c.co[s] + mo[t]) % 3; }
  for (let t = 0; t < 12; t++) { const s = me[t]; ep[t] = c.ep[s]; eo[t] = (c.eo[s] + mf[t]) % 2; }
  return { cp, co, ep, eo };
}

// ------------------------------------------------------------ facelet parsing
const FACES = 'URFDLB';
const fi = (fc, n) => 9 * FACES.indexOf(fc) + n - 1;
const CORNER_F = [
  [fi('U', 9), fi('R', 1), fi('F', 3)], [fi('U', 7), fi('F', 1), fi('L', 3)],
  [fi('U', 1), fi('L', 1), fi('B', 3)], [fi('U', 3), fi('B', 1), fi('R', 3)],
  [fi('D', 3), fi('F', 9), fi('R', 7)], [fi('D', 1), fi('L', 9), fi('F', 7)],
  [fi('D', 7), fi('B', 9), fi('L', 7)], [fi('D', 9), fi('R', 9), fi('B', 7)],
];
const EDGE_F = [
  [fi('U', 6), fi('R', 2)], [fi('U', 8), fi('F', 2)], [fi('U', 4), fi('L', 2)], [fi('U', 2), fi('B', 2)],
  [fi('D', 6), fi('R', 8)], [fi('D', 2), fi('F', 8)], [fi('D', 4), fi('L', 8)], [fi('D', 8), fi('B', 8)],
  [fi('F', 6), fi('R', 4)], [fi('F', 4), fi('L', 6)], [fi('B', 6), fi('L', 4)], [fi('B', 4), fi('R', 6)],
];
const CORNER_C = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_C = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];
function parseCube(s) {
  s = s.trim();
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) {
    let o = 0;
    while (o < 3 && s[CORNER_F[i][o]] !== 'U' && s[CORNER_F[i][o]] !== 'D') o++;
    const a = s[CORNER_F[i][o]], b = s[CORNER_F[i][(o + 1) % 3]], d = s[CORNER_F[i][(o + 2) % 3]];
    cp[i] = CORNER_C.findIndex((cc) => cc[0] === a && cc[1] === b && cc[2] === d);
    co[i] = o;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_F[i][0]], b = s[EDGE_F[i][1]];
    let j = EDGE_C.findIndex((ec) => ec[0] === a && ec[1] === b);
    if (j >= 0) { ep[i] = j; eo[i] = 0; }
    else { ep[i] = EDGE_C.findIndex((ec) => ec[0] === b && ec[1] === a); eo[i] = 1; }
  }
  return { cp, co, ep, eo };
}

// ---------------------------------------------------------------- coordinates
const Cnk = [];
for (let n = 0; n <= 12; n++) { Cnk.push([1]); for (let k = 1; k <= n; k++) Cnk[n].push((Cnk[n - 1][k - 1] || 0) + (Cnk[n - 1][k] || 0)); }
const comb = (n, k) => (k < 0 || k > n ? 0 : Cnk[n][k]);

function twistOf(co) { let t = 0; for (let i = 6; i >= 0; i--) t = t * 3 + co[i]; return t; }
function flipOf(eo) { let t = 0; for (let i = 10; i >= 0; i--) t = t * 2 + eo[i]; return t; }
function sliceOf(ep) {
  let r = 0, k = 0;
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) { k++; r += comb(i, k); }
  return r;
}
const SLICE_GOAL = sliceOf([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]);
function permRank(p) {
  let r = 0;
  for (let i = 0; i < p.length; i++) {
    let c = 0;
    for (let j = i + 1; j < p.length; j++) if (p[j] < p[i]) c++;
    r = r * (p.length - i) + c;
  }
  return r;
}
function permUnrank(rank, n) {
  const avail = []; for (let i = 0; i < n; i++) avail.push(i);
  const p = new Array(n);
  const fact = [1]; for (let i = 1; i <= n; i++) fact.push(fact[i - 1] * i);
  for (let i = 0; i < n; i++) {
    const f = fact[n - 1 - i];
    const idx = Math.floor(rank / f); rank %= f;
    p[i] = avail.splice(idx, 1)[0];
  }
  return p;
}
const cpermOf = (cp) => permRank(cp);
const epermOf = (ep) => permRank(ep.slice(0, 8));
const spermOf = (ep) => permRank(ep.slice(8, 12).map((x) => x - 8));

// --------------------------------------------------------------- move tables
const NTW = 2187, NFL = 2048, NSL = 495, NCP = 40320, NEP = 40320, NSP = 24;
const twistMove = new Int32Array(NTW * 18);
const flipMove = new Int32Array(NFL * 18);
const sliceMove = new Int32Array(NSL * 18);
const P2 = [0, 1, 2, 9, 10, 11, 4, 7, 13, 16]; // U U2 U' D D2 D' R2 F2 L2 B2
const P2F = P2.map((m) => (m / 3) | 0);
const cpermMove = new Int32Array(NCP * 10);
const epermMove = new Int32Array(NEP * 10);
const spermMove = new Int32Array(NSP * 10);
const cpermMove18 = new Int32Array(NCP * 18);
// Slice-edge coordinate: positions of the 4 slice edges (495) x their
// permutation among those positions (24) = 11880, defined for any cube.
const NSE = NSL * NSP;
const seMove = new Int32Array(NSE * 18);
function seOf(ep) {
  const pos = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) pos.push(i);
  let r = 0;
  for (let k = 0; k < 4; k++) r += comb(pos[k], k + 1);
  return r * 24 + permRank(pos.map((p) => ep[p] - 8));
}

(function buildMoveTables() {
  const solved = () => ({ cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] });
  for (let t = 0; t < NTW; t++) {
    const c = solved(); let x = t, sum = 0;
    for (let i = 0; i < 7; i++) { c.co[i] = x % 3; sum += c.co[i]; x = (x / 3) | 0; }
    c.co[7] = (3 - (sum % 3)) % 3;
    for (let m = 0; m < 18; m++) twistMove[t * 18 + m] = twistOf(applyMove(c, m).co);
  }
  for (let t = 0; t < NFL; t++) {
    const c = solved(); let x = t, sum = 0;
    for (let i = 0; i < 11; i++) { c.eo[i] = x % 2; sum += c.eo[i]; x = (x / 2) | 0; }
    c.eo[11] = sum % 2;
    for (let m = 0; m < 18; m++) flipMove[t * 18 + m] = flipOf(applyMove(c, m).eo);
  }
  for (let sIdx = 0; sIdx < NSL; sIdx++) {
    // representative: slice edges at the positions of this combination
    let r = sIdx; const pos = [];
    for (let k = 4; k >= 1; k--) { let i = k - 1; while (comb(i + 1, k) <= r) i++; pos.unshift(i); r -= comb(i, k); }
    const c = solved();
    const rest = [0, 1, 2, 3, 4, 5, 6, 7];
    for (let i = 0; i < 12; i++) c.ep[i] = pos.includes(i) ? 8 + pos.indexOf(i) : rest.shift();
    for (let m = 0; m < 18; m++) sliceMove[sIdx * 18 + m] = sliceOf(applyMove(c, m).ep);
  }
  for (let r = 0; r < NCP; r++) {
    const c = solved(); c.cp = permUnrank(r, 8);
    for (let k = 0; k < 10; k++) cpermMove[r * 10 + k] = cpermOf(applyMove(c, P2[k]).cp);
    for (let m = 0; m < 18; m++) cpermMove18[r * 18 + m] = cpermOf(applyMove(c, m).cp);
  }
  for (let r = 0; r < NSE; r++) {
    const c = solved();
    const combRank = (r / 24) | 0, perm = permUnrank(r % 24, 4);
    let x = combRank; const pos = [];
    for (let k = 4; k >= 1; k--) { let i = k - 1; while (comb(i + 1, k) <= x) i++; pos.unshift(i); x -= comb(i, k); }
    const rest = [0, 1, 2, 3, 4, 5, 6, 7];
    for (let i = 0; i < 12; i++) c.ep[i] = pos.includes(i) ? 8 + perm[pos.indexOf(i)] : rest.shift();
    for (let m = 0; m < 18; m++) seMove[r * 18 + m] = seOf(applyMove(c, m).ep);
  }
  for (let r = 0; r < NEP; r++) {
    const c = solved(); const p = permUnrank(r, 8);
    for (let i = 0; i < 8; i++) c.ep[i] = p[i];
    for (let k = 0; k < 10; k++) epermMove[r * 10 + k] = epermOf(applyMove(c, P2[k]).ep);
  }
  for (let r = 0; r < NSP; r++) {
    const c = solved(); const p = permUnrank(r, 4);
    for (let i = 0; i < 4; i++) c.ep[8 + i] = 8 + p[i];
    for (let k = 0; k < 10; k++) spermMove[r * 10 + k] = spermOf(applyMove(c, P2[k]).ep);
  }
})();

// ------------------------------------------------------------ pruning tables
// BFS distances on a pair of coordinates. With cap >= 0 the search stops at
// that depth and unreached states keep the value cap: still a valid lower
// bound (their true distance is larger), at a fraction of the build cost.
function bfs(nA, nB, moveA, moveB, nMoves, goalA, goalB, cap = -1) {
  const dist = new Int8Array(nA * nB).fill(-1);
  const queue = new Int32Array(nA * nB);
  let head = 0, tail = 0;
  dist[goalA * nB + goalB] = 0; queue[tail++] = (goalA << 16) | goalB;
  while (head < tail) {
    const cur = queue[head++];
    const a = cur >> 16, b = cur & 65535;
    const d = dist[a * nB + b] + 1;
    if (cap >= 0 && d > cap) continue;
    const ab = a * nMoves, bb = b * nMoves;
    for (let m = 0; m < nMoves; m++) {
      const na = moveA[ab + m], nb = moveB[bb + m];
      const idx = na * nB + nb;
      if (dist[idx] < 0) { dist[idx] = d; queue[tail++] = (na << 16) | nb; }
    }
  }
  if (cap >= 0) for (let i = 0; i < dist.length; i++) if (dist[i] < 0) dist[i] = cap;
  return dist;
}
function bfs1(n, move, goal) {
  const dist = new Int8Array(n).fill(-1);
  const queue = new Int32Array(n);
  let head = 0, tail = 0;
  dist[goal] = 0; queue[tail++] = goal;
  while (head < tail) {
    const cur = queue[head++];
    const d = dist[cur] + 1, base = cur * 18;
    for (let m = 0; m < 18; m++) {
      const nx = move[base + m];
      if (dist[nx] < 0) { dist[nx] = d; queue[tail++] = nx; }
    }
  }
  return dist;
}
const cornerDist = bfs1(NCP, cpermMove18, 0);
const seDist = bfs1(NSE, seMove, seOf([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]));
const twistSlice = bfs(NTW, NSL, twistMove, sliceMove, 18, 0, SLICE_GOAL);
const flipSlice = bfs(NFL, NSL, flipMove, sliceMove, 18, 0, SLICE_GOAL);
const twistFlip = bfs(NTW, NFL, twistMove, flipMove, 18, 0, 0);
// Exact phase-1 distances for joint (twist, flip, slice) states within 7
// moves of the subgroup, stored as sorted lists per (twist, slice) pair
// behind a direct-mapped cache. Used as a frame-entry prune: a subtree
// whose root cannot reach the subgroup within the remaining depth dies
// before any child is generated.
const H8_DEPTH = 7;
const h8Start = new Int32Array(2187 * 495 + 1);
let h8Entries = null;
const H8C_MASK = (1 << 17) - 1;
const h8cKeys = new Uint32Array(1 << 17);
const h8cDist = new Int8Array(1 << 17);
function h8Lookup(tw, fl, sl) {
  const key = (tw * 2048 + fl) * 495 + sl + 1;
  const ci = (Math.imul(tw, 0x9e3779b1) ^ Math.imul(fl, 0x85ebca6b) ^ Math.imul(sl, 0x27d4eb2f)) & H8C_MASK;
  if (h8cKeys[ci] === key) return h8cDist[ci];
  const idx = tw * 495 + sl;
  let lo = h8Start[idx], hi = h8Start[idx + 1];
  let d = H8_DEPTH;
  while (lo < hi) {
    const mid = (lo + hi) >> 1;
    const f = h8Entries[mid] >> 3;
    if (f < fl) lo = mid + 1;
    else if (f > fl) hi = mid;
    else { d = h8Entries[mid] & 7; break; }
  }
  h8cKeys[ci] = key; h8cDist[ci] = d;
  return d;
}
(function buildH8() {
  const BITS = 24, MASK = (1 << BITS) - 1;
  const keys = new Uint32Array(1 << BITS);
  const dists = new Int8Array(1 << BITS);
  const hash = (tw, fl, sl) => (Math.imul(tw, 0x9e3779b1) ^ Math.imul(fl, 0x85ebca6b) ^ Math.imul(sl, 0x27d4eb2f)) & MASK;
  const insert = (tw, fl, sl, d) => {
    const key = (tw * 2048 + fl) * 495 + sl + 1;
    let i = hash(tw, fl, sl);
    for (let p = 0; p < 1024; p++) {
      if (keys[i] === 0) { keys[i] = key; dists[i] = d; return true; }
      if (keys[i] === key) return false;
      i = (i + 1) & MASK;
    }
    return false;
  };
  insert(0, 0, SLICE_GOAL, 0);
  let frontier = new Float64Array(1024);
  frontier[0] = SLICE_GOAL;
  let fCount = 1, total = 1;
  for (let d = 0; d < H8_DEPTH; d++) {
    const next = new Float64Array(Math.max(1024, fCount * 12));
    let nCount = 0;
    for (let q = 0; q < fCount; q++) {
      const packed = frontier[q];
      const sl = packed % 495;
      const fl = Math.floor(packed / 495) % 2048;
      const tw = Math.floor(packed / 1013760);
      const tb = tw * 18, fb = fl * 18, sb = sl * 18;
      for (let m = 0; m < 18; m++) {
        const ntw = twistMove[tb + m], nfl = flipMove[fb + m], nsl = sliceMove[sb + m];
        if (insert(ntw, nfl, nsl, d + 1)) { next[nCount++] = (ntw * 2048 + nfl) * 495 + nsl; total++; }
      }
    }
    frontier = next;
    fCount = nCount;
  }
  const packed = new Float64Array(total);
  let w = 0;
  for (let i = 0; i < keys.length; i++) {
    if (keys[i] === 0) continue;
    const k = keys[i] - 1;
    const sl = k % 495;
    const fl = Math.floor(k / 495) % 2048;
    const tw = Math.floor(k / 1013760);
    packed[w++] = ((tw * 495 + sl) * 2048 + fl) * 8 + dists[i];
  }
  packed.sort();
  h8Entries = new Int32Array(total);
  for (let i = 0; i < total; i++) {
    const v = packed[i];
    const pair = Math.floor(v / 16384);
    h8Start[pair + 1]++;
    h8Entries[i] = Math.floor(v / 8) % 2048 * 8 + (v % 8);
  }
  for (let i = 0; i < 2187 * 495; i++) h8Start[i + 1] += h8Start[i];
})();

const cpSlice = bfs(NCP, NSP, cpermMove, spermMove, 10, 0, 0);
const epSlice = bfs(NEP, NSP, epermMove, spermMove, 10, 0, 0);
// Cheapest phase-2 corner bound over slice permutations: a fast endpoint
// filter that needs only the corner-permutation coordinate.
const cpSliceMin = new Int8Array(NCP);
for (let c = 0; c < NCP; c++) {
  let m = 127;
  for (let s = 0; s < NSP; s++) if (cpSlice[c * NSP + s] < m) m = cpSlice[c * NSP + s];
  cpSliceMin[c] = m;
}
const OPP = [3, 4, 5, 0, 1, 2];
const MF = []; for (let m = 0; m < 18; m++) MF.push((m / 3) | 0);
// Moves allowed after each previous face (same-face and commuting-pair rules).
const ALLOWED = [];
for (let pf = -1; pf < 6; pf++) {
  const list = [];
  for (let m = 0; m < 18; m++) {
    const f = MF[m];
    if (f === pf) continue;
    if (pf >= 0 && f === OPP[pf] && f < pf) continue;
    list.push(m);
  }
  ALLOWED.push(list);
}

// Exact phase-2 distances for every state within 8 moves of solved, in an
// open-addressing hash table keyed by (cperm, eperm, sperm). Phase-2 search
// then only walks down to this table, which makes it fast and exact.
const P2T_BITS = 24, P2T_MASK = (1 << P2T_BITS) - 1, P2T_DEPTH = 8;
const p2Keys = new Float64Array(1 << P2T_BITS);
const p2Dist = new Int8Array(1 << P2T_BITS);
const p2Hash = (cp, ep, sp) => (Math.imul(cp, 0x9e3779b1) ^ Math.imul(ep, 0x85ebca6b) ^ Math.imul(sp, 0x27d4eb2f)) & P2T_MASK;
function p2Lookup(cp, ep, sp) {
  const key = (cp * 40320 + ep) * 24 + sp + 1;
  let i = p2Hash(cp, ep, sp);
  while (p2Keys[i] !== 0) {
    if (p2Keys[i] === key) return p2Dist[i];
    i = (i + 1) & P2T_MASK;
  }
  return -1;
}
(function buildP2Table() {
  const keyOf = (cp, ep, sp) => (cp * 40320 + ep) * 24 + sp + 1;
  const queue = new Float64Array(8000000);
  let head = 0, tail = 0;
  const insert = (cp, ep, sp, d) => {
    const key = keyOf(cp, ep, sp);
    let i = p2Hash(cp, ep, sp);
    while (p2Keys[i] !== 0) {
      if (p2Keys[i] === key) return false;
      i = (i + 1) & P2T_MASK;
    }
    p2Keys[i] = key; p2Dist[i] = d;
    return true;
  };
  insert(0, 0, 0, 0);
  queue[tail++] = 0;
  while (head < tail) {
    const packed = queue[head++];
    const sp = packed % 24;
    const ep = Math.floor(packed / 24) % 40320;
    const cp = Math.floor(packed / 967680);
    const d = p2Lookup(cp, ep, sp);
    if (d >= P2T_DEPTH) continue;
    const cb = cp * 10, eb = ep * 10, sb = sp * 10;
    for (let k = 0; k < 10; k++) {
      const nc = cpermMove[cb + k], ne = epermMove[eb + k], ns = spermMove[sb + k];
      if (insert(nc, ne, ns, d + 1)) queue[tail++] = (nc * 40320 + ne) * 24 + ns;
    }
  }
})();

// -------------------------------------------------------------------- search
const BUDGET = 30000000; // nodes per cube, deterministic work budget

function makeSolver(cube) {
  const tw0 = twistOf(cube.co), fl0 = flipOf(cube.eo), sl0 = sliceOf(cube.ep);
  const cp0 = cpermOf(cube.cp), se0 = seOf(cube.ep);
  const h2 = (cp, ep, sp) => Math.max(cpSlice[cp * NSP + sp], epSlice[ep * NSP + sp]);

  let nodes = 0;
  let best = Infinity, bestMoves = null;
  let done = false;
  const p1 = new Array(32), p2 = new Array(32);
  const ord = []; for (let i = 0; i < 24; i++) ord.push(new Int32Array(10));

  // Exact phase-2 solve: DFS pruned by h2 down to the meet-in-the-middle
  // table, which gives the exact remaining distance. Returns the optimal
  // phase-2 length <= maxLen (solution in p2[0..len)), or -1.
  function phase2(cp, ep, sp, maxLen, cap) {
    const h0 = h2(cp, ep, sp);
    if (h0 > maxLen) return -1;
    let capped = false;
    let bestLen = Infinity;
    const bestPath = new Array(24);
    function dfs(g, c, e, s, h, prevFace) {
      nodes++;
      if (nodes > cap) { capped = true; return; }
      if (g + h >= bestLen || g + h > maxLen) return;
      const td = p2Lookup(c, e, s);
      if (td >= 0) {
        if (g + td < bestLen) {
          bestLen = g + td;
          for (let i = 0; i < g; i++) bestPath[i] = p2[i];
          let cc = c, ee = e, ss = s, dd = td, gg = g;
          while (dd > 0) {
            const cb = cc * 10, eb = ee * 10, sb = ss * 10;
            for (let k = 0; k < 10; k++) {
              const nc = cpermMove[cb + k], ne = epermMove[eb + k], ns = spermMove[sb + k];
              if (p2Lookup(nc, ne, ns) === dd - 1) {
                bestPath[gg++] = P2[k]; cc = nc; ee = ne; ss = ns; dd--; break;
              }
            }
          }
        }
        return;
      }
      if (g >= maxLen) return;
      const o = ord[g];
      let n = 0;
      const cb = c * 10, eb = e * 10, sb = s * 10;
      for (let k = 0; k < 10; k++) {
        const f = P2F[k];
        if (f === prevFace) continue;
        if (prevFace >= 0 && f === OPP[prevFace] && f < prevFace) continue;
        const nh = h2(cpermMove[cb + k], epermMove[eb + k], spermMove[sb + k]);
        if (g + 1 + nh > maxLen || g + 1 + nh >= bestLen) continue;
        let j = n++;
        while (j > 0 && o[j - 1] % 100 > nh) { o[j] = o[j - 1]; j--; }
        o[j] = k * 100 + nh;
      }
      for (let i = 0; i < n; i++) {
        const k = (o[i] / 100) | 0;
        p2[g] = P2[k];
        dfs(g + 1, cpermMove[cb + k], epermMove[eb + k], spermMove[sb + k], o[i] % 100, P2F[k]);
        if (capped) return;
      }
    }
    dfs(0, cp, ep, sp, h0, -1);
    if (bestLen === Infinity) return -1;
    for (let i = 0; i < bestLen; i++) p2[i] = bestPath[i];
    return bestLen;
  }

  const scp = new Int32Array(8), sco = new Int32Array(8), sep = new Int32Array(12), seo = new Int32Array(12);
  const tcp = new Int32Array(8), tco = new Int32Array(8), tep = new Int32Array(12), teo = new Int32Array(12);
  // Phase-1 enumeration over typed-array stack frames, by increasing
  // phase-1 length. Subgroup states are collected in batches and solved
  // exactly in order of their lower-bound total, so `best` tightens early
  // and the pruning with it.
  const MAXD = 24;
  const stTw = new Int32Array(MAXD), stFl = new Int32Array(MAXD), stSl = new Int32Array(MAXD);
  const stCp = new Int32Array(MAXD), stSe = new Int32Array(MAXD), stPf = new Int32Array(MAXD);
  const stNext = new Int32Array(MAXD), stCount = new Int32Array(MAXD);
  const ord1 = []; for (let i = 0; i < MAXD; i++) ord1.push(new Int32Array(18));
  let sp = 0;
  let curD1 = -1;
  let pool = [];
  // Stored subgroup states (est <= 17) for cheap re-evaluation at tighter
  // hunt bounds without re-enumerating shallow phase-1 depths.
  const STORE_CAP = 120000;
  const stG = new Int8Array(STORE_CAP), stSp = new Int8Array(STORE_CAP), stEst = new Int8Array(STORE_CAP);
  const stCpS = new Int32Array(STORE_CAP), stEpS = new Int32Array(STORE_CAP);
  const stM0 = new Uint32Array(STORE_CAP), stM1 = new Uint32Array(STORE_CAP), stM2 = new Uint32Array(STORE_CAP);
  let storeCount = 0;
  function storeEndpoint(g, ecp, eep, esp, est) {
    if (storeCount >= STORE_CAP || est > 17) return;
    const i = storeCount++;
    stG[i] = g; stCpS[i] = ecp; stEpS[i] = eep; stSp[i] = esp; stEst[i] = est;
    let w0 = 0, w1 = 0, w2 = 0;
    for (let k = 0; k < g; k++) {
      if (k < 6) w0 |= p1[k] << (5 * k);
      else if (k < 12) w1 |= p1[k] << (5 * (k - 6));
      else w2 |= p1[k] << (5 * (k - 12));
    }
    stM0[i] = w0; stM1[i] = w1; stM2[i] = w2;
  }
  function unpackMoves(i) {
    const g = stG[i];
    const moves = new Array(g);
    for (let k = 0; k < g; k++) {
      moves[k] = k < 6 ? (stM0[i] >> (5 * k)) & 31 : k < 12 ? (stM1[i] >> (5 * (k - 6))) & 31 : (stM2[i] >> (5 * (k - 12))) & 31;
    }
    return moves;
  }
  function reevalStore(T, limit) {
    const idx = [];
    for (let i = 0; i < storeCount; i++) if (stEst[i] <= T && stEst[i] < best) idx.push(i);
    idx.sort((a, b) => stEst[a] - stEst[b]);
    for (const i of idx) {
      if (nodes >= limit) return;
      if (stEst[i] >= best) continue;
      const len = phase2(stCpS[i], stEpS[i], stSp[i], T - stG[i], Math.min(limit, nodes + 800000));
      if (len >= 0 && stG[i] + len < best) {
        best = stG[i] + len;
        bestMoves = unpackMoves(i).concat(p2.slice(0, len));
      }
    }
  }

  function runPool(limit) {
    pool.sort((a, b) => a.est - b.est);
    let i = 0;
    for (; i < pool.length; i++) {
      if (nodes >= limit) break;
      const e = pool[i];
      if (e.est >= best) continue;
      const bound = stage === 1 ? huntT : (best === Infinity ? 24 : best - 1);
      const maxLen = bound - e.g;
      const len = phase2(e.cp, e.ep, e.sp, maxLen, Math.min(limit, nodes + 800000));
      if (len >= 0 && e.g + len < best) {
        best = e.g + len;
        bestMoves = e.moves.concat(p2.slice(0, len));
      }
    }
    pool = pool.slice(i);
  }

  function collectEndpoint(g) {
    scp.set(cube.cp); sco.set(cube.co); sep.set(cube.ep); seo.set(cube.eo);
    for (let i = 0; i < g; i++) {
      const m = p1[i], mp = MCP[m], mo = MCO[m], me = MEP[m], mf = MEO[m];
      for (let t = 0; t < 8; t++) { const s = mp[t]; tcp[t] = scp[s]; tco[t] = (sco[s] + mo[t]) % 3; }
      for (let t = 0; t < 12; t++) { const s = me[t]; tep[t] = sep[s]; teo[t] = (seo[s] + mf[t]) % 2; }
      scp.set(tcp); sco.set(tco); sep.set(tep); seo.set(teo);
    }
    const ecp = cpermOf(scp);
    let eep = 0;
    for (let i = 0; i < 8; i++) { let c = 0; for (let j = i + 1; j < 8; j++) if (sep[j] < sep[i]) c++; eep = eep * (8 - i) + c; }
    let esp = 0;
    for (let i = 8; i < 12; i++) { let c = 0; for (let j = i + 1; j < 12; j++) if (sep[j] < sep[i]) c++; esp = esp * (12 - i) + c; }
    const est = g + h2(ecp, eep, esp);
    storeEndpoint(g, ecp, eep, esp, est);
    if (est < best) pool.push({ g, moves: p1.slice(0, g), cp: ecp, ep: eep, sp: esp, est });
  }

  function startEnum(d1) {
    curD1 = d1;
    stTw[0] = tw0; stFl[0] = fl0; stSl[0] = sl0; stCp[0] = cp0; stSe[0] = se0; stPf[0] = -1;
    stNext[0] = -1;
    sp = 1;
  }

  function enumStep(limit) {
    while (sp > 0) {
      if (nodes >= limit) return 'paused';
      const g = sp - 1;
      if (stNext[g] === -1) {
        nodes++;
        if (g === curD1) {
          sp--;
          if (stTw[g] === 0 && stFl[g] === 0 && stSl[g] === SLICE_GOAL && g + cpSliceMin[stCp[g]] < best) {
            collectEndpoint(g);
            if (pool.length >= 512) runPool(limit);
          }
          continue;
        }
        const bound = stage === 1 ? huntT : (stage === 0 ? 24 : best - 1);
        const tw = stTw[g], fl = stFl[g], sl = stSl[g], cp = stCp[g], se = stSe[g], pf = stPf[g];
        const tb = tw * 18, fb = fl * 18, sb = sl * 18, cb = cp * 18, eb = se * 18;
        const o = ord1[g];
        let n = 0;
        const allowed = ALLOWED[pf + 1];
        for (let ai = 0; ai < allowed.length; ai++) {
          const m = allowed[ai];
          const ntw = twistMove[tb + m], nfl = flipMove[fb + m], nsl = sliceMove[sb + m];
          const hh = Math.max(twistSlice[ntw * NSL + nsl], flipSlice[nfl * NSL + nsl], twistFlip[ntw * NFL + nfl]);
          if (g + 1 + hh > curD1) continue;
          const ncp = cpermMove18[cb + m], nse = seMove[eb + m];
          const v = Math.max(hh, cornerDist[ncp], seDist[nse]);
          if (g + 1 + v > bound) continue;
          let j = n++;
          while (j > 0 && o[j - 1] % 100 > v) { o[j] = o[j - 1]; j--; }
          o[j] = m * 100 + v;
        }
        stCount[g] = n;
        stNext[g] = 0;
        if (n === 0) { sp--; continue; }
      }
      if (stNext[g] < stCount[g]) {
        const m = (ord1[g][stNext[g]++] / 100) | 0;
        p1[g] = m;
        const ng = g + 1;
        stTw[ng] = twistMove[stTw[g] * 18 + m];
        stFl[ng] = flipMove[stFl[g] * 18 + m];
        stSl[ng] = sliceMove[stSl[g] * 18 + m];
        stCp[ng] = cpermMove18[stCp[g] * 18 + m];
        stSe[ng] = seMove[stSe[g] * 18 + m];
        stPf[ng] = MF[m];
        stNext[ng] = -1;
        sp++;
      } else {
        sp--;
        if (sp === 0 && pool.length) runPool(limit);
      }
    }
    return 'done';
  }

  const dStart = Math.max(twistSlice[tw0 * NSL + sl0], flipSlice[fl0 * NSL + sl0], twistFlip[tw0 * NFL + fl0]);
  let enumD1 = dStart;
  let enumActive = false;
  let stage = 0; // 0: first solution, 1: hunts, 2: open improvement
  let bestAtPassStart = Infinity;
  let huntIdx = 0, huntT = 0, huntStartNodes = 0;
  const HUNTS = [15, 16, 17, 18];
  const HUNT_CAPS = [20000000, 20000000, 20000000, 20000000];
  const HUNT_D1MAX = [15, 16, 17, 18];
  const HUNT_D1MIN = [0, 0, 0, 0];

  function step(limit) {
    while (!done && nodes < limit) {
      if (stage === 0) {
        if (!enumActive) {
          if (enumD1 > 14) { stage = 2; enumD1 = dStart; continue; }
          startEnum(enumD1); enumActive = true;
        }
        const r = enumStep(limit);
        if (r === 'paused') return;
        enumActive = false;
        if (bestMoves !== null) { stage = 2; enumD1 = dStart; }
        else enumD1++;
      } else if (stage === 1) {
        if (huntIdx >= HUNTS.length) { stage = 2; enumD1 = dStart; continue; }
        huntT = HUNTS[huntIdx];
        if (huntT >= best) { huntIdx++; huntStartNodes = nodes; enumD1 = dStart; continue; }
        if (nodes - huntStartNodes > HUNT_CAPS[huntIdx]) { huntIdx++; huntStartNodes = nodes; enumD1 = dStart; enumActive = false; continue; }
        if (!enumActive) {
          if (enumD1 === dStart && huntIdx > 0) reevalStore(huntT, Math.min(limit, huntStartNodes + HUNT_CAPS[huntIdx]));
          if (enumD1 < HUNT_D1MIN[huntIdx]) enumD1 = HUNT_D1MIN[huntIdx];
          if (enumD1 > HUNT_D1MAX[huntIdx]) { huntIdx++; huntStartNodes = nodes; enumD1 = dStart; continue; }
          startEnum(enumD1); enumActive = true;
        }
        const r = enumStep(Math.min(limit, huntStartNodes + HUNT_CAPS[huntIdx]));
        if (r === 'paused') {
          if (nodes >= limit) return;
          huntIdx++; huntStartNodes = nodes; enumD1 = dStart; enumActive = false;
          continue;
        }
        enumActive = false;
        enumD1++;
      } else {
        if (!enumActive) {
          if (enumD1 >= best || enumD1 > 16) {
            if (bestAtPassStart > best) { bestAtPassStart = best; enumD1 = dStart; }
            else { done = true; break; }
          }
          startEnum(enumD1); enumActive = true;
        }
        const r = enumStep(limit);
        if (r === 'paused') return;
        enumActive = false;
        enumD1++;
      }
    }
  }

  return {
    step,
    get nodes() { return nodes; },
    get best() { return best; },
    get bestMoves() { return bestMoves; },
    get done() { return done; },
  };
}

// ---------------------------------------------------------------------- main
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(I).filter((id) => { try { return readFileSync(join(I, id, 'cube.txt'), 'utf8').length >= 54; } catch { return false; } }).sort();
const solvers = ids.map((id) => makeSolver(parseCube(readFileSync(join(I, id, 'cube.txt'), 'utf8'))));
// Deterministic work allocation under one shared node budget: a first slice
// for every cube, then further slices to the cubes whose current solution
// is longest. Budgets count search nodes, never the clock, so both
// executions of the entry write identical bytes.
const TOTAL_NODES = 55000000;
for (const s of solvers) s.step(3000000);
let used = solvers.reduce((a, s) => a + s.nodes, 0);
while (used < TOTAL_NODES) {
  let pick = null;
  for (const s of solvers) {
    if (s.done) continue;
    if (pick === null || s.best > pick.best || (s.best === pick.best && s.nodes > pick.nodes)) pick = s;
  }
  if (pick === null) break;
  const before = pick.nodes;
  pick.step(before + 3000000);
  used += pick.nodes - before;
}
for (let i = 0; i < ids.length; i++) {
  const sol = solvers[i].bestMoves;
  mkdirSync(join(O, ids[i]), { recursive: true });
  writeFileSync(join(O, ids[i], 'solution.txt'), (sol ? sol.map(moveName).join(' ') : '') + '\n');
}
