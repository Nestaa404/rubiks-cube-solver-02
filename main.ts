// Rubik's Cube solver v3: two-phase search (Kociemba's algorithm) with
// exact joint phase-1 pruning, a depth-8 Bloom frontier, exact endpoint
// evaluation through a meet-in-the-middle phase-2 table, and conjugation
// over the three cube axes plus the inverse cube (six searches per cube).
// The work budget counts search nodes, never the clock, so two executions
// write identical bytes. Written from scratch (Builder R2, 2 Dec 2026).

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';


// ------------------------------------------------------------------ cubies
// Corners URF UFL ULB UBR DFR DLF DBL DRB; edges UR UF UL UB DR DF DL DB
// FR FL BL BR; faces U R F D L B; move = face*3 + power (CW, half, CCW).
const FACE_CP = [
  [3, 0, 1, 2, 4, 5, 6, 7], [4, 1, 2, 0, 7, 5, 6, 3], [1, 5, 2, 3, 0, 4, 6, 7],
  [0, 1, 2, 3, 5, 6, 7, 4], [0, 2, 6, 3, 4, 1, 5, 7], [0, 1, 3, 7, 4, 5, 2, 6],
];
const FACE_CO = [
  [0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 1, 1, 0, 0, 2], [1, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 2, 0, 0, 2, 1, 0], [0, 0, 1, 2, 0, 0, 2, 1],
];
const FACE_EP = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0],
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11],
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7],
];
const FACE_EO = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];
const MCP = [], MCO = [], MEP = [], MEO = [];
for (let f = 0; f < 6; f++) {
  let cp = [0, 1, 2, 3, 4, 5, 6, 7], co = [0, 0, 0, 0, 0, 0, 0, 0];
  let ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  for (let p = 0; p < 3; p++) {
    const ncp = new Array(8), nco = new Array(8), nep = new Array(12), neo = new Array(12);
    for (let t = 0; t < 8; t++) { const s = FACE_CP[f][t]; ncp[t] = cp[s]; nco[t] = (co[s] + FACE_CO[f][t]) % 3; }
    for (let t = 0; t < 12; t++) { const s = FACE_EP[f][t]; nep[t] = ep[s]; neo[t] = (eo[s] + FACE_EO[f][t]) % 2; }
    cp = ncp; co = nco; ep = nep; eo = neo;
    MCP.push(cp.slice()); MCO.push(co.slice()); MEP.push(ep.slice()); MEO.push(eo.slice());
  }
}
function solvedCube() {
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
}
function applyMove(c, m) {
  const mp = MCP[m], mo = MCO[m], me = MEP[m], mf = MEO[m];
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let t = 0; t < 8; t++) { const s = mp[t]; cp[t] = c.cp[s]; co[t] = (c.co[s] + mo[t]) % 3; }
  for (let t = 0; t < 12; t++) { const s = me[t]; ep[t] = c.ep[s]; eo[t] = (c.eo[s] + mf[t]) % 2; }
  return { cp, co, ep, eo };
}

// --------------------------------------------------------------- facelets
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
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
const invMove = (m) => { const f = (m / 3) | 0, p = m % 3; return f * 3 + (p === 1 ? 1 : 2 - p); };
// The inverse cube: solving it and reversing the solution (with each move
// inverted) solves the original. Its endpoint distribution differs, so it
// is a genuinely different search.
function inverseCube(c) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[c.cp[i]] = i; co[c.cp[i]] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[c.ep[i]] = i; eo[c.ep[i]] = c.eo[i]; }
  return { cp, co, ep, eo };
}

// -------------------------------------------------------------- rotations
// Whole-cube rotations built from 3D geometry: each cubie slot has a
// position and an outward normal; a rotation maps both, which permutes
// facelets. Relabelling colours by the rotation puts the centres back,
// turning the rotation into a group conjugation R C R^-1 whose phase-2
// axis differs from the original, so solving the rotated cube explores a
// different phase-1 endpoint distribution.
const CORNER_POS = [[1, 1, 1], [-1, 1, 1], [-1, 1, -1], [1, 1, -1], [1, -1, 1], [-1, -1, 1], [-1, -1, -1], [1, -1, -1]];
const EDGE_POS = [[1, 1, 0], [0, 1, 1], [-1, 1, 0], [0, 1, -1], [1, -1, 0], [0, -1, 1], [-1, -1, 0], [0, -1, -1], [1, 0, 1], [-1, 0, 1], [-1, 0, -1], [1, 0, -1]];
const NORMAL = { U: [0, 1, 0], D: [0, -1, 0], R: [1, 0, 0], L: [-1, 0, 0], F: [0, 0, 1], B: [0, 0, -1] };
const FACE_OF_NORMAL = new Map(Object.entries(NORMAL).map(([f, n]) => [n.join(','), f]));
function buildRotation(rot) {
  const slotIndex = new Map();
  for (let i = 0; i < 8; i++) for (let k = 0; k < 3; k++) {
    slotIndex.set(CORNER_POS[i].join(',') + '|' + NORMAL[CORNER_C[i][k]].join(','), CORNER_F[i][k]);
  }
  for (let i = 0; i < 12; i++) for (let k = 0; k < 2; k++) {
    slotIndex.set(EDGE_POS[i].join(',') + '|' + NORMAL[EDGE_C[i][k]].join(','), EDGE_F[i][k]);
  }
  for (let f = 0; f < 6; f++) slotIndex.set('c|' + NORMAL[FACES[f]].join(','), 9 * f + 4);
  const perm = new Array(54);
  const place = (pos, normal, idx) => {
    const rp = rot(pos), rn = rot(normal);
    perm[idx] = slotIndex.get(rp.join(',') + '|' + rn.join(','));
  };
  for (let i = 0; i < 8; i++) for (let k = 0; k < 3; k++) place(CORNER_POS[i], NORMAL[CORNER_C[i][k]], CORNER_F[i][k]);
  for (let i = 0; i < 12; i++) for (let k = 0; k < 2; k++) place(EDGE_POS[i], NORMAL[EDGE_C[i][k]], EDGE_F[i][k]);
  for (let f = 0; f < 6; f++) {
    const rn = rot(NORMAL[FACES[f]]);
    perm[9 * f + 4] = slotIndex.get('c|' + rn.join(','));
  }
  // A move on face f' of the rotated cube equals a move on face f of the
  // original where R(normal(f)) = normal(f').
  const backFace = new Array(6);
  for (let f = 0; f < 6; f++) {
    const n = NORMAL[FACES[f]];
    for (let g = 0; g < 6; g++) {
      const rn = rot(NORMAL[FACES[g]]);
      if (rn[0] === n[0] && rn[1] === n[1] && rn[2] === n[2]) { backFace[f] = g; break; }
    }
  }
  const colorMap = new Array(6);
  for (let f = 0; f < 6; f++) {
    const rn = rot(NORMAL[FACES[f]]);
    colorMap[f] = FACES.indexOf(FACE_OF_NORMAL.get(rn.join(',')));
  }
  return { perm, backFace, colorMap };
}
const ROTATIONS = [
  buildRotation(([x, y, z]) => [x, y, z]),
  buildRotation(([x, y, z]) => [x, -z, y]),
  buildRotation(([x, y, z]) => [-y, x, z]),
];
function rotateFacelets(s, r) {
  const out = new Array(54);
  const { perm, colorMap } = ROTATIONS[r];
  for (let i = 0; i < 54; i++) out[perm[i]] = FACES[colorMap[FACES.indexOf(s[i])]];
  return out.join('');
}
function mapMoveBack(m, r) {
  const f = (m / 3) | 0, p = m % 3;
  return ROTATIONS[r].backFace[f] * 3 + p;
}

// ------------------------------------------------------------ coordinates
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
const cpermOf = (cp) => permRank(cp);
function seOf(ep) {
  const pos = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) pos.push(i);
  let r = 0;
  for (let k = 0; k < 4; k++) r += comb(pos[k], k + 1);
  return r * 24 + permRank(pos.map((p) => ep[p] - 8));
}
function packEp(ep) {
  let v = 0;
  for (let i = 11; i >= 0; i--) v = v * 16 + ep[i];
  return v;
}

// ------------------------------------------------------------------ tables
const NTW = 2187, NFL = 2048, NSL = 495, NCP = 40320, NEP = 40320, NSP = 24, NSE = NSL * NSP;
const JOINT_DEPTH = 7, P2_DEPTH = 8, JD_EFF = 8;
const twistMove = new Int32Array(NTW * 18);
const flipMove = new Int32Array(NFL * 18);
const sliceMove = new Int32Array(NSL * 18);
const P2 = [0, 1, 2, 9, 10, 11, 4, 7, 13, 16];
const P2F = P2.map((m) => (m / 3) | 0);
const cpermMove = new Int32Array(NCP * 10);
const epermMove = new Int32Array(NEP * 10);
const spermMove = new Int32Array(NSP * 10);
const cpermMove18 = new Int32Array(NCP * 18);
const seMove = new Int32Array(NSE * 18);
// Packed edge-permutation transitions: three 16-bit chunks per move; each
// source nibble contributes to exactly one target position.
const POW16 = [1, 16, 256, 4096, 65536, 1048576, 16777216, 268435456, 4294967296, 68719476736, 1099511627776, 17592186044416];
const epChunk = [];
for (let m = 0; m < 18; m++) {
  const tables = [];
  for (let chunk = 0; chunk < 3; chunk++) {
    const contrib = [];
    for (let k = 0; k < 4; k++) {
      const s = chunk * 4 + k;
      const t = MEP[m].indexOf(s);
      const arr = new Float64Array(16);
      for (let n = 0; n < 16; n++) arr[n] = n * POW16[t];
      contrib.push(arr);
    }
    const tab = new Float64Array(65536);
    for (let x = 0; x < 65536; x++) {
      tab[x] = contrib[0][x & 15] + contrib[1][(x >> 4) & 15] + contrib[2][(x >> 8) & 15] + contrib[3][(x >> 12) & 15];
    }
    tables.push(tab);
  }
  epChunk.push(tables);
}
// Allocation-free move-table builders: permute small typed arrays and rank
// directly, never materializing a cube object per transition.
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
function unrankInto(rank, n, out) {
  let avail = (1 << n) - 1;
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    let idx = Math.floor(rank / f); rank %= f;
    let b = 0;
    while (true) { if (avail & (1 << b)) { if (idx === 0) break; idx--; } b++; }
    out[i] = b; avail &= ~(1 << b);
  }
}
function rankOf(p, n, base) {
  let r = 0;
  for (let i = 0; i < n; i++) {
    let c = 0;
    const pi = p[base + i];
    for (let j = i + 1; j < n; j++) if (p[base + j] < pi) c++;
    r = r * (n - i) + c;
  }
  return r;
}
(function buildMoveTables() {
  const co = new Int32Array(8), nco = new Int32Array(8);
  for (let t = 0; t < NTW; t++) {
    let x = t, sum = 0;
    for (let i = 0; i < 7; i++) { co[i] = x % 3; sum += co[i]; x = (x / 3) | 0; }
    co[7] = (3 - (sum % 3)) % 3;
    for (let m = 0; m < 18; m++) {
      const mp = MCP[m], mo = MCO[m];
      for (let i = 0; i < 8; i++) nco[i] = (co[mp[i]] + mo[i]) % 3;
      let v = 0; for (let i = 6; i >= 0; i--) v = v * 3 + nco[i];
      twistMove[t * 18 + m] = v;
    }
  }
  const eo = new Int32Array(12), neo = new Int32Array(12);
  for (let t = 0; t < NFL; t++) {
    let x = t, sum = 0;
    for (let i = 0; i < 11; i++) { eo[i] = x % 2; sum += eo[i]; x = (x / 2) | 0; }
    eo[11] = sum % 2;
    for (let m = 0; m < 18; m++) {
      const me = MEP[m], mf = MEO[m];
      for (let i = 0; i < 12; i++) neo[i] = (eo[me[i]] + mf[i]) % 2;
      let v = 0; for (let i = 10; i >= 0; i--) v = v * 2 + neo[i];
      flipMove[t * 18 + m] = v;
    }
  }
  const ep = new Int32Array(12), nep = new Int32Array(12);
  const sliceRank = (arr) => {
    let r = 0, k = 0;
    for (let i = 0; i < 12; i++) if (arr[i] >= 8) { k++; r += comb(i, k); }
    return r;
  };
  const combPos = (rank, out) => {
    let r = rank;
    for (let k = 4; k >= 1; k--) { let i = k - 1; while (comb(i + 1, k) <= r) i++; out[k - 1] = i; r -= comb(i, k); }
  };
  const pos = new Int32Array(4);
  for (let sIdx = 0; sIdx < NSL; sIdx++) {
    combPos(sIdx, pos);
    let rest = 0;
    for (let i = 0; i < 12; i++) {
      let pi = -1;
      for (let k = 0; k < 4; k++) if (pos[k] === i) pi = k;
      ep[i] = pi >= 0 ? 8 + pi : rest++;
    }
    for (let m = 0; m < 18; m++) {
      const me = MEP[m];
      for (let i = 0; i < 12; i++) nep[i] = ep[me[i]];
      sliceMove[sIdx * 18 + m] = sliceRank(nep);
    }
  }
  const cp = new Int32Array(8), ncp = new Int32Array(8);
  for (let r = 0; r < NCP; r++) {
    unrankInto(r, 8, cp);
    for (let m = 0; m < 18; m++) {
      const mp = MCP[m];
      for (let i = 0; i < 8; i++) ncp[i] = cp[mp[i]];
      cpermMove18[r * 18 + m] = rankOf(ncp, 8, 0);
    }
    for (let k = 0; k < 10; k++) cpermMove[r * 10 + k] = cpermMove18[r * 18 + P2[k]];
  }
  const perm4 = new Int32Array(4);
  const seRank = (arr) => {
    let r = 0, kk = 0;
    const pp = [0, 0, 0, 0];
    for (let i = 0; i < 12; i++) if (arr[i] >= 8) { pp[kk] = arr[i] - 8; kk++; r += comb(i, kk); }
    return r * 24 + rankOf(pp, 4, 0);
  };
  for (let r = 0; r < NSE; r++) {
    combPos((r / 24) | 0, pos);
    unrankInto(r % 24, 4, perm4);
    let rest = 0;
    for (let i = 0; i < 12; i++) {
      let pi = -1;
      for (let k = 0; k < 4; k++) if (pos[k] === i) pi = k;
      ep[i] = pi >= 0 ? 8 + perm4[pi] : rest++;
    }
    for (let m = 0; m < 18; m++) {
      const me = MEP[m];
      for (let i = 0; i < 12; i++) nep[i] = ep[me[i]];
      seMove[r * 18 + m] = seRank(nep);
    }
  }
  const p8 = new Int32Array(8);
  for (let r = 0; r < NEP; r++) {
    unrankInto(r, 8, p8);
    for (let i = 0; i < 8; i++) ep[i] = p8[i];
    for (let i = 8; i < 12; i++) ep[i] = i;
    for (let k = 0; k < 10; k++) {
      const me = MEP[P2[k]];
      for (let i = 0; i < 12; i++) nep[i] = ep[me[i]];
      epermMove[r * 10 + k] = rankOf(nep, 8, 0);
    }
  }
  for (let r = 0; r < NSP; r++) {
    unrankInto(r, 4, perm4);
    for (let i = 0; i < 8; i++) ep[i] = i;
    for (let i = 0; i < 4; i++) ep[8 + i] = 8 + perm4[i];
    for (let k = 0; k < 10; k++) {
      const me = MEP[P2[k]];
      for (let i = 0; i < 12; i++) nep[i] = ep[me[i]];
      const sp4 = [nep[8] - 8, nep[9] - 8, nep[10] - 8, nep[11] - 8];
      spermMove[r * 10 + k] = rankOf(sp4, 4, 0);
    }
  }
})();
function bfs(nA, nB, moveA, moveB, nMoves, goalA, goalB) {
  const dist = new Int8Array(nA * nB).fill(-1);
  const queue = new Int32Array(nA * nB);
  let head = 0, tail = 0;
  dist[goalA * nB + goalB] = 0; queue[tail++] = (goalA << 16) | goalB;
  while (head < tail) {
    const cur = queue[head++];
    const a = cur >> 16, b = cur & 65535;
    const d = dist[a * nB + b] + 1;
    const ab = a * nMoves, bb = b * nMoves;
    for (let m = 0; m < nMoves; m++) {
      const na = moveA[ab + m], nb = moveB[bb + m];
      const idx = na * nB + nb;
      if (dist[idx] < 0) { dist[idx] = d; queue[tail++] = (na << 16) | nb; }
    }
  }
  return dist;
}
const twistSlice = bfs(NTW, NSL, twistMove, sliceMove, 18, 0, SLICE_GOAL);
const flipSlice = bfs(NFL, NSL, flipMove, sliceMove, 18, 0, SLICE_GOAL);
const twistFlip = bfs(NTW, NFL, twistMove, flipMove, 18, 0, 0);
const cpSlice = bfs(NCP, NSP, cpermMove, spermMove, 10, 0, 0);
const epSlice = bfs(NEP, NSP, epermMove, spermMove, 10, 0, 0);
// Joint total-distance lower bounds: distances in the full cube to
// partially-solved coordinate pairs.
// Cheap single-coordinate total bounds (the joint corner/slice BFS cost
// ~13 CPU-seconds for a few percent of tree; these cost nothing).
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
// (The joint corner/slice BFS bound was dropped: it cost ~15 CPU-seconds
// of build for a few percent of tree, worth less than the search nodes
// the same seconds buy.)
// Combined transition+bound tables for the hot child-generation loop:
// entry = (nextPair)*16 + pairBound, decoded with div/mod-by-495 tables.
const div495 = new Int32Array(NTW * NSL);
const mod495 = new Int32Array(NTW * NSL);
for (let i = 0; i < NTW * NSL; i++) { div495[i] = (i / 495) | 0; mod495[i] = i % 495; }
const tsTab = new Int32Array(NTW * NSL * 18);
for (let tw = 0; tw < NTW; tw++) {
  for (let sl = 0; sl < NSL; sl++) {
    const base = (tw * NSL + sl) * 18, tb = tw * 18, sb = sl * 18;
    for (let m = 0; m < 18; m++) {
      const ntw = twistMove[tb + m], nsl = sliceMove[sb + m];
      tsTab[base + m] = (ntw * NSL + nsl) * 16 + twistSlice[ntw * NSL + nsl];
    }
  }
}
const fsTab = new Int32Array(NFL * NSL * 18);
for (let fl = 0; fl < NFL; fl++) {
  for (let sl = 0; sl < NSL; sl++) {
    const base = (fl * NSL + sl) * 18, fb = fl * 18, sb = sl * 18;
    for (let m = 0; m < 18; m++) {
      const nfl = flipMove[fb + m], nsl = sliceMove[sb + m];
      fsTab[base + m] = (nfl * NSL + nsl) * 16 + flipSlice[nfl * NSL + nsl];
    }
  }
}

// Exact joint phase-1 distances within 7 moves of the subgroup: sorted
// (flip, dist) lists per (twist, slice) pair behind a direct cache.
// Lookup returns the exact distance, or 8 when farther.
const jStart = new Int32Array(NTW * NSL + 1);
let jEntries = null;
const JC_MASK = (1 << 21) - 1;
const jcKeys = new Uint32Array(1 << 21);
const jcDist = new Int8Array(1 << 21);
function jointLookup(tw, fl, sl) {
  const key = (tw * 2048 + fl) * 495 + sl + 1;
  const ci = (Math.imul(tw, 0x9e3779b1) ^ Math.imul(fl, 0x85ebca6b) ^ Math.imul(sl, 0x27d4eb2f)) & JC_MASK;
  if (jcKeys[ci] === key) return jcDist[ci];
  const idx = tw * 495 + sl;
  let lo = jStart[idx], hi = jStart[idx + 1];
  let d = JOINT_DEPTH + 1;
  while (lo < hi) {
    const mid = (lo + hi) >> 1;
    const f = jEntries[mid] >> 4;
    if (f < fl) lo = mid + 1;
    else if (f > fl) hi = mid;
    else { d = jEntries[mid] & 15; break; }
  }
  jcKeys[ci] = key; jcDist[ci] = d;
  return d;
}
// Depth-8 membership as a Bloom filter over the depth-8 frontier (about
// 149M states: a sorted array would need ~600 MB). A false positive only
// weakens the prune; absence is exact, so pruning on absence is safe.
let joint8Bloom = null;
(function buildJoint() {
  const keyOf = (tw, fl, sl) => (tw * 2048 + fl) * 495 + sl;
  // Two-pass 16-bit radix sort for Uint32 keys (faster than TypedArray
  // sort at these sizes).
  const radixSort32 = (arr, n, aux) => {
    const cnt = new Int32Array(65536);
    for (let i = 0; i < n; i++) cnt[arr[i] & 65535]++;
    let sum = 0;
    for (let i = 0; i < 65536; i++) { const c = cnt[i]; cnt[i] = sum; sum += c; }
    for (let i = 0; i < n; i++) { const v = arr[i]; aux[cnt[v & 65535]++] = v; }
    cnt.fill(0);
    for (let i = 0; i < n; i++) cnt[aux[i] >>> 16]++;
    sum = 0;
    for (let i = 0; i < 65536; i++) { const c = cnt[i]; cnt[i] = sum; sum += c; }
    for (let i = 0; i < n; i++) { const v = aux[i]; arr[cnt[v >>> 16]++] = v; }
  };
  let seen = new Uint32Array([keyOf(0, 0, SLICE_GOAL)]);
  const layers = [seen];
  let frontier = seen;
  for (let d = 1; d <= JOINT_DEPTH; d++) {
    const cand = new Uint32Array(frontier.length * 18);
    const aux = new Uint32Array(frontier.length * 18);
    let cn = 0;
    for (let q = 0; q < frontier.length; q++) {
      const packed = frontier[q];
      const sl = packed % 495;
      const fl = Math.floor(packed / 495) % 2048;
      const tw = Math.floor(packed / 1013760);
      const tb = tw * 18, fb = fl * 18, sb = sl * 18;
      for (let m = 0; m < 18; m++) {
        cand[cn++] = keyOf(twistMove[tb + m], flipMove[fb + m], sliceMove[sb + m]);
      }
    }
    radixSort32(cand, cn, aux);
    const fresh = new Uint32Array(cn);
    let fn = 0, si = 0;
    let prev = -1;
    for (let i = 0; i < cn; i++) {
      const k = cand[i];
      if (k === prev) continue;
      prev = k;
      while (si < seen.length && seen[si] < k) si++;
      if (si < seen.length && seen[si] === k) continue;
      fresh[fn++] = k;
    }
    frontier = fresh.subarray(0, fn);
    layers.push(frontier);
    // Two-pointer merge of the two sorted arrays (no re-sort).
    const merged = new Uint32Array(seen.length + fn);
    let a = 0, b = 0, w = 0;
    while (a < seen.length && b < fn) merged[w++] = seen[a] < frontier[b] ? seen[a++] : frontier[b++];
    while (a < seen.length) merged[w++] = seen[a++];
    while (b < fn) merged[w++] = frontier[b++];
    seen = merged;
  }
  // Blocked Bloom: 512 blocks of 2^20 bits; both hashes land in the same
  // block, so building bucket-by-bucket keeps writes cache-resident
  // (direct random writes into 67 MB cost tens of seconds).
  const bits = new Uint8Array(1 << 26); // 2^29 bits
  const frontier7 = layers[JOINT_DEPTH];
  const CHUNK = 250000;
  const keys = new Uint32Array(CHUNK * 18);
  const aux = new Uint32Array(CHUNK * 18);
  for (let cs = 0; cs < frontier7.length; cs += CHUNK) {
    const ce = Math.min(frontier7.length, cs + CHUNK);
    let kn = 0;
    for (let q = cs; q < ce; q++) {
      const packed = frontier7[q];
      const sl = packed % 495;
      const fl = Math.floor(packed / 495) % 2048;
      const tw = Math.floor(packed / 1013760);
      const tb = tw * 18, fb = fl * 18, sb = sl * 18;
      for (let m = 0; m < 18; m++) {
        keys[kn++] = keyOf(twistMove[tb + m], flipMove[fb + m], sliceMove[sb + m]);
      }
    }
    radixSort32(keys, kn, aux);
    let prev = -1;
    for (let i = 0; i < kn; i++) {
      const key = keys[i];
      if (key === prev) continue;
      prev = key;
      const h1 = Math.imul(key, 0x9e3779b1) >>> 0;
      const i0 = ((h1 >> 23) << 20) + (h1 & 0xFFFFF);
      bits[i0 >> 3] |= 1 << (i0 & 7);
    }
  }
  joint8Bloom = bits;
  // Counting scatter into (pair, flip) order: sort by low key (flip*16+d,
  // 32768 buckets), then stable-scatter by pair. Avoids a 13M Float64 sort.
  const total = seen.length;
  const pairs = new Uint32Array(total);
  const lows = new Uint32Array(total);
  let w = 0;
  for (let d = 0; d < layers.length; d++) {
    const layer = layers[d];
    for (let i = 0; i < layer.length; i++) {
      const k = layer[i];
      const sl = k % 495;
      const fl = Math.floor(k / 495) % 2048;
      const tw = Math.floor(k / 1013760);
      pairs[w] = tw * 495 + sl;
      lows[w] = fl * 16 + d;
      w++;
    }
  }
  const auxP = new Uint32Array(total);
  const auxL = new Uint32Array(total);
  const cnt = new Int32Array(32768);
  for (let i = 0; i < total; i++) cnt[lows[i]]++;
  let sum = 0;
  for (let i = 0; i < 32768; i++) { const c = cnt[i]; cnt[i] = sum; sum += c; }
  for (let i = 0; i < total; i++) {
    const pos = cnt[lows[i]]++;
    auxP[pos] = pairs[i];
    auxL[pos] = lows[i];
  }
  for (let i = 0; i < total; i++) jStart[auxP[i] + 1]++;
  for (let i = 0; i < NTW * NSL; i++) jStart[i + 1] += jStart[i];
  jEntries = new Int32Array(total);
  const cursor = Int32Array.from(jStart.subarray(0, NTW * NSL));
  for (let i = 0; i < total; i++) {
    jEntries[cursor[auxP[i]]++] = auxL[i];
  }
})();
// Exact joint distance up to 8 (9 when farther): depth-7 table first,
// then depth-8 Bloom membership.
function jointLookup8(tw, fl, sl) {
  const d7 = jointLookup(tw, fl, sl);
  if (d7 <= JOINT_DEPTH) return d7;
  const key = (tw * 2048 + fl) * 495 + sl;
  const h1 = Math.imul(key, 0x9e3779b1) >>> 0;
  const i0 = ((h1 >> 23) << 20) + (h1 & 0xFFFFF);
  const present = (joint8Bloom[i0 >> 3] >> (i0 & 7)) & 1;
  return present ? 8 : 9;
}

// Exact phase-2 distances within 8 moves of solved (meet-in-the-middle),
// stored as a sorted Float64 array of key*16+dist (~41 MB).
let p2Sorted = null;
function p2Lookup(cp, ep, sp) {
  const key = (cp * 40320 + ep) * 24 + sp + 1;
  const base = key * 16;
  let lo = 0, hi = p2Sorted.length;
  while (lo < hi) {
    const mid = (lo + hi) >> 1;
    if (p2Sorted[mid] < base) lo = mid + 1;
    else hi = mid;
  }
  if (lo < p2Sorted.length && p2Sorted[lo] < base + 16) return p2Sorted[lo] - base;
  return -1;
}
(function buildP2() {
  const P2T_BITS = 24, P2T_MASK = (1 << P2T_BITS) - 1;
  const p2Keys = new Float64Array(1 << P2T_BITS);
  const p2Dist = new Int8Array(1 << P2T_BITS);
  const p2Hash = (cp, ep, sp) => (Math.imul(cp, 0x9e3779b1) ^ Math.imul(ep, 0x85ebca6b) ^ Math.imul(sp, 0x27d4eb2f)) & P2T_MASK;
  const hashLookup = (cp, ep, sp) => {
    const key = (cp * 40320 + ep) * 24 + sp + 1;
    let i = p2Hash(cp, ep, sp);
    while (p2Keys[i] !== 0) {
      if (p2Keys[i] === key) return p2Dist[i];
      i = (i + 1) & P2T_MASK;
    }
    return -1;
  };
  const queue = new Float64Array(8000000);
  let head = 0, tail = 0, count = 0;
  const insert = (cp, ep, sp, d) => {
    const key = (cp * 40320 + ep) * 24 + sp + 1;
    let i = p2Hash(cp, ep, sp);
    while (p2Keys[i] !== 0) {
      if (p2Keys[i] === key) return false;
      i = (i + 1) & P2T_MASK;
    }
    p2Keys[i] = key; p2Dist[i] = d;
    return true;
  };
  insert(0, 0, 0, 0); count = 1;
  queue[tail++] = 0;
  while (head < tail) {
    const packed = queue[head++];
    const sp = packed % 24;
    const ep = Math.floor(packed / 24) % 40320;
    const cp = Math.floor(packed / 967680);
    const d = hashLookup(cp, ep, sp);
    if (d >= P2_DEPTH) continue;
    const cb = cp * 10, eb = ep * 10, sb = sp * 10;
    for (let k = 0; k < 10; k++) {
      const nc = cpermMove[cb + k], ne = epermMove[eb + k], ns = spermMove[sb + k];
      if (insert(nc, ne, ns, d + 1)) { queue[tail++] = (nc * 40320 + ne) * 24 + ns; count++; }
    }
  }
  p2Sorted = new Float64Array(count);
  let w = 0;
  for (let i = 0; i < p2Keys.length; i++) {
    if (p2Keys[i] !== 0) p2Sorted[w++] = p2Keys[i] * 16 + p2Dist[i];
  }
  p2Sorted.sort();
})();

const OPP = [3, 4, 5, 0, 1, 2];
const MF = []; for (let m = 0; m < 18; m++) MF.push((m / 3) | 0);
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

// ------------------------------------------------------------------ solver
// One axis search: enumerates phase-1 solutions of increasing length
// (exact-depth DFS, resumable), prunes with the exact joint table at
// frame entry, and evaluates subgroup endpoints exactly through the
// phase-2 table the moment they are reached, so the incumbent tightens
// as early as possible. `shared` carries the cube's best solution across
// its six searches; `mapOut` maps this search's moves to the original
// cube's frame.
function makeAxisSolver(cube, shared, mapOut) {
  const tw0 = twistOf(cube.co), fl0 = flipOf(cube.eo), sl0 = sliceOf(cube.ep);
  const cp0 = cpermOf(cube.cp), se0 = seOf(cube.ep), ep0 = packEp(cube.ep);
  const h2 = (cp, ep, sp) => Math.max(cpSlice[cp * NSP + sp], epSlice[ep * NSP + sp]);

  let nodes = 0;
  let done = false;
  const p1 = new Int32Array(32), p2 = new Int32Array(32);
  const ord2 = []; for (let i = 0; i < 24; i++) ord2.push(new Int32Array(10));

  function reconstructP2(cp, ep, sp, td, out) {
    let cc = cp, ee = ep, ss = sp, dd = td, g = 0;
    while (dd > 0) {
      const cb = cc * 10, eb = ee * 10, sb = ss * 10;
      for (let k = 0; k < 10; k++) {
        const nc = cpermMove[cb + k], ne = epermMove[eb + k], ns = spermMove[sb + k];
        if (p2Lookup(nc, ne, ns) === dd - 1) { out[g++] = P2[k]; cc = nc; ee = ne; ss = ns; dd--; break; }
      }
    }
    return g;
  }
  // Exact phase-2 for endpoints outside the table: DFS pruned by h2 down
  // to the table. Returns the optimal length <= maxLen, or -1.
  function phase2DFS(cp, ep, sp, maxLen, cap) {
    const h0 = h2(cp, ep, sp);
    if (h0 > maxLen) return -1;
    let capped = false;
    let bestLen = Infinity;
    const bestPath = new Int32Array(24);
    function dfs(g, c, e, s, h, prevFace) {
      nodes++;
      if (nodes > cap) { capped = true; return; }
      if (g >= 24 || g + h >= bestLen || g + h > maxLen) return;
      const td = p2Lookup(c, e, s);
      if (td >= 0) {
        if (g + td < bestLen) {
          bestLen = g + td;
          for (let i = 0; i < g; i++) bestPath[i] = p2[i];
          reconstructP2(c, e, s, td, bestPath.subarray(g));
        }
        return;
      }
      if (g >= maxLen) return;
      const o = ord2[g];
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
  function recordSolution(g, p2len) {
    const own = [];
    for (let i = 0; i < g; i++) own.push(p1[i]);
    for (let i = 0; i < p2len; i++) own.push(p2[i]);
    shared.best = g + p2len;
    shared.bestMoves = mapOut(own);
  }

  let pool = [];
  function runPool(limit) {
    pool.sort((a, b) => a.est - b.est);
    let i = 0;
    for (; i < pool.length; i++) {
      if (nodes >= limit) break;
      const e = pool[i];
      if (e.est >= shared.best) continue;
      for (let k = 0; k < e.g; k++) p1[k] = e.moves[k];
      const maxLen = (shared.best === Infinity ? 24 : shared.best - 1) - e.g;
      const len = phase2DFS(e.cp, e.ep, e.sp, maxLen, Math.min(limit, nodes + 400000));
      if (len >= 0 && e.g + len < shared.best) recordSolution(e.g, len);
    }
    pool = pool.slice(i);
  }

  const epArr = new Int32Array(12);
  function handleEndpoint(g, cp, se, epPacked) {
    const sp = se % 24;
    const bound = shared.best === Infinity ? 25 : shared.best;
    if (g + cpSlice[cp * NSP + sp] >= bound) return;
    let v = epPacked;
    const c0 = v % 65536; v = Math.floor(v / 65536);
    const c1 = v % 65536; const c2 = Math.floor(v / 65536);
    epArr[0] = c0 & 15; epArr[1] = (c0 >> 4) & 15; epArr[2] = (c0 >> 8) & 15; epArr[3] = (c0 >> 12) & 15;
    epArr[4] = c1 & 15; epArr[5] = (c1 >> 4) & 15; epArr[6] = (c1 >> 8) & 15; epArr[7] = (c1 >> 12) & 15;
    epArr[8] = c2 & 15; epArr[9] = (c2 >> 4) & 15; epArr[10] = (c2 >> 8) & 15; epArr[11] = (c2 >> 12) & 15;
    let ep = 0;
    for (let i = 0; i < 8; i++) { let c = 0; for (let j = i + 1; j < 8; j++) if (epArr[j] < epArr[i]) c++; ep = ep * (8 - i) + c; }
    const td = p2Lookup(cp, ep, sp);
    if (td >= 0) {
      if (g + td < shared.best) {
        reconstructP2(cp, ep, sp, td, p2);
        recordSolution(g, td);
      }
      return;
    }
    // Outside the table: d2 >= 9. Only worth a DFS if that can still beat
    // the incumbent.
    if (g + P2_DEPTH + 1 < shared.best) {
      const est = g + h2(cp, ep, sp);
      if (est < shared.best) pool.push({ g, moves: Array.from(p1.subarray(0, g)), cp, ep, sp, est });
    }
  }

  // Resumable exact-depth phase-1 enumeration over typed-array frames.
  const MAXD = 24;
  const stTw = new Int32Array(MAXD), stFl = new Int32Array(MAXD), stSl = new Int32Array(MAXD);
  const stCp = new Int32Array(MAXD), stSe = new Int32Array(MAXD), stPf = new Int32Array(MAXD);
  const stEp = new Float64Array(MAXD);
  const stNext = new Int32Array(MAXD), stCount = new Int32Array(MAXD), stV = new Int32Array(MAXD);
  const ord1 = []; for (let i = 0; i < MAXD; i++) ord1.push(new Int32Array(18));
  let sp = 0, curD1 = -1, enumActive = false;
  const hh0 = Math.max(twistSlice[tw0 * NSL + sl0], flipSlice[fl0 * NSL + sl0], twistFlip[tw0 * NFL + fl0]);
  const jd0 = jointLookup8(tw0, fl0, sl0);
  let nextD1 = Math.max(hh0, jd0);

  function startEnum(d1) {
    curD1 = d1;
    stTw[0] = tw0; stFl[0] = fl0; stSl[0] = sl0; stCp[0] = cp0; stSe[0] = se0; stEp[0] = ep0; stPf[0] = -1;
    stV[0] = Math.max(hh0, cornerDist[cp0], seDist[se0]);
    stNext[0] = -1;
    sp = 1;
    enumActive = true;
  }
  function enumStep(limit) {
    while (sp > 0) {
      if (nodes >= limit) return 'paused';
      const g = sp - 1;
      if (stNext[g] === -1) {
        nodes++;
        const boundTotal = shared.best === Infinity ? 24 : shared.best - 1;
        // The bound may have tightened since this frame was created.
        if (g + stV[g] > boundTotal) { sp--; continue; }
        // Frame-entry exact prune: one joint lookup per frame kills the
        // whole subtree when the subgroup is unreachable in the depth left.
        if (g < curD1 && curD1 - g <= JD_EFF) {
          if (jointLookup8(stTw[g], stFl[g], stSl[g]) > curD1 - g) { sp--; continue; }
        }
        if (g === curD1) {
          sp--;
          if (stTw[g] === 0 && stFl[g] === 0 && stSl[g] === SLICE_GOAL) {
            handleEndpoint(g, stCp[g], stSe[g], stEp[g]);
            if (pool.length >= 256) runPool(limit);
          }
          continue;
        }
        const tw = stTw[g], fl = stFl[g], sl = stSl[g], cp = stCp[g], se = stSe[g], pf = stPf[g];
        const tb = tw * 18, fb = fl * 18, sb = sl * 18, cb = cp * 18, eb = se * 18;
        const tsBase = (tw * NSL + sl) * 18, fsBase = (fl * NSL + sl) * 18;
        const o = ord1[g];
        let n = 0;
        const allowed = ALLOWED[pf + 1];
        const remAfter = curD1 - (g + 1);
        for (let ai = 0; ai < allowed.length; ai++) {
          const m = allowed[ai];
          const a = tsTab[tsBase + m], b = fsTab[fsBase + m];
          const ntwsl = a >> 4, nfsl = b >> 4;
          const ntw = div495[ntwsl], nsl = mod495[ntwsl], nfl = div495[nfsl];
          const h1 = Math.max(a & 15, b & 15, twistFlip[ntw * NFL + nfl]);
          if (g + 1 + h1 > curD1) continue;
          const ncp = cpermMove18[cb + m], nse = seMove[eb + m];
          const v = Math.max(h1, cornerDist[ncp], seDist[nse]);
          if (g + 1 + v > boundTotal) continue;
          // Order key: phase-1 progress first, total bound second.
          const key = h1 * 32 + v;
          let j = n++;
          while (j > 0 && ((o[j - 1] / 100) | 0) % 1000 > key) { o[j] = o[j - 1]; j--; }
          o[j] = m * 100000 + key * 100 + v;
        }
        // Refine the head of the order with exact joint distances: the
        // first children explored decide which endpoints surface early.
        if (remAfter <= JD_EFF && n > 1) {
          const headKey = ((o[0] / 100) | 0) % 1000;
          let hn = 0;
          while (hn < n && ((o[hn] / 100) | 0) % 1000 <= headKey + 64) hn++;
          if (hn > 1) {
            const head = [];
            for (let i = 0; i < hn; i++) {
              const m = (o[i] / 100000) | 0;
              const jd = jointLookup8(twistMove[tb + m], flipMove[fb + m], sliceMove[sb + m]);
              head.push([m, jd * 32 + (o[i] % 100), o[i] % 100]);
            }
            head.sort((a, b) => a[1] - b[1]);
            for (let i = 0; i < hn; i++) o[i] = head[i][0] * 100000 + head[i][1] * 100 + head[i][2];
          }
        }
        stCount[g] = n;
        stNext[g] = 0;
        if (n === 0) { sp--; continue; }
      }
      if (stNext[g] < stCount[g]) {
        const packedChild = ord1[g][stNext[g]++];
        const m = (packedChild / 100000) | 0;
        p1[g] = m;
        const ng = g + 1;
        stV[ng] = packedChild % 100;
        stTw[ng] = twistMove[stTw[g] * 18 + m];
        stFl[ng] = flipMove[stFl[g] * 18 + m];
        stSl[ng] = sliceMove[stSl[g] * 18 + m];
        stCp[ng] = cpermMove18[stCp[g] * 18 + m];
        stSe[ng] = seMove[stSe[g] * 18 + m];
        const epv = stEp[g];
        const ch = epChunk[m];
        stEp[ng] = ch[0][epv % 65536] + ch[1][Math.floor(epv / 65536) % 65536] + ch[2][Math.floor(epv / 4294967296)];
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

  function step(limit) {
    while (!done && nodes < limit) {
      if (!enumActive) {
        const cap = shared.best === Infinity ? 14 : Math.min(shared.best - 1, 17);
        if (nextD1 > cap) { done = true; break; }
        startEnum(nextD1);
      }
      const r = enumStep(limit);
      if (r === 'paused') return;
      enumActive = false;
      nextD1++;
      if (shared.best !== Infinity && nextD1 >= shared.best) { done = true; break; }
    }
  }
  return {
    step,
    get nodes() { return nodes; },
    get done() { return done; },
  };
}

// Solve a set of facelet strings under one shared node budget: six
// searches per cube (three axes, each also on the inverse cube), slices
// dealt round-robin across cubes so no cube starves.
function solveSet(faceletList, totalNodes) {
  const cubes = faceletList.map((s) => {
    const shared = { best: Infinity, bestMoves: null };
    const solvers = [];
    for (let r = 0; r < 3; r++) {
      const cube = parseCube(rotateFacelets(s, r));
      solvers.push(makeAxisSolver(cube, shared, (ms) => ms.map((m) => mapMoveBack(m, r))));
      solvers.push(makeAxisSolver(inverseCube(cube), shared,
        (ms) => ms.slice().reverse().map((m) => mapMoveBack(invMove(m), r))));
    }
    return { shared, solvers };
  });
  for (const c of cubes) c.solvers[0].step(800000);
  let used = cubes.reduce((a, c) => a + c.solvers.reduce((x, s) => x + s.nodes, 0), 0);
  let rrCursor = 0;
  while (used < totalNodes) {
    let pickCube = null;
    for (let k = 0; k < cubes.length; k++) {
      const c = cubes[(rrCursor + k) % cubes.length];
      if (c.solvers.every((s) => s.done)) continue;
      pickCube = c;
      rrCursor = (rrCursor + k + 1) % cubes.length;
      break;
    }
    if (pickCube === null) break;
    let pick = null;
    for (const s of pickCube.solvers) {
      if (s.done) continue;
      if (pick === null || s.nodes < pick.nodes) pick = s;
    }
    const before = pick.nodes;
    pick.step(before + 500000);
    used += pick.nodes - before;
  }
  return cubes.map((c) => c.shared.bestMoves);
}

// ---------------------------------------------------------------------- main
const TOTAL_NODES = 23000000;
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(I).filter((id) => { try { return readFileSync(join(I, id, 'cube.txt'), 'utf8').length >= 54; } catch { return false; } }).sort();
const solutions = solveSet(ids.map((id) => readFileSync(join(I, id, 'cube.txt'), 'utf8')), TOTAL_NODES);
for (let i = 0; i < ids.length; i++) {
  const sol = solutions[i];
  mkdirSync(join(O, ids[i]), { recursive: true });
  writeFileSync(join(O, ids[i], 'solution.txt'), (sol ? sol.map(moveName).join(' ') : '') + '\n');
}
