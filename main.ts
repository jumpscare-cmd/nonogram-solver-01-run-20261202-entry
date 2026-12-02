import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const U = 0, F = 1, E = 2;
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

function makeScratch(maxN, maxK) {
  return {
    eB: new Int32Array(maxN + 1), fB: new Int32Array(maxN + 1),
    fwd: new Uint8Array((maxK + 1) * (maxN + 1)),
    bwd: new Uint8Array((maxK + 1) * (maxN + 2)),
    canE: new Uint8Array(maxN), fm: new Int32Array(maxN + 1),
  };
}

function solveLine(line, clue, out, S) {
  const n = line.length, k = clue.length;
  const { eB, fB, fwd, bwd, canE, fm } = S;
  for (let i = 0; i < n; i++) {
    eB[i + 1] = eB[i] + (line[i] === E ? 1 : 0);
    fB[i + 1] = fB[i] + (line[i] === F ? 1 : 0);
  }
  const noE = (a, b) => eB[b] - eB[a] === 0;
  const noF = (a, b) => fB[b] - fB[a] === 0;
  const W = n + 1, W2 = n + 2;
  for (let j = 1; j <= k; j++) fwd[j * W] = 0;
  for (let j = 0; j < k; j++) { bwd[j * W2 + n] = 0; bwd[j * W2 + n + 1] = 0; }
  for (let i = 0; i <= n; i++) fwd[i] = noF(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    for (let i = 1; i <= n; i++) {
      let ok = fwd[j * W + i - 1] === 1 && line[i - 1] !== F;
      const s = i - len;
      if (!ok && s >= 0 && noE(s, i)) {
        ok = j === 1 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== F && fwd[(j - 1) * W + s - 1] === 1;
      }
      fwd[j * W + i] = ok ? 1 : 0;
    }
  }
  if (fwd[k * W + n] !== 1) return false;
  for (let i = 0; i <= n; i++) bwd[k * W2 + i] = noF(i, n) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    for (let i = n - 1; i >= 0; i--) {
      let ok = line[i] !== F && bwd[j * W2 + i + 1] === 1;
      const e = i + len;
      if (!ok && e <= n && noE(i, e)) {
        ok = j === k - 1 ? bwd[k * W2 + e] === 1 : e < n && line[e] !== F && bwd[(j + 1) * W2 + e + 1] === 1;
      }
      bwd[j * W2 + i] = ok ? 1 : 0;
    }
  }
  for (let c = 0; c < n; c++) {
    canE[c] = 0;
    if (line[c] === F) continue;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W + c] === 1 && bwd[j * W2 + c + 1] === 1) { canE[c] = 1; break; }
    }
  }
  for (let i = 0; i <= n; i++) fm[i] = 0;
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= n; s++) {
      if (!noE(s, s + len)) continue;
      const left = j === 0 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== F && fwd[j * W + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      const right = j === k - 1 ? bwd[k * W2 + e] === 1 : e < n && line[e] !== F && bwd[(j + 1) * W2 + e + 1] === 1;
      if (!right) continue;
      fm[s]++; fm[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < n; c++) {
    run += fm[c];
    const f = run > 0, e = canE[c] === 1;
    if (!f && !e) return false;
    out[c] = f && e ? U : f ? F : E;
  }
  return true;
}

function propagate(p, grid, budget, work, S, dirtyRows, dirtyCols) {
  const { width: W, height: H, rows, cols } = p;
  const rD = dirtyRows ?? new Uint8Array(H).fill(1);
  const cD = dirtyCols ?? new Uint8Array(W).fill(1);
  const rB = new Int8Array(W), rO = new Int8Array(W);
  const cB = new Int8Array(H), cO = new Int8Array(H);
  for (let more = true; more;) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!rD[y]) continue;
      rD[y] = 0;
      let unk = 0;
      for (let x = 0; x < W; x++) { rB[x] = grid[y * W + x]; if (rB[x] === U) unk++; }
      if (!unk) continue;
      if (++work.n > budget) return 'stuck';
      if (!solveLine(rB, rows[y], rO, S)) return 'contradiction';
      for (let x = 0; x < W; x++) {
        if (rO[x] !== rB[x]) { grid[y * W + x] = rO[x]; cD[x] = 1; more = true; }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!cD[x]) continue;
      cD[x] = 0;
      let unk = 0;
      for (let y = 0; y < H; y++) { cB[y] = grid[y * W + x]; if (cB[y] === U) unk++; }
      if (!unk) continue;
      if (++work.n > budget) return 'stuck';
      if (!solveLine(cB, cols[x], cO, S)) return 'contradiction';
      for (let y = 0; y < H; y++) {
        if (cO[y] !== cB[y]) { grid[y * W + x] = cO[y]; rD[y] = 1; more = true; }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === U) return 'stuck';
  return verify(p, grid) ? 'solved' : 'contradiction';
}

function lineClue(cells) {
  const out = [];
  let run = 0;
  for (const c of cells) {
    if (c === F) run++;
    else if (run > 0) { out.push(run); run = 0; }
  }
  if (run > 0) out.push(run);
  return out;
}

function verify(p, grid) {
  const { width: W, height: H, rows, cols } = p;
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < H; y++) if (!same(lineClue(grid.subarray(y * W, (y + 1) * W)), rows[y])) return false;
  for (let x = 0; x < W; x++) if (!same(lineClue(Array.from({ length: H }, (_, y) => grid[y * W + x])), cols[x])) return false;
  return true;
}

function countUnknown(grid) {
  let n = 0;
  for (const c of grid) if (c === U) n++;
  return n;
}

function trial(p, grid, cell, value, budget, work, S) {
  const g = grid.slice();
  g[cell] = value;
  const { width: W, height: H } = p;
  const dr = new Uint8Array(H), dc = new Uint8Array(W);
  dr[(cell / W) | 0] = 1;
  dc[cell % W] = 1;
  return { grid: g, status: propagate(p, g, budget, work, S, dr, dc) };
}

function probe(p, grid, budget, work, S, maxTrials) {
  let trials = 0;
  let st = propagate(p, grid, budget, work, S, null, null);
  if (st !== 'stuck' || work.n > budget) return st;
  for (let moved = true; moved;) {
    moved = false;
    const passUnk = countUnknown(grid);
    for (let cell = 0; cell < grid.length; cell++) {
      if (grid[cell] !== U) continue;
      if (++trials > maxTrials || work.n > budget) return 'stuck';
      const a = trial(p, grid, cell, F, budget, work, S);
      if (a.status === 'solved') { grid.set(a.grid); return 'solved'; }
      const b = trial(p, grid, cell, E, budget, work, S);
      if (work.n > budget) return 'stuck';
      if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
      let changed = false;
      if (a.status === 'contradiction') { grid.set(b.grid); changed = true; }
      else if (b.status === 'contradiction') { grid.set(a.grid); changed = true; }
      else {
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === U && a.grid[i] !== U && a.grid[i] === b.grid[i]) { grid[i] = a.grid[i]; changed = true; }
        }
        if (changed) {
          st = propagate(p, grid, budget, work, S, null, null);
          if (st !== 'stuck') return st;
        }
      }
      if (changed) moved = true;
    }
    if (moved && passUnk - countUnknown(grid) < Math.max(10, passUnk * 0.02)) return 'stuck';
  }
  return 'stuck';
}

function branchCell(p, grid) {
  const { width: W, height: H } = p;
  let best = -1, bestN = Infinity;
  for (let y = 0; y < H; y++) {
    let n = 0, first = -1;
    for (let x = 0; x < W; x++) if (grid[y * W + x] === U) { n++; if (first < 0) first = y * W + x; }
    if (n > 0 && n < bestN) { bestN = n; best = first; }
  }
  for (let x = 0; x < W; x++) {
    let n = 0, first = -1;
    for (let y = 0; y < H; y++) if (grid[y * W + x] === U) { n++; if (first < 0) first = y * W + x; }
    if (n > 0 && n < bestN) { bestN = n; best = first; }
  }
  return best;
}

function search(p, budget, work, S, useProbe, start) {
  const visit = (grid, dr, dc) => {
    if (work.n > budget) return null;
    let st = propagate(p, grid, budget, work, S, dr, dc);
    if (work.n > budget || st === 'contradiction') return null;
    if (st === 'solved') return grid;
    if (useProbe) {
      st = probe(p, grid, budget, work, S, 20000);
      if (work.n > budget || st === 'contradiction') return null;
      if (st === 'solved') return grid;
    }
    const cell = branchCell(p, grid);
    if (cell < 0) return verify(p, grid) ? grid : null;
    for (const v of [F, E]) {
      const g = grid.slice();
      g[cell] = v;
      const { width: W, height: H } = p;
      const dr2 = new Uint8Array(H), dc2 = new Uint8Array(W);
      dr2[(cell / W) | 0] = 1; dc2[cell % W] = 1;
      const r = visit(g, dr2, dc2);
      if (r) return r;
      if (work.n > budget) return null;
    }
    return null;
  };
  return visit(start.slice(), null, null);
}

function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = lines.slice(1, 1 + height).map(clue);
  const cols = lines.slice(1 + height, 1 + height + width).map(clue);
  return { width, height, rows, cols };
}

function gridText(p, grid) {
  const out = [];
  for (let y = 0; y < p.height; y++) {
    let row = '';
    for (let x = 0; x < p.width; x++) row += grid[y * p.width + x] === F ? '#' : '.';
    out.push(row);
  }
  return out.join('\n') + '\n';
}

const BUDGET_PER_PUZZLE = 200000;

for (const id of readdirSync(I).sort()) {
  const p = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const work = { n: 0 };
  const maxN = Math.max(p.width, p.height);
  let maxK = 0;
  for (const c of [...p.rows, ...p.cols]) maxK = Math.max(maxK, c.length);
  const S = makeScratch(maxN, maxK);
  const g0 = new Int8Array(p.width * p.height);
  propagate(p, g0, BUDGET_PER_PUZZLE, work, S, null, null);
  const unkBefore = countUnknown(g0);
  const st0 = probe(p, g0, BUDGET_PER_PUZZLE, work, S, 100000);
  const unkAfter = countUnknown(g0);
  const useProbe = st0 !== 'solved' && unkAfter < unkBefore * 0.8;
  const cap = useProbe ? BUDGET_PER_PUZZLE : work.n + 20000;
  let solved = null;
  if (st0 === 'solved') solved = g0;
  else {
    solved = search(p, cap, work, S, useProbe, g0);
  }
  const grid = solved ?? g0;
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(p, grid));
}
