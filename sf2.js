// SoundFont2 パーサー + Web Audio シンセサイザー

const SF_ADD = [0, 1, 2, 3, 4, 12, 45, 50, 8, 9, 17, 33, 34, 35, 36, 37, 38, 39, 40, 48, 51, 52, 56, 11, 25, 26, 27, 28, 29];
const SF_DEF = { 8: 13500, 33: -12000, 34: -12000, 35: -12000, 36: -12000, 38: -12000, 56: 100, 25: -12000, 26: -12000, 27: -12000, 28: -12000 };
const SF_ATTEN_SCALE = 0.4;
const tc = x => Math.pow(2, x / 1200);
const clamp = (x, a, b) => Math.min(b, Math.max(a, x));

// ベロシティ→減衰量のモジュレータ(SF2.04 8.4.1の既定値: 960cB、凹カーブ、反転)
const SF_VEL_DEF = { '1282,0': { src: 0x0502, amt: 960, asrc: 0 } };
const concave = x => x >= 1 ? 1 : Math.min(1, -40 / 96 * Math.log10(1 - x));
function modCB(m, vel) {
  if (m.asrc) return 0; // 第2ソース付きは未対応
  let x = vel / 127;
  if (m.src & 0x100) x = 1 - x;
  const type = m.src >> 10;
  const y = type === 1 ? concave(x) : type === 2 ? 1 - concave(1 - x) : type === 3 ? +(x >= 0.5) : x;
  return m.amt * (m.src & 0x200 ? 2 * y - 1 : y);
}

class SF2 {
  constructor(buf) {
    const v = new DataView(buf), u8 = new Uint8Array(buf);
    const str = (o, n) => {
      let s = '';
      for (let i = 0; i < n && u8[o + i]; i++) s += String.fromCharCode(u8[o + i]);
      return s;
    };
    if (buf.byteLength < 12 || str(0, 4) !== 'RIFF' || str(8, 4) !== 'sfbk') {
      throw new Error('SF2ファイルではありません');
    }
    const ch = {};
    let o = 12;
    const fileEnd = Math.min(buf.byteLength, 8 + v.getUint32(4, true));
    while (o + 8 <= fileEnd) {
      const id = str(o, 4), size = v.getUint32(o + 4, true);
      if (id === 'LIST') {
        let p = o + 12;
        const e = Math.min(o + 8 + size, fileEnd);
        while (p + 8 <= e) {
          const cs = v.getUint32(p + 4, true);
          ch[str(p, 4)] = { off: p + 8, size: cs };
          p += 8 + cs + (cs & 1);
        }
      }
      o += 8 + size + (size & 1);
    }
    if (!ch.smpl || !ch.phdr || !ch.shdr) throw new Error('SF2の必須データが見つかりません');

    const sm = ch.smpl;
    this.pcm = sm.off % 2 === 0
      ? new Int16Array(buf, sm.off, sm.size >> 1)
      : new Int16Array(buf.slice(sm.off, sm.off + (sm.size & ~1)));

    // sm24: 24bitサンプルの下位8bit(smplと同じ点数のときだけ有効)
    this.lsb = ch.sm24 && ch.sm24.size >= (sm.size >> 1) ? new Uint8Array(buf, ch.sm24.off, sm.size >> 1) : null;
    this.name = ch.INAM ? str(ch.INAM.off, Math.min(ch.INAM.size, 256)) : '';

    const recs = (c, sz, fn) => {
      const r = [];
      if (!ch[c]) return r;
      for (let p = ch[c].off; p + sz <= ch[c].off + ch[c].size; p += sz) r.push(fn(p));
      return r;
    };
    const mod = p => ({ src: v.getUint16(p, true), dest: v.getUint16(p + 2, true), amt: v.getInt16(p + 4, true), asrc: v.getUint16(p + 6, true) });
    const gens = c => recs(c, 4, p => ({ op: v.getUint16(p, true), lo: v.getUint8(p + 2), hi: v.getUint8(p + 3), s: v.getInt16(p + 2, true) }));
    const phdr = recs('phdr', 38, p => ({ name: str(p, 20), num: v.getUint16(p + 20, true), bank: v.getUint16(p + 22, true), bag: v.getUint16(p + 24, true) }));
    this.D = {
      pbag: recs('pbag', 4, p => ({ gen: v.getUint16(p, true), mod: v.getUint16(p + 2, true) })),
      pmod: recs('pmod', 10, mod),
      pgen: gens('pgen'),
      inst: recs('inst', 22, p => ({ bag: v.getUint16(p + 20, true) })),
      ibag: recs('ibag', 4, p => ({ gen: v.getUint16(p, true), mod: v.getUint16(p + 2, true) })),
      imod: recs('imod', 10, mod),
      igen: gens('igen'),
    };
    this.shdr = recs('shdr', 46, p => ({
      start: v.getUint32(p + 20, true), end: v.getUint32(p + 24, true),
      sLoop: v.getUint32(p + 28, true), eLoop: v.getUint32(p + 32, true),
      rate: v.getUint32(p + 36, true), pitch: v.getUint8(p + 40), corr: v.getInt8(p + 41),
    }));
    this.pre = {};
    this.list = phdr.slice(0, -1).map((h, i) => ({ name: h.name, bank: h.bank, num: h.num, z0: h.bag, z1: phdr[i + 1].bag, regions: null }));
    for (const p of this.list) { const k = p.bank * 128 + p.num; if (!this.pre[k]) this.pre[k] = p; }
  }

  // バンク/プログラムからプリセットを探す(無ければGM的にフォールバック)
  find(bank, prog) {
    return this.pre[bank * 128 + prog]
      || (bank === 128 ? this.pre[128 * 128] : null)
      || this.pre[prog] || this.pre[0] || this.list[0] || null;
  }

  zones(bags, gens, mods, from, to, last) {
    const z = [];
    for (let b = from; b < to && bags[b + 1]; b++) {
      const m = {};
      for (let g = bags[b].gen; g < bags[b + 1].gen; g++) {
        m[gens[g].op] = gens[g];
        if (gens[g].op === last) break; // instrument / sampleID は最後のジェネレータ
      }
      m.vel = {};
      for (let k = bags[b].mod; k < bags[b + 1].mod && mods[k]; k++) {
        const d = mods[k];
        if (d.dest === 48 && (d.src & 0xFF) === 2) m.vel[d.src + ',' + d.asrc] = d;
      }
      z.push(m);
    }
    return z;
  }

  // プリセット → 演奏領域(region)の配列(初回使用時に構築)
  regions(p) {
    if (p.regions) return p.regions;
    const { pbag, pgen, pmod, inst, ibag, igen, imod } = this.D, out = [];
    const pz = this.zones(pbag, pgen, pmod, p.z0, p.z1, 41);
    const pg = pz.length && !pz[0][41] ? pz.shift() : {};
    for (const z of pz) {
      if (!z[41] || !inst[z[41].s + 1]) continue;
      const ii = z[41].s;
      const iz = this.zones(ibag, igen, imod, inst[ii].bag, inst[ii + 1].bag, 53);
      const ig = iz.length && !iz[0][53] ? iz.shift() : {};
      for (const y of iz) {
        if (!y[53]) continue;
        const I = Object.assign({}, ig, y), P = Object.assign({}, pg, z);
        const rng = op => {
          const a = I[op] || { lo: 0, hi: 127 }, b = P[op] || { lo: 0, hi: 127 };
          return [Math.max(a.lo, b.lo), Math.min(a.hi, b.hi)];
        };
        const [k0, k1] = rng(43), [v0, v1] = rng(44);
        if (k0 > k1 || v0 > v1) continue;
        const g = {};
        for (const op of SF_ADD) g[op] = (I[op] ? I[op].s : (SF_DEF[op] || 0)) + (P[op] ? P[op].s : 0);
        g.mode = I[54] ? I[54].s : 0;
        g.excl = I[57] ? I[57].s : 0;
        g.root = I[58] ? I[58].s : -1;
        const velMods = [
          ...Object.values({ ...SF_VEL_DEF, ...ig.vel, ...y.vel }),
          ...Object.values({ ...pg.vel, ...z.vel }),
        ];
        out.push({ k0, k1, v0, v1, g, velMods, si: I[53].s });
      }
    }
    return (p.regions = out);
  }
}

class Chan {
  constructor() { this.reset(); }
  reset() {
    this.prog = 0; this.bank = 0; this.vol = 100; this.expr = 127; this.pan = 64;
    this.bend = 0; this.range = 2; this.sus = false; this.rpn = [127, 127];
  }
}

// 軽量ミキサー: ノードを作らず、固定上限のボイスを直接足し合わせる
const RATE = 32000, BLOCK = 64, MAXV = 48;
const fall = sec => Math.pow(10, -5 * BLOCK / (Math.max(sec, 0.03) * RATE)); // secで100dB下がる

class Synth {
  constructor(sf) { this.sf = sf; this.ch = Array.from({ length: 16 }, () => new Chan()); this.v = []; this.ons = 0; }
  reset() { this.ch.forEach(c => c.reset()); this.v.length = 0; }

  // type: 0=off 1=on 2=cc 3=pc 4=bend
  event(type, i, a, b, silent) {
    const c = this.ch[i];
    if (type === 1) { if (!silent) this.on(i, a, b); }
    else if (type === 0) { for (const v of this.v) if (v.i === i && v.note === a && !v.off) { v.off = true; if (!c.sus) v.rel = true; } }
    else if (type === 3) c.prog = a;
    else if (type === 4) c.bend = (a - 8192) / 8192;
    else if (a === 0) c.bank = b;
    else if (a === 7) c.vol = b;
    else if (a === 10) c.pan = b;
    else if (a === 11) c.expr = b;
    else if (a === 101) c.rpn[0] = b;
    else if (a === 100) c.rpn[1] = b;
    else if (a === 6) { if (!c.rpn[0] && !c.rpn[1]) c.range = b; }
    else if (a === 64) { c.sus = b >= 64; if (!c.sus) for (const v of this.v) if (v.i === i && v.off) v.rel = true; }
    else if (a === 120 || a === 123) { for (const v of this.v) if (v.i === i) v.off = v.rel = true; }
    else if (a === 121) { c.expr = 127; c.bend = 0; c.sus = false; for (const v of this.v) if (v.i === i && v.off) v.rel = true; }
  }

  on(i, note, vel) {
    if (this.ons >= 12) return; // 1ブロック(2ms)あたりの発音数を制限
    const c = this.ch[i], p = this.sf.find(i === 9 ? 128 : c.bank, c.prog);
    if (!p) return;
    this.ons++;
    for (const v of this.v) if (v.i === i && v.note === note && v.age) v.off = v.rel = true;
    for (const r of this.sf.regions(p)) {
      if (note < r.k0 || note > r.k1 || vel < r.v0 || vel > r.v1) continue;
      const g = r.g, s = this.sf.shdr[r.si], k = 60 - note;
      if (g.excl) for (const v of this.v) if (v.i === i && v.excl === g.excl && v.age) v.off = v.rel = true;
      let att = g[48] * SF_ATTEN_SCALE + g[9] / 2;
      for (const m of r.velMods) att += modCB(m, vel);
      const peak = Math.pow(10, -clamp(att, 0, 1440) / 200);
      const root = g.root >= 0 ? g.root : (s.pitch > 127 ? 60 : s.pitch);
      const ls = s.sLoop + g[2] + g[45] * 32768, le = s.eLoop + g[3] + g[50] * 32768;
      const d = tc(g[33]) * RATE, a = d + Math.max(tc(g[34]), 0.003) * RATE;
      const n = {
        i, note, excl: g.excl, off: false, rel: false, age: 0, lv: 0, amp: 0, z: 0,
        pos: s.start + g[0] + g[4] * 32768, end: s.end,
        loop: (g.mode & 1) && le > ls ? le - ls : 0, le,
        inc: s.rate / RATE * tc((note - root) * g[56] + g[51] * 100 + g[52] + s.corr),
        lp: g[8] < 13500 ? 1 - Math.exp(-2 * Math.PI * Math.min(8.176 * tc(g[8]), RATE / 2) / RATE) : 1,
        peak, d, a, h: a + tc(g[35] + g[39] * k) * RATE,
        dc: fall(tc(g[36] + g[40] * k)), sus: peak * Math.pow(10, -clamp(g[37], 0, 1440) / 200),
        rm: fall(tc(g[38])), pan: g[17] / 500,
      };
      if (this.v.length < MAXV) this.v.push(n);
      else { // 一番静かな音(余韻を優先)と入れ替える
        let q = 0, min = Infinity;
        this.v.forEach((v, j) => { const w = v.rel ? v.lv : v.age ? v.lv + 10 : 20; if (w < min) { min = w; q = j; } });
        this.v[q] = n;
      }
    }
  }

  // 1ブロック分をL,Rのoからoへ足し込む
  block(L, R, o) {
    const pcm = this.sf.pcm, list = this.v;
    this.ons = 0;
    for (let j = list.length - 1; j >= 0; j--) {
      const v = list[j], c = this.ch[v.i];
      const t = (v.age += BLOCK);
      if (v.rel) v.lv *= v.rm;
      else if (t < v.d) v.lv = 0;
      else if (t < v.a) v.lv = v.peak * (t - v.d) / (v.a - v.d);
      else if (t < v.h) v.lv = v.peak;
      else v.lv = Math.max(v.sus, (v.lv || v.peak) * v.dc);
      const cg = c.vol * c.expr / 16129, pan = clamp(v.pan + (c.pan - 64) / 63, -1, 1);
      const target = v.lv * cg * cg / 32768;
      const inc = c.bend ? v.inc * Math.pow(2, c.bend * c.range / 12) : v.inc;
      const gl = Math.cos((pan + 1) * Math.PI / 4), gr = Math.sin((pan + 1) * Math.PI / 4);
      const da = (target - v.amp) / BLOCK, lp = v.lp, loop = v.loop, le = v.le;
      let pos = v.pos, amp = v.amp, z = v.z, dead = false;
      for (let n = o; n < o + BLOCK; n++) {
        if (loop) { while (pos >= le) pos -= loop; }
        else if (pos >= v.end - 1) { dead = true; break; }
        const k = pos | 0, x = pcm[k];
        z += lp * (x + (pcm[k + 1] - x) * (pos - k) - z);
        const y = z * (amp += da);
        L[n] += y * gl; R[n] += y * gr;
        pos += inc;
      }
      v.pos = pos; v.amp = amp; v.z = z;
      if (dead || (v.lv < 1e-4 && (v.rel || t > v.h))) list.splice(j, 1);
    }
  }
}
