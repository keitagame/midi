// 音の合成はすべてこのWorkerで行う
importScripts('sf2.js');
const LEN = RATE - RATE % BLOCK; // 約1秒
let sf = null, synth = null, song = null, idx = 0, time = 0, id = 0;

function feed(until, silent) {
  const { t, d } = song;
  for (; idx < t.length && t[idx] <= until; idx++) {
    const x = d[idx];
    synth.event(x >>> 28, (x >>> 24) & 15, (x >>> 8) & 0x3FFF, x & 127, silent);
  }
}

onmessage = ({ data: m }) => {
  if (m.sf) {
    try {
      const next = new SF2(m.sf), names = {};
      for (const k in next.pre) names[k] = next.pre[k].name;
      sf = next; synth = new Synth(sf);
      postMessage({ sf: { name: sf.name, count: sf.list.length, names }, req: m.req, label: m.label });
    } catch (e) { postMessage({ err: e.message, req: m.req }); }
  } else if (m.song) song = m.song;
  else if (m.start !== undefined) {
    id = m.id; time = m.start; idx = 0;
    synth.reset(); feed(time, true);
  } else if (m.need === id) {
    const L = new Float32Array(LEN), R = new Float32Array(LEN), at = time, step = BLOCK / RATE;
    for (let o = 0; o < LEN; o += BLOCK) { feed(time, false); synth.block(L, R, o); time += step; }
    postMessage({ id, at, L, R }, [L.buffer, R.buffer]);
  }
};
