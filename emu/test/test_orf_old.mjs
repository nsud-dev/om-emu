// A RAW picture's .ORF on E137, E144 and E148 under control camapp 3 (docs/hle-gaps/4.3.md 4.3.113):
//   orfUnits     (firmware-free) a Bayer handle's block (src/lab/rawframe.mjs blockAt) for the block numbers 0, 1, the
//                count and one more, and one that starts past 2^32: a refusal writes nothing and names the count.
//                rec.mjs raw_points on a file of the lab's own: the ordinary layout is written, and a thumbnail in the
//                file's head, a strip inside the preview or the white-balance data, and one coded from another frame are
//                each refused with both spans, nothing written. What facts-raw.mjs takes for a function's entry, with its limit
//   orfRules     (the image alone) src/fw/facts-raw.mjs srcBayerStill reads the frame this file has for the three.
//                Controls: another stride, another size's half and a second branch are refused by name, a changed
//                opcode is not found
//   orfSession   one session's pictures, read back from the card: RAW, RAW, a JPEG, RAW + JPEG, the clock set, RAW, a
//                JPEG, the lever off and on, RAW. Each .ORF: the firmware's header and names, one strip to the file's
//                end that decodes to S-RAWFRAME's frame, the codec's 14 parameters, the developed picture's corner,
//                the white-balance data 0, the preview decoded; the second RAW picture is the first byte for byte; the
//                dates are the .JPG's. RAW + JPEG: a whole .JPG, no .ORF, and the sentence and the log say which file
//                is missing and why. The session's log replayed on an empty card gives the same files. recRawQueue's
//                controls on the running body, and the codec's limit made too small: the frame uncompressed
//   orfDoubt     the file type's read in doubt (rec.mjs type_doubt), the image the rules read changed: the read of the shot's
//                aspect not found, found twice, by another function. A JPEG and RAW + JPEG's .JPG are byte for byte those of a session
//                with nothing changed, the log and the missing .ORF's line give the reason, and RAW alone is refused with it
//                before anything is written. The limit: reads that answer a JPEG record one with RAW set
//   orfCamapp1   the same card under control camapp 1: playback goes over its pictures, and RAW alone is refused by
//                name with no file
//   orfText      (E144, E148) the settings' text and a shot's frame, which the firmware puts at one address: a backup
//                before and after a RAW picture is the same text and ends at its own end, with the frame's bytes behind
//                it; a RAW picture after a backup and after a load has the first one's strip
//   node emu/test/test_orf_old.mjs [--units] [--rules] [--session] [--doubt] [--text]   (OM_EMU_MODEL=E137 | E144 | E148;
//                                                                         --units any)
import { openVolume } from '../refs/volume.mjs';
import { decodeJpeg } from '../refs/jpeg.mjs';
import { MODEL } from '../src/fw/model.mjs';
import { BOARD } from '../src/fw/board.mjs';
import { decode, packRow } from '../src/dev/ciccodec.mjs';
import { isEntry, recRawQueue, srcBayerStill } from '../src/fw/facts-raw.mjs';
import { callAt, callsTo, callsWhere, isRet } from '../src/fw/facts-scan.mjs';
import { insnLength } from '../src/core/cpu.mjs';
import { RecFile, aspectFill, encoderStream, typeFill } from '../src/lab/rec.mjs';
import { callFrames } from '../src/lab/hle.mjs';
import { handleAddress, rawFrame, thumbAt } from '../src/lab/rawframe.mjs';
import { jpegOfFrame } from '../src/lab/jpeg.mjs';
import { SOURCES, pictureSource } from '../src/lab/sources.mjs';
import { ifd } from './test_raw.mjs';

// the frame (read by hand in the three images) and the names in the file's header; mark: the maker note's first bytes,
// entries where its table begins; corner: the record's fields of the developed picture's left and top, types:
// of the file type and its copy
const FRAME = { stride: 5240, width: 5208, height: 3912, crop: [5184, 3888], bits: 12, format: 263 }, ROW = 8384, STRIP_AT = 1523712;
const BODIES = {
  E137: { make: 'OLYMPUS CORPORATION', model: 'E-M5MarkIII', mark: 'OLYMPUS', entries: 12, corner: [4216, 4220], types: [24816, 24820] },
  E144: { make: 'OM Digital Solutions', model: 'OM-5', mark: 'OM SYSTEM', entries: 16, corner: [6584, 6588], types: [28596, 28600] },
  E148: { make: 'OM Digital Solutions', model: 'OM-5MarkII', mark: 'OM SYSTEM', entries: 16, corner: [6584, 6588], types: [28604, 28608] },
};
const PARAMS = { SepBitNum: 0, ThPred: 5, ImaginVal: 0, Equation: 2, RestCut: 5, ThDiff: 4, ThRunSm: 3, KparaSm: 2, ThKparaSm: 3, KparaRo: 4, ThKparaRo: 7, KparaMax: 15, MaxPrefix: 12, RstLength: 5 };
const TAGS = [0x640, 0x641, 0x642, 0x643, 0x644, 0x645, 0x646, 0x647, 0x648, 0x649, 0x650, 0x651, 0x652, 0x653];
const WB_BYTES = 49152, CORNER = 12, UNSET = '0000:00:00 00:00:00', CLOCK = 1791369000;            // (7 October 2026: a file's name has the month and the day, 0 without a clock)

const tester = () => { const bad = []; let checks = 0; return { bad, ok: (c, what) => { checks++; if (!c) bad.push(what); }, get checks() { return checks; } }; };
const same = (a, b) => a.length === b.length && Buffer.compare(Buffer.from(a.buffer, a.byteOffset, a.length), Buffer.from(b.buffer, b.byteOffset, b.length)) === 0;
const thrown = (f) => { try { return `gave ${JSON.stringify(f())}`; } catch (e) { return String(e?.message ?? e); } };

// a memory of the test's own: words and bytes by address, every address mapped, the writes listed
function memory(words) {
  const at = new Map(), writes = [], put = (a, b) => b.forEach((v, i) => at.set(a + i, v)), le = (v) => [v & 0xff, v >>> 8 & 0xff, v >>> 16 & 0xff, v >>> 24];
  for (const [a, v] of words) put(a, le(v));
  const read = (a, n) => Uint8Array.from({ length: n }, (_, i) => at.get(a + i) ?? 0);
  return { writes, set: (a, v) => put(a, le(v)), read, u32: (a) => { const b = read(a, 4); return (b[0] | b[1] << 8 | b[2] << 16 | b[3] << 24) >>> 0; }, write: (a, b) => { writes.push([a >>> 0, b.length]); put(a >>> 0, b); } };
}
// MM's pool of bank 1 there, of the class bank 0 has, and the lookups that give a handle and the address MM would, in 32 bits
const G0 = { bayer: 1, mm_addr: 2, banks: 0x2000, pool_addr: 0x4000, pool_count: 0x10, src: 0, bits: 12, stride: 20, width: 16, height: 4, crop: [16, 4] }, THUMB = 3, POOL = 0x3000;
function pool(n, { count = 4, block = 0x1000, base = 0xb0000000 } = {}, more = []) {
  const sim = memory([[G0.banks + 8 + 4, POOL], [POOL, 0x3800], [0x3808, G0.pool_addr], [POOL + 8, base], [POOL + 12, block], [POOL + G0.pool_count, count], ...more]);
  const lab = { sim, kernel: { errors: [] }, call: (fn) => ({ d0: fn === G0.mm_addr ? base + block * (n - 1) >>> 0 : 0x100 | n }) };
  return { sim, lab };
}
export function orfUnits() {
  const t = tester(), { ok } = t, hx = (v) => `0x${(v >>> 0).toString(16).padStart(8, '0')}`;
  // (a block that starts below 2^32 and ends past it, 37 of 40, lies outside the DRAM's view as 36 does: nothing is written)
  const far = { base: 0xb8000000, block: 0x1ffec00, count: 40 }, edge = { base: 0xffff0000, block: 0x8008 };
  for (const [n, room, good] of [[0, {}, false], [1, {}, true], [4, {}, true], [5, {}, false], [0, far, false], [36, far, true], [37, far, true], [38, far, false], [2, edge, true], [3, edge, false], [2, { base: 0xffff0000, block: 0x18000 }, false], [1, { base: 0xffffff00, block: 0x10000 }, true]]) {
    const want = (room.base ?? 0xb0000000) + (room.block ?? 0x1000) * (n - 1), all = room.count ?? 4, out = want + 128 > 0xc0000000, what = `block ${n} of ${all} at ${hx(room.base ?? 0xb0000000)}`;
    for (const [name, f] of [['rawFrame', (P) => { const r = rawFrame(P.lab, { id: 1 }, G0); return !!r.outside === out ? r.address : r; }], ['handleAddress', (P) => handleAddress(P.sim, 0x100 | n, G0)], ['thumbAt', (P) => thumbAt(P.lab, { id: 1 }, G0, THUMB).address]]) {
      const P = pool(n, room), said = thrown(() => f(P)), writes = JSON.stringify(P.sim.writes);
      if (good) ok(said === `gave ${want}` && writes === (name === 'rawFrame' && !out ? `[[${want},128]]` : '[]'), `${name}, ${what}: ${said}, ${writes}`);
      else ok(/^S-RAW(FRAME|THUMB): /.test(said) && said.includes(` ${all} blocks`) && writes === '[]', `${name}, ${what} is refused, nothing written, the count named: ${said}, ${writes}`);
    }
  }
  // raw_points (rec.mjs) on a file at FILE of the packet AT, its two records, the codec's run and the shot's frame
  const FILE = 0x10000, FRAME_AT = 0x900000, AT = 0x5000, X = 0x6000, RECS = 0x7000, HEAD = 0x800, PREVIEW = 0x2000, ROOM = 0x4000, WB = 0x100, STRIP = 0x2000, HEADER = PREVIEW + WB, GAP = 0x200, AFTER = HEADER + ROOM + GAP;
  const stream = encoderStream(jpegOfFrame([16, 8, Array.from({ length: 8 }, () => new Uint8Array(32).fill(128))]));
  // (first: the parameter set's hook alone; late: what the codec's run is changed to after it, for the check at the results)
  const file = ({ thumb = FILE + HEAD, room = ROOM, strip = FILE + AFTER - ROOM + room, src = FRAME_AT, limit = STRIP, preview = FILE + PREVIEW, runs = 1, first = false, late = {} } = {}) => {
    const { sim, lab } = pool(1, {}, [[AT + 28, X], [AT + 180, FILE], [0x8000, AT], [RECS, preview], [RECS + 12, 8 << 16 | 16], [RECS + 0x20, thumb], [RECS + 0x20 + 12, 8 << 16 | 16]]);
    sim.write(AT + 41, Uint8Array.of(1)); sim.writes.length = 0;
    const cic = { runs: 0, pending: null, log: [] }, hooks = new Map(), own = lab.call, ran = new Set();
    lab.call = (fn, r) => (fn === 9 ? { d0: room } : own(fn, r));
    Object.assign(sim, { m: { devices: { cic, imgpro: { runs: 0, log: [] } } } });
    Object.assign(lab, { hook: (a, f) => hooks.set(a, f), observe: (a, f) => hooks.set(a, (h, r) => f(lab, r)), passthrough() {}, lt: { current: () => 1 }, nk: { tcb: () => 1 } });
    const E = { packet: 0, area: null, set_call: 10, run: 11, release: 12, id: 100, ctx: 0, base: RECS, size: 0x20, len: 20 };
    const self = { lab, ran, R: { packet: { fields: { pExifParam: 28 } }, jpeg: { image: { addr: 180 } }, exif: { crop: [] } }, image: { task: { id: 1 }, reply: {} }, raw_geometry: () => G0,
      recraw: { points: E, orf: { prev: 40, thumb: 41, preview: PREVIEW, room: 1, room_ctx: 1 }, orf_result: 13, room_fn: 9, header: HEADER, strip: { bytes: STRIP, gap: GAP }, copy: { wb_handle: THUMB, wb_bytes: WB } } };
    RecFile.prototype.raw_points.call(self, X, stream, { id: 1, frame: FRAME_AT }, { encodes: [], replies: [], files: [] });
    const zeros = sim.writes.splice(0);
    // the firmware's order: the codec's start, the parameter set, the run, the results
    cic.runs = runs; cic.pending = { op: 'encode', src, dst: strip, limit };
    const h = { skip_call() {}, finish() {} };
    const at = [], step = (n, r) => { at.push(n); hooks.get(n)(h, r); };
    const said = thrown(() => {
      step(10, { sp: 0x8000 });
      if (first) return 'the parameter set';
      const { runs: again, ...codec } = late;
      cic.runs = again ?? cic.runs; Object.assign(cic.pending, codec);
      step(11, { a0: AT }); step(13, { a0: AT });
      return sim.writes.map(([a]) => a);
    });
    return { said, writes: sim.writes, zeros, last: at.at(-1) };
  };
  const plain = file(), placed = [FILE + PREVIEW, FILE + HEAD];
  ok(plain.zeros.length === 1 && plain.writes.length === 4 && placed.every((a) => plain.writes.some(([b]) => a === b)), `the ordinary layout: the preview and the thumbnail written: ${plain.said}, ${JSON.stringify(plain.zeros)}`);
  const alone = file({ first: true });
  ok(alone.said === 'gave "the parameter set"' && alone.writes.length === 0, `the ordinary layout at the parameter set alone: ${alone.said}, ${JSON.stringify(alone.writes)}`);
  for (const [what, change, re] of [
    ['a thumbnail at the file\'s first byte', { thumb: FILE }, /thumbnail record .* at 0x00010000\.\.0x0001\w{4}, want a picture in 0x0001013a\.\.0x00012000, between/],
    ['a thumbnail over the last byte of the first IFD', { thumb: FILE + 313 }, /thumbnail record .* at 0x00010139\.\./],
    ['a thumbnail that ends in the preview', { thumb: FILE + PREVIEW - 8 }, /thumbnail record .* at 0x00011ff8\.\./],
    ['a preview elsewhere', { preview: FILE + PREVIEW + 16 }, /preview record .* gives the address 0x00012010, want Addr 0x00010000 \+ 8192/],
    ['a preview longer than its room', { room: stream.length - 1 }, new RegExp(`the stream's ${stream.length} bytes, its room ${stream.length - 1}$`)],
  ]) {
    const f = file(change);
    ok(re.test(f.said) && /^S-JPEGENC: /.test(f.said) && f.last === 13 && f.writes.length === 0, `${what} is refused, nothing of the picture written: ${f.said}, ${JSON.stringify(f.writes)}`);
  }
  const fits = file({ room: stream.length });
  ok(fits.writes.length === 4, `(control) a room of the stream's ${stream.length} bytes is enough: ${fits.said}`);
  // the codec's run is checked twice, each check alone: at the parameter set, and at the results where it changed since
  for (const [what, change, re] of [
    ['a strip inside the preview', { dst: FILE + PREVIEW + 0x10 }, /strip goes to 0x00012010\.\.0x00014010, want 0x00016300\.\.0x00018300, behind the preview/],
    ['a strip inside the white-balance data', { dst: FILE + AFTER - GAP - 0x10 }, /strip goes to 0x000160f0\.\.0x000180f0, want 0x00016300/],
    ['a strip from another frame', { src: FRAME_AT + 0x1000 }, /strip is coded from 0x00901000\.\.0x00903000, want the shot's frame 0x00900000\.\.0x00902000/],
    ['a longer limit', { limit: STRIP + 32 }, /strip goes to 0x00016300\.\.0x00018320, want/],
    ['no run of the codec', { runs: 0 }, /0 runs of the RAW codec for the \.ORF at 0x00010000, want 1/],
  ]) {
    const { dst: strip, ...rest } = change;
    for (const [when, n, f] of [['at the parameter set', 10, file({ ...rest, ...(strip === undefined ? {} : { strip }), first: true })], ['at the results', 13, file({ late: change })]]) {
      ok(re.test(f.said) && /^S-JPEGENC: /.test(f.said) && f.last === n && f.writes.length === 0, `${what} is refused ${when}, nothing of the picture written: ${f.said}, ${JSON.stringify(f.writes)}`);
    }
  }
  // a called place right behind a return, or its movm, is an entry; one elsewhere, or that nothing calls, is not. The limit: a
  // return's byte in another instruction's operand looks the same (`mov 0xdf,d0` at 60, whose last byte is at 65)
  const code = (to, bytes = []) => { const c = new Uint8Array(0x100).fill(0xcb); c.set([0xdd, to - 8 & 0xff, 0, 0, 0, 0, 0], 8); bytes.forEach(([a, ...b]) => c.set(b, a)); return c; }, ret = [61, 0xdf, 0, 0];
  ok(isEntry(code(64, [ret]), 64) && isEntry(code(64, [[59, 0xdf, 0, 0, 0xcf, 0xe0]]), 64), 'a called place behind a return, and behind its movm, is an entry');
  ok(!isEntry(code(64), 64) && !isEntry(code(80, [ret]), 64) && !isEntry(code(65, [ret]), 65), '(control) without the return, without a call, and one byte on it is none');
  const operand = [60, 0xfc, 0xcc, 0xdf, 0, 0, 0];
  ok(isEntry(code(65, [operand]), 65) && !isEntry(code(64, [operand]), 64), "(limit) a return's byte inside an immediate passes for a return, three bytes on alone");
  return t;
}

export async function orfRules() {
  const t = tester(), { ok } = t;
  const { loadImage } = await import('../checks/lib/env.mjs');
  const img = loadImage(), S = srcBayerStill(img), B = BODIES[MODEL];
  ok(S && Object.entries(FRAME).every(([k, v]) => String(S[k]) === String(v)) && S.corner.join() === B.corner.join(), `${MODEL}: rec_ImgProCtrl_Src_Bayer's normal still: ${JSON.stringify(S)}`);
  if (!S) return t;
  const change = (f) => { const c = img.slice(); f(c); return c; }, end = S.at + S.len;
  const at = (v) => { for (let p = S.at; p < end; p++) if (img[p] === 0x2c && (img[p + 1] | img[p + 2] << 8) === v) return p; return -1; };
  const half = (() => { for (let p = end; p < end + 40; p++) if (img[p] === 0xfa && img[p + 1] === 0xc0 && (img[p + 2] | img[p + 3] << 8) === FRAME.crop[0] / 2) return p; return -1; })();
  ok(/is no frame: stride 5241/.test(thrown(() => srcBayerStill(change((c) => { c[at(FRAME.stride) + 1] += 1; })))), '(control) an odd stride is refused');
  ok(half > 0 && /is no frame/.test(thrown(() => srcBayerStill(change((c) => { c[half + 2] ^= 2; })))), '(control) half the developed size other than the size\'s half is refused');
  ok(srcBayerStill(change((c) => { c[at(FRAME.width)] = 0x2d; })) === undefined, '(control) another opcode: no such branch');
  return t;
}

const SHOT = [{ type: 'key', id: 's1', action: 'down' }, 600, { type: 'key', id: 's2', action: 'down' }, 700, { type: 'key', id: 's2', action: 'up' }, 60, { type: 'key', id: 's1', action: 'up' }, 2500];
// (the quality is a group, 10: the picture quality and RAW, which the player's SET token does not take. The test gives it
// a token of its own, SET:QUALITY=q,raw, so that it is in the log and the replay sets it at the same place)
const token = (x) => ({ type: 'token', token: x }), quality = (q, raw) => [token(`SET:QUALITY=${q},${raw}`), 300], QUALITY = 10;
function qualityToken(PlaySession) {
  const own = PlaySession.prototype.step;
  if (own.quality) return;
  PlaySession.prototype.step = function (t) { const m = /^SET:QUALITY=(\d),(\d)$/.exec(t); return m ? this.set_group(QUALITY, [+m[1], +m[2]]) : own.call(this, t); };
  PlaySession.prototype.step.quality = true;
}
const RAW = quality(4, 1), JPEG = quality(1, 0), BOTH = quality(1, 1), lever = (value) => ({ type: 'control', op: 'power', value });

async function player(card, more) {
  const { loadImage, loadBlock, loadNand, createHash, scpuEnv } = await import('../checks/lib/env.mjs');
  const { Player } = await import('../src/lab/player.mjs');
  const { PLAYER_PARSER } = await import('../scenarios/session_replay.mjs');
  qualityToken((await import('../src/lab/play.mjs')).PlaySession);
  const { args, env } = more, clock = { wall: 100 };
  const p = new Player({ ...PLAYER_PARSER, no_browser: true, a15: 'on', out: '<out>', no_wait_on_error: true, debug_api: true, ...args },
    { rom: loadImage(), resBlock: loadBlock(), nand: loadNand(), createHash, ...scpuEnv(), wallClock: () => clock.wall, card: { open: () => card, save() {} }, ...env });
  // the inputs given as the page gives them, so that the session's log has them
  const run = (list) => {
    for (const x of list) {
      if (typeof x !== 'number') { p.submit(x); p.tick(); if (p.input_error) throw new Error(`${JSON.stringify(x)}: ${p.input_error}`); continue; }
      for (const end = clock.wall + x / 1000 - 1e-6; clock.wall < end;) { clock.wall += 0.02; for (let i = 0; i < 20; i++) { const n = p.session?.lab.lab_time(); p.tick(); if (!p.session || p.session.lab.lab_time() === n) break; } }
      if (p.error) throw new Error(p.error.message);
    }
  };
  return { p, run };
}
const volume = (card) => openVolume((lba, n) => card.read(lba, n));
// the card's pictures, by name
function pictures(card) {
  const v = volume(card), d = v.find('DCIM'), out = new Map();
  for (const dir of d ? v.list(d).filter((x) => x.dir && !x.name.startsWith('.')) : []) for (const e of v.list(dir)) if (/^P.*\.(JPG|ORF|TIF)$/.test(e.name)) out.set(e.name, Uint8Array.from(v.data(e).subarray(0, e.size)));
  return out;
}

export async function orfSession() {
  const t = tester(), { ok } = t, B = BODIES[MODEL];
  const { SdCard } = await import('../src/lab/sdcard.mjs');
  const { pattern } = await import('../src/lab/rawframe.mjs');
  const card = new SdCard(), { p, run } = await player(card, { args: { idle: 'wall', camapp: '3' } });
  const names = () => [...pictures(card).keys()].sort().join(), used = () => p.stand_ins_in_use(), frame = pattern({ ...FRAME });
  const str = (b, e) => String.fromCharCode(...b.subarray(e.at, e.at + e.n)).replace(/[\0 ]+$/, '');
  const dates = (b, tiff, first) => { const i0 = ifd(b, first, tiff), ex = ifd(b, tiff + i0[0x8769].v, tiff); return [str(b, i0[0x132]), str(b, ex[0x9003]), str(b, ex[0x9004])]; };
  // an .ORF's checks
  const orf = (name, coded = true) => {
    const b = pictures(card).get(name);
    if (!b) { ok(false, `${name} is not on the card (${names()})`); return null; }
    const i0 = ifd(b, 8), ex = ifd(b, i0[0x8769].v), mn = ex[0x927c].at, m = ifd(b, mn + B.entries, mn), ip = ifd(b, mn + m[0x2040].v, mn), v = (k) => ip[k]?.v;
    ok(String.fromCharCode(...b.subarray(0, 4)) === 'IIRO' && str(b, i0[0x10f]) === B.make && str(b, i0[0x110]) === B.model && str(b, { at: mn, n: B.mark.length }) === B.mark, `${name}: the header of ${str(b, i0[0x10f])}, ${str(b, i0[0x110])}`);
    const at = i0[0x111].v, n = i0[0x117].v, strip = b.subarray(at, at + n);
    ok(at === STRIP_AT && at + n === b.length && (coded ? n < frame.length : n === frame.length), `${name}: one strip of ${n} bytes at ${at}, the file has ${b.length}`);
    ok(i0[0x100].v === FRAME.stride && i0[0x101].v === FRAME.height && i0[0x103].v === 1 && v(0x620) === (coded ? 3 : 2) && v(0x614) === FRAME.crop[0] && v(0x615) === FRAME.crop[1], `${name}: ${i0[0x100].v} x ${i0[0x101].v}, developed ${v(0x614)} x ${v(0x615)}, 0x0620 ${v(0x620)}`);
    ok([0x612, 0x613].every((k) => (v(k) & 0xffff) === CORNER), `${name}: the developed picture's left ${v(0x612) & 0xffff} and top ${v(0x613) & 0xffff}`);
    if (coded) {
      const F = { width: FRAME.stride, height: FRAME.height, depth: 12 }, back = new Uint8Array(frame.length);
      let px = null;
      try { px = decode(strip, F, PARAMS); for (let y = 0; y < F.height; y++) packRow(px, y * F.width, back, y * ROW, F.width); } catch (e) { px = e.message; }
      ok(typeof px !== 'string' && same(back, frame), `${name}: the strip decodes to S-RAWFRAME's frame: ${typeof px === 'string' ? px : ''}`);
      ok(thrown(() => { decode(b.subarray(at - 1, at - 1 + n), F, PARAMS); return 'a frame'; }) !== 'gave "a frame"', `${name}: (control) the bytes one before the strip are no stream`);
      ok(TAGS.map(v).join() === Object.values(PARAMS).join() && v(0x654) === 0, `${name}: the coding's tags ${TAGS.map(v)}, 0x0654 ${v(0x654)}`);
    } else ok(same(strip, frame), `${name}: the strip is S-RAWFRAME's frame byte for byte`);
    ok(ip[0x1103].n === WB_BYTES && ip[0x1103].at + WB_BYTES <= STRIP_AT && b.subarray(ip[0x1103].at, ip[0x1103].at + WB_BYTES).every((x) => x === 0), `${name}: the white-balance data, ${ip[0x1103].n} bytes at ${ip[0x1103].at}, are 0`);
    const cs = ifd(b, mn + m[0x2020].v, mn), pv = mn + cs[0x101].v, k = cs[0x102].v;
    let px = null;
    try { px = decodeJpeg(b.subarray(pv, pv + k)); } catch (e) { px = { error: String(e?.message ?? e) }; }
    ok(cs[0x100].v === 1 && px.width > 0 && pv + k <= STRIP_AT, `${name}: the preview, ${k} bytes at ${pv}: ${px.error ?? `${px.width} x ${px.height}`}`);
    return { b, strip, dates: dates(b, 0, 8) };
  };
  const jpg = (name) => {
    const b = pictures(card).get(name);
    let px = null;
    try { px = decodeJpeg(b); } catch (e) { px = { error: String(e?.message ?? e) }; }
    ok(px.width === 1600 && px.height === 1200 && b.at(-2) === 0xff && b.at(-1) === 0xd9, `${name}: a whole JPEG: ${px.error ?? `${px.width} x ${px.height}`}`);
    const tiff = b.findIndex((_, i) => b[i] === 0x45 && b[i + 1] === 0x78 && b[i + 2] === 0x69 && b[i + 3] === 0x66 && b[i + 4] === 0) + 6;
    return { b, dates: dates(b, tiff, tiff + 8) };
  };
  const NEW = ['S-RAWFRAME', 'A-RAWFRAME-1', 'S-RAWTHUMB', 'H-CICINIT', 'S-CIC', 'A-CIC-1', 'A-CIC-2'];
  let doc = null;
  try {
    p.open_session();
    if (p.error) throw new Error(p.error.message);
    run([1500, ...JPEG]);
    ok(NEW.every((n) => !used().includes(n)), `no RAW stand-in is in use before a RAW picture: ${used().filter((n) => NEW.includes(n))}`);
    run([...RAW, ...SHOT]);
    ok(names() === 'P1010001.ORF', `RAW: the card holds ${names()}`);
    const one = orf('P1010001.ORF'), said = pictureSource(used());
    ok(NEW.every((n) => used().includes(n)) && !used().includes('S-NOORF'), `the RAW stand-ins in use: ${used().filter((n) => NEW.includes(n))}`);
    ok(said === SOURCES.raw.exifprm, `the picture's sentence says the .ORF's image data: ${said}`);
    // (the buffer the white-balance data come from, filled with another value: the lab's zeros must be written again)
    const wb = () => p.session.storage.rec.images.at(-1).wb, filled = wb();
    p.session.lab.sim.write(filled.from, new Uint8Array(filled.bytes).fill(0xa5));
    run(SHOT);
    ok(wb().from === filled.from, `the second RAW picture's white-balance buffer is the first's: ${wb().from}, ${filled.from}`);
    const two = orf('P1010002.ORF');
    ok(one && two && same(one.b, two.b), 'the second RAW picture is the first byte for byte');
    run([...JPEG, ...SHOT]);
    ok(names() === 'P1010001.ORF,P1010002.ORF,P1010003.JPG', `a JPEG after them: the card holds ${names()}`);
    const three = jpg('P1010003.JPG'), log = () => p.session.storage.log.filter(([, x]) => /^S-NOORF/.test(x)).map(([, x]) => x);
    ok([one, two, three].every((x) => x?.dates.every((d) => d === UNSET)), `before the clock is set the .ORF and the .JPG hold the same: ${one?.dates} | ${three.dates}`);
    ok(log().length === 0, '(control) nothing said of a missing .ORF');
    run([...BOTH, ...SHOT]);
    ok(names() === 'P1010001.ORF,P1010002.ORF,P1010003.JPG,P1010004.JPG', `RAW + JPEG: the card holds ${names()}, no P1010004.ORF`);
    jpg('P1010004.JPG');
    const missing = /\.ORF .*missing: the lab makes no \.ORF beside a JPEG on this body/;
    ok(log().length === 1 && missing.test(log()[0]) && used().includes('S-NOORF') && missing.test(pictureSource(used())) && pictureSource(used()).endsWith(SOURCES.no_orf), `RAW + JPEG: the log and the sentence name the missing .ORF: ${log()} | ${pictureSource(used()).slice(-170)}`);
    run([token(`CLOCK:${CLOCK}`), 300, ...RAW, ...SHOT, ...JPEG, ...SHOT]);
    const five = orf('PA070005.ORF'), six = jpg('PA070006.JPG'), when = (s) => Date.parse(`${s.slice(0, 10).replaceAll(':', '-')}T${s.slice(11)}Z`) / 1000;
    const gap = five ? when(six.dates[1]) - when(five.dates[1]) : NaN;
    ok(five && five.dates.every((d) => d === five.dates[0]) && gap >= 0 && gap < 60 && when(five.dates[1]) >= CLOCK, `with the clock set both hold the time taken: ${five?.dates} | ${six.dates}`);
    ok(five && same(five.strip, one.strip), 'the RAW picture after a JPEG has the first one\'s strip');
    const before = pictures(card);
    run([lever(0), 400, lever(1), 1500]);
    const after = pictures(card);
    ok(before.size === 6 && [...before].every(([n, b]) => after.has(n) && same(after.get(n), b)), `the lever off and on: the ${before.size} files as they were (${after.size})`);
    run([...RAW, ...SHOT]);
    ok(names().endsWith('P1010004.JPG,P1010007.ORF,PA070005.ORF,PA070006.JPG'), `RAW after it, the clock unset again: the card holds ${names()}`);
    const seven = orf('P1010007.ORF');
    ok(seven && same(seven.strip, one.strip), 'and has the same strip');
    // (the session's log and files so far, for the replay below)
    const finish = p.finish;
    p.finish = (_i, _r, _e, x) => { doc = x.log; };
    p.session_log({ type: 'sessionlog' });
    p.finish = finish;
    const mine = pictures(card);
    // the rule's controls, with the body's own facts from the session
    const { image } = p.session.lab, rec = p.session.storage.rec, E = rec.recraw.points, read = { type: rec.type_at, settings: rec.image.settings }, Q = recRawQueue(image, rec.R, E, read);
    const broken = (f) => { const c = image.slice(); f(c); return thrown(() => recRawQueue(c, rec.R, E, read)); }, off = (a) => a - 0x50000000;
    ok(Q.strip.bytes === frame.length && Q.strip.gap === Math.ceil(Q.copy.table_bytes / 512) * 512 && Q.header === Q.orf.preview + WB_BYTES && Q.copy.wb_bytes === WB_BYTES && Q.corner.of.map(([, x]) => x).join() === B.corner.join() && Q.types.join() === B.types.join(), `${MODEL}: the RAW path's parts: the header area ${Q.header}, ${JSON.stringify(Q.strip)}, ${JSON.stringify(Q.copy)}, ${JSON.stringify(Q.corner)}`);
    ok(/want one$/.test(broken((c) => { const q = c.indexOf(0x2c, off(Q.cic.init)); c[q] = 0x2d; })), '(control) the codec\'s interrupt attach changed is refused');
    ok(/the header table's size at 0x\w+ is rounded by 255 and/.test(broken((c) => { const q = c.findIndex((x, k) => x === 0xfa && c[k + 1] === 0x07 && c[k + 4] === 0xfa && c[k + 5] === 0xc0 && c[k + 6] === 0xff && c[k + 7] === 1 && c[k + 8] === 0xe6 && k > off(Q.copy.strip) - 0x1000 && k < off(Q.copy.strip)); c[q + 7] = 0; })), '(control) the header table\'s size rounded to another unit is refused');
    ok(/fills of the developed picture's corner/.test(broken((c) => {
      const [[id, x]] = Q.corner.of;
      for (let q = 0; q < c.length - 21; q++) if (c[q] === 0x2c && (c[q + 1] | c[q + 2] << 8) === id && c[q + 17] === 0xfa && c[q + 18] === 0x70 && (c[q + 19] | c[q + 20] << 8) === x) c[q + 19] ^= 4;
    })), '(control) the corner\'s left stored elsewhere is refused');
    // every address the lab is given: the calls that name it made to point before the image, past its end, into the code the
    // rule read, and into the middle of a function
    const site = (a) => [off(a) - 7], word = (q) => image[q] | image[q + 1] << 8, [[left, x]] = Q.corner.of;
    const fill = callsTo(image, off(Q.corner.settings)).map((s) => s - 6).filter((q) => image[q] === 0x2c && word(q + 1) === left && image[q + 17] === 0xfa && image[q + 18] === 0x70 && word(q + 19) === x), corner = fill.flatMap((q) => [q + 6, q + 27]);
    const near = (fn, a, back) => callsTo(image, off(fn)).filter((s) => s < off(a) && s >= off(a) - back);
    const rooms = [...callsTo(image, off(Q.room_fn))].filter((s) => s > off(Q.copy.wb) - 0x1000 && s < off(Q.copy.wb));
    const sites = { room_fn: rooms, copy_fn: [Q.copy.strip, Q.copy.wb, Q.copy.table].flatMap(site), wb_handle: near(Q.copy.wb_handle, Q.copy.wb, 0x80), wb_at: near(Q.copy.wb_at, Q.copy.wb, 0x80), table_at: near(Q.copy.table_at, Q.copy.table, 0x20), corner, cic_init: callsTo(image, off(Q.cic.init)) };
    const wrong = { before: -0x1000, past: image.length + 0x1000, inside: off(Q.copy.wb) - 2, middle: off(Q.copy.wb_at) + 3 };
    for (const [name, list] of Object.entries(sites)) for (const [where, to] of Object.entries(wrong)) {
      const said = broken((c) => { for (const s of list) if (c[s] === 0xdd) for (let k = 0; k < 4; k++) c[s + 1 + k] = to - s >> 8 * k; });
      ok(list.length > 0 && list.every((s) => image[s] === 0xdd) && /^recRawQueue: /.test(said) && !/^gave/.test(said), `(control) ${name}'s ${list.length} calls to a place ${where}: ${said.slice(0, 240)}`);
      if (process.env.ORF_SAY) console.log(name, where, list.length, said.slice(0, 200));
    }
    // a called place right behind a jump in the middle of a function is no entry: a jump forward, and one back in a loop
    // that a branch leaves (the first of each in the image)
    const s16 = (q) => word(q) << 16 >> 16, s8 = (q) => image[q] << 24 >> 24, len = (q) => callAt(image, q)?.len ?? insnLength(image[q], image[q + 1]), middle = {};
    for (const e of new Set(callsWhere(image, (to) => isRet(image, to - 3)).map((c) => c.to))) {
      for (let q = e, far = e; q < e + 0x200 && !isRet(image, q); q += len(q)) {
        if (image[q] >= 0xc0 && image[q] < 0xca) far = Math.max(far, q + s8(q + 1));
        if (image[q] === 0xcc && far >= q + 3) middle[s16(q + 1) > 0 ? 'forward' : 'back'] ??= q + 3;
      }
      if (middle.forward && middle.back) break;
    }
    for (const kind of ['forward', 'back']) {
      const said = broken((c) => { for (const s of sites.wb_handle) for (let k = 0; k < 4; k++) c[s + 1 + k] = middle[kind] - s >> 8 * k; });
      ok(middle[kind] > 0 && said === `recRawQueue: the thumbnail's handle is at 0x${(0x50000000 + middle[kind]).toString(16)}, which is no function's entry`, `(control) a called place behind a jump ${kind} in a function: ${said.slice(0, 200)}`);
    }
    // the preview's room, each of its reads that the rule compares (rec_raw_cic_start's and rec_raw_exec's two) from another
    // setting or with another context, and the two records' indexes
    const asks = callsTo(image, off(Q.room_fn)).filter((s) => Math.abs(s - off(Q.copy.wb)) < 0x2000 && image[s - 10] === 0xfc && image[s - 9] === 0xcc && word(s - 8) === Q.orf.room && image[s - 2] === 0x85);
    for (const [what, at] of [['setting', -8], ['context', -1]]) {
      const said = asks.map((s) => broken((c) => { c[s + at] ^= 1; })).filter((x) => /^recRawQueue: the preview's room is the setting \d+, \d+ in rec_raw_cic_start, /.test(x));
      ok(said.length === 3, `(control) the preview's room with another ${what}: ${said.length} refused: ${said[0]?.slice(0, 200)}`);
    }
    for (const [what, op, v] of [['preview', 0xd3, Q.orf.prev], ['thumbnail', 0x40, Q.orf.thumb]]) {
      const q = image.findIndex((x, k) => k >= off(Q.orf_result) && x === 0xfa && image[k + 1] === op && word(k + 2) === v), said = broken((c) => { c[q + 2] ^= 4; });
      ok(q > 0 && q < off(Q.orf_result) + 0x400 && /takes the records of the preview and the thumbnail by the packet's/.test(said), `(control) the ${what}'s record by another index: ${said.slice(0, 200)}`);
    }
    // the file type's two reads, as typeFill gives them on the changed image: one to another function, both to one place;
    // its copy at another field; and the corner's two settings, each another than REC's own fill of the same fields takes
    const T = rec.type_at, typed = (f) => { const c = image.slice(); f(c); return thrown(() => recRawQueue(c, rec.R, E, { ...read, type: typeFill(c) })); };
    const reads = callsTo(image, off(T.quality.fn)).filter((s) => s >= T.from && s < T.from + 0x180 && image[s - 9] === 0xfc && image[s - 8] === 0xcc && [T.quality.id, T.raw.id].includes(word(s - 7)));
    const aim = (list, to) => (c) => { for (const s of list) for (let k = 0; k < 4; k++) c[s + 1 + k] = to - s >> 8 * k; };
    const split = typed(aim(reads.slice(1), off(Q.copy.table_at)));
    ok(reads.length === 2 && T.quality.fn === T.raw.fn && /two settings are read by 0x\w+ and 0x\w+: want one function$/.test(split), `(control) the file type's settings read by two functions: ${reads.length}, ${split.slice(0, 200)}`);
    for (const [where, to] of Object.entries(wrong)) {
      const said = typed(aim(reads, to));
      ok(/^recRawQueue: the read of the file type's settings is at 0x\w+, (outside the image|inside the code|which is no function's entry)/.test(said), `(control) the file type's settings read at a place ${where}: ${said.slice(0, 240)}`);
    }
    const copyAt = image.findIndex((b, q) => q >= T.from && q < T.from + 0x180 && b === 0xfa && image[q + 1] === 0x70 && word(q + 2) === Q.types[1] && image[q + 4] === 0xfc);
    const moved = broken((c) => { c[copyAt + 2] ^= 0x80; });
    ok(copyAt > 0 && /its copy to \+\d+, not 4 bytes on$/.test(moved), `(control) the file type's copy at another field: ${moved.slice(0, 200)}`);
    for (const [side, q] of [['left', fill[0] + 1], ['top', fill[0] + 22]]) {
      const said = broken((c) => { c[q] ^= 0x80; });
      ok(word(q) === Q.corner.of[side === 'left' ? 0 : 1][0] && /REC's own of the same fields .*want one, and the same settings/.test(said), `(control) the corner's ${side} from another setting: ${word(q)}, ${said.slice(0, 240)}`);
    }
    // a second copy of the corner's fill: refused with both places
    const copied = broken((c) => c.set(c.slice(fill[0], fill[0] + 0x30), off(Q.copy.table_at)));
    ok(fill.length === 1 && /^recRawQueue: 2 fills of the developed picture's corner \(\+\d+, \+\d+\) \(0x\w+, 0x\w+\), want one$/.test(copied), `(control) a second fill of the corner is refused with both places: ${copied.slice(0, 200)}`);
    // the codec's limit made too small: the firmware's uncompressed way
    const cic = p.session.lab.sim.m.devices.cic, code = cic.code;
    cic.code = function (r) { return code.call(this, { ...r, limit: 1 << 20 }); };
    run(SHOT);
    cic.code = code;
    ok(cic.log.at(-1).length === null, `the codec reached its limit: ${JSON.stringify(cic.log.at(-1))}`);
    orf('P1010008.ORF', false);
    // a rule that refuses: the message gives its reason, and nothing is recorded
    rec.recraw = { skip: 'a reason of this test' };
    let why = '';
    try { run(SHOT); } catch (e) { why = String(e?.message ?? e); }
    ok(/file type 2 \(RAW\) is not made on this body \(a reason of this test\)/.test(why) && !names().includes('P1010009'), `RAW alone where the RAW path's rule refuses: ${why.slice(0, 240)}`);
    p.close_session();
    // the log replayed on an empty card
    const other = new SdCard(), notes = [];
    const again = (await player(other, { args: { idle: 'off', camapp: '3', replay: 'log/s.json' }, env: { wallClock: () => performance.now() / 1000, readReplay: () => JSON.stringify(doc), note: (x) => notes.push(x) } })).p;
    again.submit({ type: 'control', op: 'quit' });
    again.run();
    const got = pictures(other);
    ok(!again.error && got.size === 7 && [...mine].every(([n, b]) => got.has(n) && same(got.get(n), b)), `the log's replay gives the same ${mine.size} files: ${[...got.keys()]} ${again.error?.message?.slice(0, 200) ?? ''} ${notes.join(' ').slice(0, 300)}`);
  } catch (e) {
    ok(false, `the session stopped: ${String(e?.stack ?? e).slice(0, 1200)}`);
  } finally { try { p.close_session(); } catch { /* closed */ } }
  return { t, card };
}

// (0xb0000000: the settings' text by src/fw/facts-ui.mjs settingsText, and MM's bank 0)
const SHARED = 0xb0000000;
// The image the rules read, changed: {name: [the copy, the reason wanted]}. The code that runs is not touched
export function doubtImages(image) {
  const u16 = (q) => image[q] | image[q + 1] << 8, T = typeFill(image), A = aspectFill(image), off = (a) => a - 0x50000000;
  const change = (f) => { const c = image.slice(); f(c); return c; }, aim = (c, s, to) => { for (let k = 0; k < 4; k++) c[s + 1 + k] = to - s >> 8 * k; };
  // the aspect's read (`mov ID,d0; mov 0,a0; clr d1; call`), its call, and the type's two
  const calls = callsTo(image, off(A.settings)), [form] = calls.map((s) => s - 6).filter((q) => image[q] === 0x2c && u16(q + 1) === A.id && image[q + 15] === 0xfa && u16(q + 17) === A.at);
  const types = callsTo(image, off(T.quality.fn)).filter((s) => s >= T.from && s < T.from + 0x180 && [T.quality.id, T.raw.id].includes(u16(s - 7)));
  // room for a second copy, and a function that answers 0 (`clr d0; retf [],0` behind a return, called with no
  // registers and no frame, as the type's two then are)
  let free = 0;
  for (let n = 0; n < 64; free++) n = image[free] === 0xff ? n + 1 : 0;
  const frames = callFrames(image);
  const zero = image.findIndex((b, q) => b === 0 && image[q + 1] === 0xde && image[q + 2] === 0 && image[q + 3] === 0 && isRet(image, q - 3) && frames.get(q)?.size === 1 && [...frames.get(q).values()][0].join() === '0,0');
  if (!(form > 0) || types.length !== 2 || free >= image.length || zero < 0) throw new Error(`doubtImages: the form ${form}, ${types.length} reads, room ${free}, a function ${zero}`);
  return {
    'not found': [change((c) => { c[form] = 0x2d; }), /the read of its aspect is not found: 0 copies of the setting 12417 /],
    'found twice': [change((c) => c.set(c.slice(form, form + 0x20), free - 48)), /the read of its aspect is not found: 2 copies of the setting 12417 /],
    'by another function': [change((c) => aim(c, form + 6, zero)), /made from settings read by 0x\w+, its aspect from one read by 0x\w+: want one function/],
    'answers a JPEG': [change((c) => types.forEach((s) => { aim(c, s, zero); c.fill(0, s + 5, s + 7); })), /made from settings read by 0x\w+, its aspect from one read by 0x\w+: want one function/],
  };
}
export async function orfDoubt() {
  const t = tester(), { ok } = t, { SdCard } = await import('../src/lab/sdcard.mjs'), LINE = /^S-NOORF: no \.ORF is made in this session, a JPEG is recorded: /;
  // a session: a JPEG, RAW + JPEG, RAW; change: the image the rules read, before the first picture
  const session = async (name, change, last) => {
    const card = new SdCard(), { p, run } = await player(card, { args: { idle: 'wall', camapp: '3' } });
    try {
      p.open_session();
      if (p.error) throw new Error(p.error.message);
      const { lab, storage } = p.session, own = lab.image;
      if (change) lab.image = change(own);
      run([1500, ...JPEG, ...SHOT, ...BOTH, ...SHOT, ...RAW]);
      const said = storage.log.filter(([, x]) => /^S-NOORF/.test(x)).map(([, x]) => x);
      return await last({ p, run, lab, storage, card, own, files: pictures(card), said });
    } catch (e) { ok(false, `${name}: the session stopped: ${String(e?.stack ?? e).slice(0, 900)}`); return null; } finally { try { p.close_session(); } catch { /* closed */ } }
  };
  const names = (m) => [...m.keys()].sort().join(), both = 'P1010001.JPG,P1010002.JPG';
  const plain = await session('nothing changed', null, ({ p, storage, lab, files, said }) => {
    ok(names(files) === both && said.length === 1 && !LINE.test(said[0]) && /missing: the lab makes no \.ORF beside a JPEG on this body$/.test(said[0]), `nothing changed: ${names(files)}, ${said}`);
    // a rule that throws is a reason too
    const { rec } = storage, { why, ...T } = rec.type_at, image = lab.image, type = rec.file_type();
    rec.type_at = T; lab.image = { indexOf() { throw new Error('a throw of this test'); } };
    const again = thrown(() => rec.file_type());
    lab.image = image;
    ok(why === null && type === 2 && again === 'gave 2' && /is not found: a throw of this test$/.test(T.why), `the aspect's rule throwing: ${again}, ${T.why}`);
    ok(!p.error, 'and the session runs on');
    return files;
  });
  if (!plain) return t;
  for (const name of ['not found', 'found twice', 'by another function', 'answers a JPEG']) {
    let want = null;
    await session(name, (image) => { const [c, re] = doubtImages(image)[name]; want = re; return c; }, ({ p, run, lab, storage, card, files, said }) => {
      const what = `the aspect's read ${name}`, zero = name === 'answers a JPEG';
      ok(names(files) === both && same(files.get('P1010001.JPG'), plain.get('P1010001.JPG')) && same(files.get('P1010002.JPG'), plain.get('P1010002.JPG')), `${what}: the JPEG and RAW + JPEG's .JPG are the ones with nothing changed: ${names(files)}`);
      ok(said.filter((x) => LINE.test(x) && want.test(x)).length === 1, `${what}: one line in the log: ${said}`);
      if (!zero) ok(said.length === 2 && /its \.ORF is missing: the lab makes no \.ORF beside a JPEG on this body; and /.test(said[1]) && want.test(said[1]), `${what}: the missing .ORF's line gives the reason: ${said[1]}`);
      const { rec } = storage, cic = lab.sim.m.devices.cic, state = () => [card.writes, storage.files.length, rec.images.length, cic.runs].join(), before = state(), frame = lab.sim.read(SHARED, 0x10000).slice();
      let why = '';
      try { run(SHOT); } catch (e) { why = String(e?.message ?? e); }
      if (zero) ok(why === '' && names(pictures(card)) === `${both},P1010003.JPG`, `(limit) the type's reads answering a JPEG, RAW set: ${names(pictures(card))} ${why}`);
      else ok(/a picture of the file type 2 \(RAW\) is not made on this body \(/.test(why) && want.test(why) && state() === before && same(lab.sim.read(SHARED, 0x10000), frame) && names(pictures(card)) === both, `${what}: RAW alone is refused with the reason, nothing written: ${why.slice(0, 330)}; ${before}, ${state()}`);
      return p;
    });
  }
  return t;
}

export async function orfCamapp1(card) {
  const t = tester(), { ok } = t, { p, run } = await player(card, { args: { idle: 'wall', camapp: '1' } });
  const key = (id) => [{ type: 'key', id, action: 'down' }, 120, { type: 'key', id, action: 'up' }, 1500], before = [...pictures(card).keys()].sort();
  try {
    p.open_session();
    if (p.error) throw new Error(p.error.message);
    run([1500, ...key('play')]);
    const at = [], look = () => { const s = p.session.status(); at.push(`${s.gui_name}`); };
    look();
    for (let i = 0; i < 3; i++) { run(key('left')); look(); }
    if (process.env.ORF_SAY) console.log(at.join(' | '), used(p));
    ok(at.every((x) => /^SS_PLAY_SINGLE\//.test(x)), `${MODEL}, control camapp 1: playback over the card's .ORF and .JPG files: ${at.join(', ')}`);
    run(key('play'));
    let why = '';
    try { run([...RAW, ...SHOT]); } catch (e) { why = String(e?.message ?? e); }
    ok(/a picture of the file type 2 \(RAW\) is not made on this body/.test(why) && [...pictures(card).keys()].sort().join() === before.join(), `${MODEL}, control camapp 1: RAW alone is refused by name and records nothing: ${why.slice(0, 220)}`);
  } catch (e) {
    ok(false, `the session stopped: ${String(e?.stack ?? e).slice(0, 900)}`);
  } finally { try { p.close_session(); } catch { /* closed */ } }
  return t;
}
const TEXT_BODIES = ['E144', 'E148'];
export async function orfText() {
  const t = tester(), { ok } = t, { SdCard } = await import('../src/lab/sdcard.mjs'), { Debugger } = await import('../src/debug/debugger.mjs');
  const { sessionSettext } = await import('../src/debug/live.mjs'), { settingsText } = await import('../src/fw/facts.mjs'), { pattern } = await import('../src/lab/rawframe.mjs');
  const card = new SdCard(), { p, run } = await player(card, { args: { idle: 'wall', camapp: '3' } });
  const text = (q) => { const { lab } = p.session; return sessionSettext(p.session, Debugger.attach(lab.sim, { lab }), q); };
  const strip = (name) => { const b = pictures(card).get(name); if (!b) return null; const i0 = ifd(b, 8); return b.subarray(i0[0x111].v, i0[0x111].v + i0[0x117].v); };
  const mem = (n) => p.session.lab.sim.read(SHARED, n);
  try {
    p.open_session();
    if (p.error) throw new Error(p.error.message);
    run([1500, ...RAW]);
    const clean = text({ save: ['current'] }).text;
    run(SHOT);
    const { raw } = p.session.storage.rec.images.at(-1), frame = pattern({ ...FRAME }), one = strip('P1010001.ORF');
    ok(settingsText(p.session.lab.image).buffer[0] === SHARED && raw.address === SHARED && same(mem(frame.length), frame), `the text's buffer and the shot's frame are at ${raw.address.toString(16)}`);
    ok(one && same(packed(one, frame.length), frame), 'a RAW picture after a backup: the strip decodes to the frame');
    const after = text({ save: ['current'] }).text, n = after.length, b = mem(n + 0x1000);
    ok(after === clean && n > 0 && String.fromCharCode(...b.subarray(0, 64)) === after.slice(0, 64), `a backup after a RAW picture: ${n} bytes, as the one before it (${clean.length})`);
    ok(b.subarray(n + 0x100).some((x) => x !== 0) && same(b.subarray(n + 0x100), frame.subarray(n + 0x100, n + 0x1000)), "the frame's bytes go on behind the text, and none of them is in it");
    run(SHOT);
    const two = strip('P1010002.ORF');
    ok(two && same(two, one), 'the next RAW picture has the same strip');
    // (the lab puts the memory back after the camera's reader has run, so the bytes are looked at as they are written)
    const { m } = p.session.lab.sim, write = m.dbgWrite, put = [];
    m.dbgWrite = function (a, bytes, ...more) { if (a >>> 0 === SHARED) put.push(Uint8Array.from(bytes)); return write.call(this, a, bytes, ...more); };
    let loaded;
    try { loaded = text({ load: after }); } finally { m.dbgWrite = write; }
    const own = put.find((x) => x.length > n);
    ok(own?.length === n + 1 && own[n] === 0 && String.fromCharCode(...own.subarray(n - 64, n)) === after.slice(-64), `the text is written with a zero after its ${n} bytes: ${put.map((x) => x.length)}`);
    ok(loaded.result === 'done' && loaded.not_taken.length === 0 && text({ save: ['current'] }).text === clean, `the text loaded over the frame: ${loaded.result}, ${loaded.not_taken}`);
    // the longest text is the DRAM behind the buffer's start less the zero: with the DRAM's end made to fall n bytes behind the
    // start a text of n bytes is refused, with n + 1 it is loaded
    const size = BOARD.dram_size, whole = text({ save: ['all'] }).text, k = whole.length;
    const room = (bytes) => { BOARD.dram_size = SHARED - 0xa0000000 + bytes; try { return thrown(() => text({ load: whole }).result); } finally { BOARD.dram_size = size; } };
    const short = room(k), enough = room(k + 1);
    ok(SHARED + 0x8000000 === 0xa0000000 + size && short.includes(`a text of ${k} bytes is over the camera's buffer (${k} of its`) && enough === 'gave "done"', `a text of ${k} bytes needs one more: ${short}, ${enough}`);
    run([...RAW, ...SHOT]);
    const three = strip('P1010003.ORF');
    ok(three && same(three, one) && same(strip('P1010001.ORF'), one), 'and the RAW picture after it too; the first file is as it was');
  } catch (e) {
    ok(false, `the session stopped: ${String(e?.stack ?? e).slice(0, 900)}`);
  } finally { try { p.close_session(); } catch { /* closed */ } }
  return t;
}
function packed(strip, bytes) {
  const back = new Uint8Array(bytes), w = FRAME.stride, px = decode(strip, { width: w, height: FRAME.height, depth: 12 }, PARAMS);
  for (let y = 0; y < FRAME.height; y++) packRow(px, y * w, back, y * ROW, w);
  return back;
}
const used = (p) => p.stand_ins_in_use().filter((x) => /PLAY/.test(x)).join(' ');

if (import.meta.url === `file://${process.argv[1]}`) {
  const units = process.argv.includes('--units');
  if (!BODIES[MODEL] && !units) throw new Error(`${MODEL}: E137, E144 or E148`);
  const all = !['--units', '--rules', '--session', '--doubt', '--text'].some((x) => process.argv.includes(x));
  let fail = 0;
  const say = (name, r) => { console.log(`${name}: ${r.checks - r.bad.length}/${r.checks}`); r.bad.forEach((x) => console.log('  ', x)); fail += r.bad.length; };
  if (all || units) say('the .ORF\'s layout and the RAW frame\'s block', orfUnits());
  if (all || process.argv.includes('--rules')) say(`the RAW frame's rule (${MODEL})`, await orfRules());
  if (all || process.argv.includes('--session')) {
    const { t, card } = await orfSession();
    say(`a RAW picture's .ORF under control camapp 3 (${MODEL})`, t);
    say(`the card under control camapp 1 (${MODEL})`, await orfCamapp1(card));
  }
  if (all || process.argv.includes('--doubt')) say(`the file type's read in doubt (${MODEL})`, await orfDoubt());
  if (TEXT_BODIES.includes(MODEL) && (all || process.argv.includes('--text'))) say(`a RAW picture and the settings' text (${MODEL})`, await orfText());
  process.exit(fail ? 1 : 0);
}
