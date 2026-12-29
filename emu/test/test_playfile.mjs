#!/usr/bin/env node
// S-PLAYVIEW's picture without the native play module (src/lab/playpic.mjs, src/lab/camapp.mjs play_show, src/lab/play.mjs
// scene_playview; docs/hle-gaps/4.8.md 4.8.53): a file of the card, decoded, whoever put it there.
//   playFileUnits    (firmware-free) the Orientation and the exposure read, the YC frame against refs/jpeg.mjs's decode in three
//                    samplings, the turns, one decode while the file stays the same, the reasons for no picture
//   playFileSession  control camapp 1 on the body of OM_EMU_MODEL, without S-SCENE's live view: a picture taken in an
//                    earlier session on the same card and six copied onto it, each on the display in PLAY and in INFO's
//                    detail view. The picture expected there is this file's: refs/jpeg.mjs's decode, turned by
//                    refs/exif.mjs's Orientation, in the display's 3:2 (or INFO's box), between bars. The controls are
//                    the same comparison with the picture turned otherwise and with another file. Then the same files in
//                    the index view's cells, INFO's box again behind it, and the turned one at two times. Before it the
//                    arrows with no picture on the card, and the sizes INFO reads for pictures nothing has shown yet;
//                    after it, where PER_ROTATE runs, shots with the camera on its side: the file's Orientation says
//                    so, and PLAY shows them as taken, and upright with the camera level
//                    raw: the same session with each copied file as the preview of a raw file (rawFile), whose own
//                    Orientation and size are the ones that count; then a session with a damaged raw file and a JPEG under
//                    a RAW picture's name: grey in PLAY, with the reason, and in the index view, and a file changed on the
//                    card while the session runs. camapp: '3' for E118, E120 and E122, whose play module the lab answers there too
//   node emu/test/test_playfile.mjs --units | [--raw] [--camapp3] [--out DIR]   (the session; DIR: every frame compared, as a PNG)
import { createHash } from 'node:crypto';
import fs from 'node:fs';
import { cameraPhoto } from '../web/photo.mjs';
import { decodeJpeg } from '../refs/jpeg.mjs';
import { readExif, jpegSegments } from '../refs/exif.mjs';
import { exifOrientation, exifExposure, rawPreview, jpegFrame, turnFrame, cellSize, PlayPictures } from '../src/lab/playpic.mjs';
import { encodeJpeg } from './test_playphoto.mjs';
import { buildMov, screenOf, thumbOf } from './test_playmovie.mjs';
import { SdCard } from '../src/lab/sdcard.mjs';
import { cardDevice } from '../src/lab/cardfs.mjs';

// a picture no turn or mirror maps on itself: Y a ramp in x and y with a bright corner upper left and a dark one upper
// right, on squares of 32 pixels; Cb a ramp in y, Cr one in x
export function cornerPicture(w, h) {
  const Y = new Uint8Array(w * h), cb = new Uint8Array(w * h), cr = new Uint8Array(w * h);
  for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) {
    const i = y * w + x, u = x / w, v = y / h, corner = v < 0.25 ? (u < 0.25 ? 235 : u > 0.75 ? 30 : 0) : 0;
    Y[i] = corner || 60 + Math.round(100 * u + 40 * v) + (((x >> 5) + (y >> 5)) & 1) * 12;
    cb[i] = 90 + Math.round(76 * v); cr[i] = 90 + Math.round(76 * u);
  }
  return [Y, cb, cr];
}
// the file with another Orientation (web/photo.mjs writes 1, a SHORT in IFD0)
function withOrientation(bytes, n) {
  const b = Uint8Array.from(bytes), le = b[12] === 0x49, tag = le ? [0x12, 1, 3, 0] : [1, 0x12, 0, 3];
  const at = b.findIndex((_, i) => i > 12 && tag.every((v, k) => b[i + k] === v));
  b[at + 8 + (le ? 0 : 1)] = n;
  if (at < 0 || readExif(b).ifd0.get(0x112) !== n) throw new Error('withOrientation: no Orientation in the file');
  return b;
}
// the file called progressive, which no baseline decoder takes: its SOF0 a SOF2
function progressive(bytes) { const b = Uint8Array.from(bytes); b[jpegSegments(b).find((s) => s.marker === 0xC0).at + 1] = 0xC2; return b; }
// a raw file as the cameras lay its tags out: IFD0 with the Orientation and the Exif IFD, its maker note (head: whose, and
// where its IFD starts), there the CameraSettings (0x2020: the preview's valid, start and length) and the ImageProcessing
// (0x2040: the picture's size), then the preview, then image data no one reads here. more: tags given otherwise
export function rawFile(jpeg, orientation, [w, h], { le = true, head = 'OM SYSTEM\0\0\0', valid = 1, more = {}, data = 64 } = {}) {
  const NOTE = 60, at = head.length + 4, cam = at + 30, img = cam + 42, pre = img + 30, b = new Uint8Array(NOTE + pre + jpeg.length + data).fill(0x55), v = new DataView(b.buffer);
  const text = (o, t) => [...t].forEach((c, k) => { b[o + k] = c.charCodeAt(0); });
  const ifd = (o, rows) => { v.setUint16(o, rows.length, le); rows.forEach(([tag, type, n, x], k) => { const e = o + 2 + 12 * k; v.setUint16(e, tag, le); v.setUint16(e + 2, type, le); v.setUint32(e + 4, n, le); if (type === 3) { v.setUint32(e + 8, 0, le); v.setUint16(e + 8, x, le); } else v.setUint32(e + 8, x, le); }); v.setUint32(o + 2 + 12 * rows.length, 0, le); };
  text(0, le ? 'II' : 'MM'); v.setUint16(2, 0x4F52, le); v.setUint32(4, 8, le);
  ifd(8, [[0x112, 3, 1, orientation], [0x8769, 4, 1, 38]]);
  ifd(38, [[more.note ?? 0x927C, 7, pre + jpeg.length, NOTE]]);
  text(NOTE, head + (le ? 'II' : 'MM')); v.setUint16(NOTE + at - 2, 4, le);
  ifd(NOTE + at, [[more.camera ?? 0x2020, 13, 1, cam], [0x2040, 13, 1, img]]);
  ifd(NOTE + cam, [[0x100, 4, 1, valid], [0x101, 4, 1, more.start ?? pre], [0x102, 4, 1, jpeg.length]]);
  ifd(NOTE + img, [[0x614, 4, 1, w], [0x615, 4, 1, h]]);
  b.set(jpeg, NOTE + pre);
  return b;
}
const photo = (w, h, s) => cameraPhoto(encodeJpeg(w, h, cornerPicture(w, h), s, 4), { date: '2026:12:23 10:20:30' }).bytes;
// clockwise quarter turns that show an Orientation upright (CP-3451 4.6.4), and a decoded picture's pixel [Y, Cb, Cr]
// at (u, v), each 0 .. 1 of the picture turned by q
const UPRIGHT = { 1: 0, 6: 1, 3: 2, 8: 3 };
// the bodies whose firmware has no PER_ROTATE for the lab to run (no fact acc): no camera on its side there
const NO_ROTATE = new Set(['E118', 'E120', 'E122', 'E125', 'E130', 'E133', 'E134']);
export function pixelAt(d, q, u, v) {
  const [a, b] = q === 0 ? [u, v] : q === 1 ? [v, 1 - u] : q === 2 ? [1 - u, 1 - v] : [1 - v, u];
  return d.components.map((c) => c.samples[Math.min(c.height - 1, Math.floor(b * c.height)) * c.width + Math.min(c.width - 1, Math.floor(a * c.width))]);
}

export function playFileUnits() {
  const bad = [];
  let checks = 0;
  const ok = (cond, what) => { checks++; if (!cond) bad.push(what); }, J = JSON.stringify;
  const base = photo(96, 64, [2, 2]), plain = encodeJpeg(96, 64, cornerPicture(96, 64), [2, 1], 4);
  // the Orientation, in both byte orders; no header, no tag, a cut segment
  const app1 = (tiff) => Uint8Array.of(0xFF, 0xD8, 0xFF, 0xE1, 0, 8 + tiff.length, 0x45, 0x78, 0x69, 0x66, 0, 0, ...tiff, 0xFF, 0xDA, 0, 2);
  const MM = [0x4D, 0x4D, 0, 42, 0, 0, 0, 8, 0, 1, 1, 0x12, 0, 3, 0, 0, 0, 1, 0, 6, 0, 0, 0, 0, 0, 0], II = [0x49, 0x49, 42, 0, 8, 0, 0, 0, 1, 0, 0x12, 1, 3, 0, 1, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0];
  const got = [app1(MM), app1(II), plain, app1(MM.with(11, 0x13)), app1(MM).subarray(0, 24), Uint8Array.of(0xFF, 0xD8), withOrientation(base, 3)].map(exifOrientation);
  ok(J(got) === '[6,8,1,1,1,1,3]', `the Orientations read: ${J(got)}`);
  // behind fill bytes and behind segments that are no APPn, as refs/exif.mjs reads it
  const lead = (bytes, ...more) => Uint8Array.of(0xFF, 0xD8, ...more, ...bytes.subarray(2)), COM = [0xFF, 0xFE, 0, 5, 0x61, 0x62, 0x63], DQT = [0xFF, 0xDB, 0, 67, ...new Array(65).fill(1)];
  const behind = [[0xFF], [0xFF, 0xFF, 0xFF], COM, DQT, [0xFF, ...COM, 0xFF]].map((more) => lead(withOrientation(base, 6), ...more));
  ok(behind.every((b) => exifOrientation(b) === 6 && readExif(b).ifd0.get(0x112) === 6 && decodeJpeg(b).width === 96), `behind fill bytes, COM and DQT: ${J(behind.map(exifOrientation))}`);
  // the exposure in the Exif IFD, in both byte orders; without the IFD, a zero denominator, a segment cut before the values
  const exposed = (le, time = [8, 10]) => {
    const n = (v, k) => { const b = Array.from({ length: k }, (_, i) => v >>> 8 * i & 255); return le ? b : b.reverse(); };
    const entry = (tag, type, v) => [...n(tag, 2), ...n(type, 2), ...n(1, 4), ...(type === 3 ? [...n(v, 2), 0, 0] : n(v, 4))];
    return app1([...(le ? [0x49, 0x49] : [0x4D, 0x4D]), ...n(42, 2), ...n(8, 4), ...n(1, 2), ...entry(0x8769, 4, 26), ...n(0, 4),
      ...n(4, 2), ...entry(0x829A, 5, 80), ...entry(0x829D, 5, 88), ...entry(0x8827, 3, 250), ...entry(0x9204, 10, 96), ...n(0, 4), ...[...time, 56, 10, -7, 10].flatMap((v) => n(v, 4))]);
  };
  const full = J({ time: [8, 10], f_number: [56, 10], bias: [-7, 10], iso: 250 }), empty = J({ time: null, f_number: null, bias: null, iso: null });
  const ex = [exposed(true), exposed(false), plain, app1(MM), exposed(true, [8, 0]), exposed(true).subarray(0, 95)].map((b) => J(exifExposure(b)));
  ok(ex[0] === full && ex[1] === full && ex[2] === empty && ex[3] === empty && ex[4] === J({ ...JSON.parse(full), time: null }) && ex[5] === J({ ...JSON.parse(empty), iso: 250 })
    && [true, false].every((le) => { const r = readExif(exposed(le)).exif; return J([r.get(0x829A), r.get(0x829D), r.get(0x9204), r.get(0x8827)]) === J([[8, 10], [56, 10], [-7, 10], 250]); }), `the exposures read: ${ex.join(' ')}`);
  // the frame: every pixel's Y, and the pair's Cb and Cr of its even pixel; an odd width
  for (const [w, h, s] of [[96, 64, [1, 1]], [96, 64, [2, 1]], [96, 64, [2, 2]], [97, 65, [2, 2]]]) {
    const d = decodeJpeg(encodeJpeg(w, h, cornerPicture(w, h), s, 4)), [fw, fh, rows] = jpegFrame(d), [Y, Cb, Cr] = d.components;
    let off = 0;
    for (let y = 0; y < fh; y++) for (let x = 0; x < fw; x++) {
      const e = x & ~1, c = (p) => p.samples[Math.floor(y / s[1]) * p.width + Math.floor(e / s[0])];
      if (rows[y][2 * x] !== Y.samples[y * w + x] || rows[y][2 * e + 1] !== c(Cb) || rows[y][2 * e + 3] !== c(Cr)) off++;
    }
    ok(fw === (w & ~1) && fh === h && !off, `${w} x ${h}, sampling ${s}: a frame of ${fw} x ${fh}, ${off} pixels differ`);
  }
  // the turns, against the pixel each takes; a grey file; four quarters are none
  const d = decodeJpeg(encodeJpeg(96, 64, cornerPicture(96, 64), [1, 1], 4)), frame = jpegFrame(d);
  for (const q of [0, 1, 2, 3]) {
    const [w, h, rows] = turnFrame(frame, q);
    let off = 0;
    for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) if (rows[y][2 * x] !== pixelAt(d, q, (x + 0.5) / w, (y + 0.5) / h)[0]) off++;
    ok(J([w, h]) === J(q & 1 ? [64, 96] : [96, 64]) && !off, `${q} quarter turns: ${w} x ${h}, ${off} luma samples differ`);
  }
  const grey = jpegFrame({ width: 2, height: 1, components: [{ width: 2, height: 1, samples: Uint8Array.of(7, 9) }] });
  ok(J([...grey[2][0]]) === '[7,128,9,128]', `a file of Y alone: ${J([...grey[2][0]])}`);
  // the file: decoded once while the card has the same bytes; the reasons
  const card = { bytes: withOrientation(base, 6) }, pictures = new PlayPictures({ storage: null, picture_frame: () => 'own' });
  const none = pictures.shown({ number: 1 }, false, 1), own = pictures.shown({ number: 1, release: 2, size: [4, 2] }, false, 1);
  ok(!none.frame && /no file/.test(none.why) && own.frame === 'own' && /no file/.test(own.why), `no card: ${J(none)}, a capture ${J(own)}`);
  pictures.read = () => card.bytes;
  const img = { path: 'A:\\DCIM\\100OMSYS\\P1010001.JPG' }, size = (pose) => pictures.shown(img, false, pose).frame?.slice(0, 2);
  const sizes = [size(1), size(6), size(3), size(null)];
  ok(J(sizes) === '[[64,96],[96,64],[64,96],[96,64]]' && pictures.decodes === 1, `Orientation 6 with the camera at 1, 6, 3 and no turning: ${J(sizes)}, ${pictures.decodes} decode`);
  // a page's cells: each file decoded once for its cell, the picture turned and in its shape; a file changed; no scene
  const files = { A: withOrientation(base, 6), B: base }, page = new PlayPictures({ storage: null, picture_frame: (v, size) => [...size, v] });
  page.read = (path) => files[path] ?? null;
  const cell = (path, more = {}, view = false) => page.cell({ path, ...more }, view, 1, [60, 40], 1), draw = () => [cell('A'), cell('B')].map((c) => [c.size, c.frame.slice(0, 2)]);
  const drawn = [draw(), draw()].map(J), upright = turnFrame(jpegFrame(decodeJpeg(files.A)), 1)[2], [cw, ch, small] = cell('A').frame;
  ok(drawn[0] === '[[[96,64],[26,40]],[[96,64],[60,40]]]' && drawn[1] === drawn[0] && page.decodes === 2, `two cells drawn twice: ${drawn}, ${page.decodes} decodes`);
  ok(small.every((r, y) => Array.from({ length: cw }, (_, x) => r[2 * x] === upright[Math.floor((y + 0.5) * 96 / ch)][2 * Math.floor((x + 0.5) * 64 / cw)]).every(Boolean)), 'a cell\'s samples are the turned picture\'s nearest');
  files.B = photo(64, 96, [2, 2]);
  const changed = cell('B'), scene = cell('C', { release: 1, size: [96, 64] }, 'own'), dark = cell('C', { release: 1, size: [96, 64] });
  ok(J(changed.frame.slice(0, 2)) === '[26,40]' && page.decodes === 3 && J(scene.frame) === '[60,40,"own"]' && !dark.frame && !!dark.why, `another file, a scene, none: ${J([changed.frame.slice(0, 2), scene, dark])}`);
  // on a card: a page drawn again reads no file while no sector changed, a movie's neither; a sector written by the camera,
  // by the lab's own writer or erased, and another card, make each read again, a file that is the same decoded no more
  {
    const grey12 = new Array(12).fill([90, 120, 130]), mov = buildMov({ thumb: thumbOf(grey12), screen: screenOf(grey12), frames: 30 }), kept = { A: base, M: mov }, card = new SdCard(), storage = { card };
    const list = new PlayPictures({ storage, picture_frame: () => null }); let reads = 0;
    list.read = (path) => { reads += 1; return kept[path]?.slice() ?? null; };
    const page2 = () => { reads = 0; const c = [{ path: 'A' }, { path: 'M', kind: 4 }].map((i) => list.cell(i, false, 1, [60, 40], 1)); return [reads, c]; };
    const [r1, first] = page2(), d1 = list.decodes, [r2, again] = page2();
    ok(r1 === 2 && r2 === 0 && first.every((c, i) => c.frame && c === again[i]), `a page on a card drawn twice: ${r1}, then ${r2} files read (${first.map((c) => c.why ?? 'drawn')})`);
    const sector = new Uint8Array(512).fill(1);
    const after = [() => card.writeSector(9, sector), () => cardDevice(card).write(9, new Uint8Array(512).fill(2)), () => { card.state = 'tran'; for (const [c, a] of [[32, 9], [33, 9], [38, 0]]) card.exec(c, a); }, () => { storage.card = new SdCard(); }].map((f) => { f(); return [page2()[0], page2()[0]]; });
    ok(J(after) === '[[2,0],[2,0],[2,0],[2,0]]' && list.decodes === d1, `after a sector written, one of the lab's writer, one erased, another card: ${J(after)} files read, ${list.decodes - d1} decoded again`);
    kept.A = photo(64, 96, [2, 2]); storage.card.writeSector(9, sector);
    ok(J(page2()[1][0].size) === '[64,96]' && list.decodes === d1 + 1, 'a file changed on the card is drawn new');
    // the movie shown, asked for by the view and the player: read and parsed once
    reads = 0; const [m1, m2] = [list.movie({ path: 'M' }), list.movie({ path: 'M' })];
    ok(m1 === m2 && m1.movie && reads <= 1, `the movie shown, asked twice: ${reads} reads`);
  }
  ok(J([cellSize([1600, 1200], [172, 129], 1), cellSize([1600, 1200], [344, 129], 0.5), cellSize([1200, 1600], [172, 129], 0.75)]) === '[[172,129],[344,129],[130,129]]', `cells on square, half and three quarter pixels: ${J([cellSize([1600, 1200], [172, 129], 1), cellSize([1600, 1200], [344, 129], 0.5), cellSize([1200, 1600], [172, 129], 0.75)])}`);
  // a raw file whose preview has the picture's shape, and one whose has not: a capture then keeps the lab's frame
  const shapes = [[192, 128], [191, 128], [192, 144]].map((n) => { card.bytes = rawFile(base, 1, n); return pictures.shown(img, false, 1); });
  const kept = pictures.shown({ ...img, release: 2, size: [4, 2], drawn: [4, 2] }, false, 1);
  ok(J(shapes.map((p) => p.size)) === '[[192,128],[191,128],null]' && J(shapes[0].scale) === '[0.5,0.5]' && /preview of 96 x 64 has not the shape/.test(shapes[2].why) && kept.frame === 'own' && J([kept.size, kept.scale]) === '[[4,2],[1,1]]' && /not the shape/.test(kept.why),
    `the previews' shapes: ${J(shapes.map((p) => [p.size, p.why]))}, a capture ${J([kept.size, kept.scale, kept.why])}`);
  // on its side its two scales change places with its sides
  card.bytes = rawFile(base, 6, [191, 128]);
  const side = pictures.shown(img, false, 1);
  ok(side.quarters === 1 && J(side.scale) === J([64 / 128, 96 / 191]), `a preview of 96 x 64 for 191 x 128, turned: ${J([side.quarters, side.scale, side.why])}`);
  // the lab's own frame for a refused raw file of the session with --jpeg full: 1600 wide, of the shape of the lab's picture,
  // not of the size in the tags, and scaled from that size
  const large = new PlayPictures({ storage: null, jpeg_full: true, picture_frame: (v, size) => size });
  large.read = () => base;
  const labs = [[3200, 2400], [5184, 2916]].map((drawn) => { const p = large.shown({ path: 'A.ORF', release: 2, size: [5184, 3888], drawn }, false, 1); return [p.size, p.frame, p.scale]; });
  ok(J(labs) === J([[[5184, 3888], [1600, 1200], [1600 / 5184, 1200 / 3888]], [[5184, 3888], [1600, 900], [1600 / 5184, 900 / 3888]]]), `the lab's own frame with --jpeg full: ${J(labs)}`);
  // one pixel high: a frame as it lies, none on its side (no pair of pixels is left of its width)
  const line = cameraPhoto(encodeJpeg(16, 8, cornerPicture(16, 8), [2, 2], 4)).bytes, low = [1, 3, 6, 8].map((n) => {
    const b = withOrientation(line, n), sof = jpegSegments(b).find((s) => s.marker === 0xC0).at;
    b[sof + 6] = 1; card.bytes = b;
    const p = pictures.shown(img, false, 1);
    return p.frame ? p.frame.slice(0, 2).join('x') : p.why;
  });
  ok(J(low) === J(['16x1', '16x1', '1 pixel high, on its side', '1 pixel high, on its side']), `16 x 1 at Orientation 1, 3, 6, 8: ${J(low)}`);
  const why = [];
  for (const b of [progressive(base), withOrientation(base, 2), base.subarray(0, 900), Uint8Array.of(1, 2, 3)]) { card.bytes = b; why.push(pictures.shown(img, false, 1)); }
  ok(why.every((p) => !p.frame && p.why) && /Orientation is 2/.test(why[1].why) && new Set(why.map((p) => p.why)).size === 4, `progressive, mirrored, cut short, no JPEG: ${J(why.map((p) => p.why))}`);
  // a raw file: its preview by its tags, in both byte orders and with both maker notes' heads, turned by the file's own
  // Orientation, not the preview's, and with the picture's size; what it lacks is said
  const six = withOrientation(base, 6), raws = [{}, { le: false }, { head: 'OLYMPUS\0' }, { le: false, head: 'OLYMPUS\0' }].map((o) => rawFile(base, 6, [5184, 3456], o));
  const previews = raws.map((b) => { card.bytes = b; const r = rawPreview(b), p = pictures.shown(img, false, 1); return [Buffer.compare(r.bytes, base), r.orientation, p.size, p.quarters, p.frame.slice(0, 2)]; });
  ok(previews.every((r) => J(r) === '[0,6,[5184,3456],1,[64,96]]') && rawPreview(six) === null && rawPreview(Uint8Array.of(0x49, 0x49, 1, 0)) === null, `the previews of four raw files: ${J(previews)}`);
  const lacks = [[{ more: { note: 0x927D } }, /without a maker note/], [{ head: 'OLYMP\0\x01\0' }, /another head/], [{ more: { camera: 0x2021 } }, /no CameraSettings/], [{ valid: 0 }, /no valid preview/], [{ more: { start: 1e6 } }, /past its/], [{}, /no size/, [65536, 3456]], [{}, /no size/, [5184, 0]]]
    .map(([o, want, size = [5184, 3456]]) => { card.bytes = rawFile(base, 1, size, o); const p = pictures.shown(img, false, 1); return !p.frame && want.test(p.why) ? null : p.why ?? 'a picture'; });
  card.bytes = raws[0].subarray(0, 90);
  const cut = pictures.shown(img, false, 1);
  const widest = rawPreview(rawFile(base, 1, [65535, 65535])).size;
  ok(lacks.every((x) => x === null) && !cut.frame && /maker note ends at \d+, past its 90 bytes/.test(cut.why) && J(widest) === '[65535,65535]', `raw files without the form: ${J([lacks, cut.why, widest])}`);
  // a damaged raw file selects no other bytes: two JPEGs told apart by their pixels, the first the preview, the second
  // behind the maker note; each damage on its own is refused by name and shows nothing (Orientation 6 would turn it)
  const [one, two] = [100, 200].map((n) => encodeJpeg(96, 64, [n, 128, 128].map((c) => new Uint8Array(96 * 64).fill(c)), [2, 1], 4)), behindNote = 60 + 118 + one.length;
  const damaged = (change) => { const b = rawFile(one, 6, [5184, 3456], { data: two.length }), v = new DataView(b.buffer); b.set(two, behindNote); change({ u16: (o, n) => v.setUint16(o, n, true), u32: (o, n) => v.setUint32(o, n, true) }); return b; };
  const seen = (b, more = {}) => { card.bytes = b; const p = pictures.shown({ ...img, ...more }, false, 1); return !p.frame ? p.why : p.frame === 'own' ? 'own' : [p.frame[2][0][0], p.quarters].join(); };
  // (rawFile's entries, by the byte each begins at)
  const AT = { orientation: 10, exif: 22, note: 40, camera: 78, image: 90, valid: 108, start: 120, length: 132, width: 150, height: 162 }, second = behindNote - 60;
  const undamaged = [seen(damaged(() => {})), seen(damaged(({ u16 }) => u16(AT.orientation, 0x113))), seen(damaged(({ u16 }) => { u16(AT.camera + 2, 4); u16(AT.image + 2, 4); }))];
  ok(J(undamaged) === '["100,1","100,0","100,1"]', `a raw file with a second JPEG, one without an Orientation, one with LONG offsets: the first luma and the turns ${J(undamaged)}`);
  const damages = [
    ['no value for the start, its field the second JPEG', ({ u32 }) => { u32(AT.start + 4, 0); u32(AT.start + 8, second); }, /tag 0x101 is 0 of the type 4/],
    ['two values for the start', ({ u32 }) => u32(AT.start + 4, 2), /tag 0x101 is 2 of the type 4/],
    ['a start that is text', ({ u16, u32 }) => { u16(AT.start + 2, 2); u32(AT.start + 8, second); }, /tag 0x101 is 1 of the type 2/],
    ['the second JPEG, behind the note, as the start', ({ u32 }) => u32(AT.start + 8, second), /preview ends at \d+, past its maker note's end/],
    ['no value for the length', ({ u32 }) => u32(AT.length + 4, 0), /tag 0x102 is 0/], ['no value for the valid flag', ({ u32 }) => u32(AT.valid + 4, 0), /tag 0x100 is 0/],
    ['no value for the width', ({ u32 }) => u32(AT.width + 4, 0), /tag 0x614 is 0/], ['a height of the type 5', ({ u16 }) => u16(AT.height + 2, 5), /tag 0x615 is 1 of the type 5/],
    ['two widths', ({ u16 }) => u16(AT.height, 0x614), /tag 0x614 twice, not the same/],
    ['one width twice and no height', ({ u16, u32 }) => { u16(AT.height, 0x614); u32(AT.height + 8, 5184); }, /no size of a picture \(5184 x \)/],
    ['two starts', ({ u16, u32 }) => { u16(AT.valid, 0x101); u32(AT.valid + 8, second); }, /tag 0x101 twice, not the same/],
    ...[['IFD0', 8], ['the Exif IFD', 38], ["the maker note's", 76], ['CameraSettings', 106], ['ImageProcessing', 148]].map(([what, o]) => [`65535 entries in ${what}`, ({ u16 }) => u16(o, 65535), /has 65535 entries, past the end/]),
    ['CameraSettings behind the note', ({ u32 }) => u32(AT.camera + 8, second + 1000), /past the end of its room|ends inside its tags/],
    ['a maker note of 6 bytes', ({ u32 }) => u32(AT.note + 4, 6), /past the end of its room/], ['one of 4', ({ u32 }) => u32(AT.note + 4, 4), /maker note is 4 of the type 7/],
    ['one of 2^32 - 1', ({ u32 }) => u32(AT.note + 4, 0xFFFFFFFF), /maker note ends at \d+, past its/], ['one that is text', ({ u16 }) => u16(AT.note + 2, 2), /of the type 2, not bytes/],
    ['one that ends before its preview does', ({ u32 }) => u32(AT.note + 4, 200), /preview ends at/],
    ['an Orientation of the type 4', ({ u16 }) => u16(AT.orientation + 2, 4), /tag 0x112 is 1 of the type 4/], ['no value for it', ({ u32 }) => u32(AT.orientation + 4, 0), /tag 0x112 is 0/],
    ['an Exif offset of the type 3', ({ u16 }) => u16(AT.exif + 2, 3), /tag 0x8769 is 1 of the type 3/],
  ].map(([what, change, why]) => { const x = seen(damaged(change)); return why.test(x) ? null : `${what}: ${x}`; }).filter((x) => x !== null);
  ok(damages.length === 0, `damaged raw files: ${J(damages)}`);
  // a JPEG under a RAW picture's name, or listed as one: refused; a capture keeps the lab's own frame; a JPEG's name shows it
  const named = [[{ path: 'A:\\DCIM\\100OMSYS\\P1010001.ORF' }], [{ kind: 3 }], [{ kind: 3, release: 2, size: [4, 2] }], [{ kind: 1 }]].map(([more]) => seen(one, more));
  ok(named.slice(0, 2).every((x) => /RAW picture whose file is no raw file/.test(x)) && J(named.slice(2)) === '["own","100,0"]', `a JPEG as a RAW picture's file: ${J(named)}`);
  return { checks, bad };
}

// INFO's detail box on the TFT, [middle x, y, width, height] (X: the GUI's updateImage request, 4.8.53)
const TG5 = [271, 176, 459, 258], BOX_720 = [180, 176, 344, 258];
const BOX = { E143: [262, 220, 474, 338], E148: [210, 174, 380, 272], E145: [359, 176, 688, 258], E129: TG5, E132: TG5 };
// the key that enlarges the picture (test_playzoom1.mjs)
const ZOOM_KEYS = { E145: 'zoom_up', E129: 'zoom_up', E132: 'zoom_up', E133: 'custom_key' };
// the width and height in the still information (camapp.mjs STILL)
const SIZE_AT = 16;
// the display where no picture is (X, E143's native module)
const GREY = 0x0B, NEAR = 4, FAR = 12;
export async function playFileSession(out = null, raw = false, camapp = '1') {
  const bad = [];
  let checks = 0;
  const ok = (cond, what) => { checks++; if (!cond) bad.push(what); };
  const { loadImage, loadBlock, loadNand } = await import('../bin/run.mjs');
  const { Player } = await import('../src/lab/player.mjs');
  const { PLAYER_PARSER } = await import('../scenarios/session_replay.mjs');
  const { MODEL } = await import('../src/fw/model.mjs');
  const { formatCard } = await import('../host/card.mjs');
  const { cardPut } = await import('../src/lab/cardfs.mjs');
  const { openVolume } = await import('../refs/volume.mjs');
  const { START_KEYS } = await import('./test_playinfo.mjs');
  const { indexKeys } = await import('./test_playold.mjs');
  const dir = `DCIM/100${['E143', 'E146', 'E147', 'E144', 'E145', 'E148'].includes(MODEL) ? 'OMSYS' : 'OLYMP'}`;
  const { card } = await formatCard();
  const open = () => {
    const pl = new Player({ ...PLAYER_PARSER, no_browser: true, idle: 'off', a15: 'on', out: '<out>', no_wait_on_error: true, device: 'tft', camapp },
      { rom: loadImage(), resBlock: loadBlock(), nand: loadNand(), createHash, wallClock: () => performance.now() / 1000, card: { open: () => card, save() {} } });
    pl.open_session();
    const s = pl.session, lab = s.lab, name = () => lab.state_names.get(lab.state());
    const press = (id, wait = 1200) => {
      const dial = /^(\w+)_dial:([+-]\d)$/.exec(id);
      if (dial) { pl.run_input({ type: 'dial', id: dial[1], detents: Number(dial[2]) }); s.idle_slice(lab.lab_time() + wait * 1e6); return; }
      for (const [action, ms] of [['down', 150], ['up', wait]]) { pl.run_input({ type: 'key', id, action }); s.idle_slice(lab.lab_time() + ms * 1e6); }
    };
    s.idle_slice(lab.lab_time() + 1500e6);
    for (const k of START_KEYS[MODEL] ?? []) press(k);
    return { pl, s, lab, name, press };
  };
  // the display's picture against a file's: over the pixels of the picture in the box (a few of them the GUI's own),
  // the part more than FAR from the file's in Y, Cb or Cr, and the mean of the rest; over the box around it (the
  // whole display in PLAY) the part that is the display's grey
  const compare = ([W, H, words], d, q, box) => {
    const [mx, my, bw, bh] = box ?? [W / 2, H / 2, W, H], ar = (q & 1 ? d.height / d.width : d.width / d.height) * W / (1.5 * H);   // (every body's display is 3:2 as its GUI reckons: src/lab/lvarea.mjs pixelShape)
    const w = Math.min(bw, bh * ar), h = Math.min(bh, bw / ar), x0 = mx - w / 2, y0 = my - h / 2;
    let sum = 0, n = 0, far = 0, bars = 0, level = 0;
    for (let y = Math.ceil(my - bh / 2) + 2; y < my + bh / 2 - 2; y += 3) for (let x = Math.ceil(mx - bw / 2) + 2; x < mx + bw / 2 - 2; x += 3) {
      const u = (x + 0.5 - x0) / w, v = (y + 0.5 - y0) / h, c = words[y * W + x], px = [c & 255, c >> 8 & 255, c >> 16 & 255];
      const edge = Math.max(3 / w, 3 / h);
      if (u > edge && u < 1 - edge && v > edge && v < 1 - edge) {
        const e = pixelAt(d, q, u, v).map((s, i) => Math.abs(s - px[i]));
        n++;
        if (Math.max(...e) > FAR) far++; else sum += Math.max(...e);
      } else if (u < -edge || u > 1 + edge || v < -edge || v > 1 + edge) { bars++; if (px[0] === GREY) level++; }
    }
    return { mean: sum / Math.max(1, n - far), far: far / n, bars: bars ? level / bars : 1, size: [w, h].map(Math.round) };
  };
  const good = (r) => r.mean < NEAR && r.far < 0.15 && r.bars > 0.85, wrong = (r) => r.far > 0.4;
  const say = (r) => `${r.size.join(' x ')}, mean ${r.mean.toFixed(2)}, ${(100 * r.far).toFixed(1)}% far, bars ${(100 * r.bars).toFixed(0)}%`;
  let one = open();
  try {
    // playback with no picture on the card, and its arrows (E145's DOWN asks for the marked pictures, with no play
    // service started; S-PLAYSEQ's response_block)
    one.press('play');
    ok(/NO_PICTURE/.test(one.name()), `${MODEL}: PLAY without a picture: ${one.name()}`);
    for (const k of ['down', 'up', 'left', 'right']) one.press(k, 400);
    ok(/NO_PICTURE/.test(one.name()), `${MODEL}: the arrows there: ${one.name()}`);
    // an earlier session's own picture
    one.press('s1');
    one.pl.run_input({ type: 'scene', change: { liveview: true, preset: 'chart' } });
    one.s.idle_slice(one.lab.lab_time() + 500e6);
    one.press('s1'); one.press('s2');
    ok(one.s.camapp.card_images() === 1, `${MODEL}: ${one.s.camapp.card_images()} pictures taken in the first session`);
  } catch (e) { ok(false, `${MODEL}, the first session: ${e.stack.slice(0, 500)}`); }
  one.pl.close_session();
  const four3 = photo(960, 720, [2, 2]), first = openVolume((lba, n) => card.read(lba, n)).find(`${dir}`);
  ok(!!first, `${MODEL}: ${dir} on the card`);
  const files = [null, four3, withOrientation(four3, 6), photo(1280, 720, [2, 1]), withOrientation(four3, 3), withOrientation(four3, 2), progressive(four3)];
  // (raw: file k's JPEG is the preview, itself upright, of a raw file with k's Orientation and twice its size)
  const ext = (n) => (raw && n > 1 ? 'ORF' : 'JPG');
  const onCard = (jpeg) => { const o = readExif(jpeg).ifd0.get(0x112), sof = jpegSegments(jpeg).find((x) => x.marker === 0xC0 || x.marker === 0xC2).at, u = (at) => jpeg[at] << 8 | jpeg[at + 1]; return rawFile(withOrientation(jpeg, 1), o, [2 * u(sof + 7), 2 * u(sof + 5)]); };
  cardPut(card, files.flatMap((bytes, k) => (bytes ? [{ path: `${dir}/P101000${k + 1}.${ext(k + 1)}`, bytes: raw ? onCard(bytes) : bytes }] : [])));
  one = open();
  try {
    const { pl, s, lab, name, press } = one, cam = s.camapp;
    const card_file = (n) => { const vol = openVolume((lba, k) => card.read(lba, k)); return vol.data(vol.find(`${dir}/P101${String(n).padStart(4, '0')}.${ext(n)}`)); };
    // INFO's detail view blinks the highlight and shadow warning over the picture (A-HILIGHT-2, A-HILIGHT-3): the frame is
    // taken in the half of the blink that shows the picture
    const show = async (label) => {
      for (let k = 0; k < 60 && s.hilight_blink?.(); k++) { s.idle_slice(lab.lab_time() + 50e6); s.frame(); }
      ok(!s.hilight_blink?.(), `${MODEL}, ${label}: the highlight warning's blink never ends`);
      if (out) { const { pngRaw } = await import('../host/server.mjs'); fs.writeFileSync(`${out}/${MODEL}-${label}.png`, pngRaw(...s.frame('boundary', true))); }
      return s.frame();
    };
    // LEFT to the picture n of the seven
    const leftTo = (n, ms) => {
      for (let k = 0; k < 8 && cam.shown().number !== n; k++) press('left', ms);
      if (cam.shown().number !== n) throw new Error(`LEFT pressed 8 times: ${name()} shows file ${cam.shown().number}, not ${n}`);
    };
    press('s1');
    press('play', 1500);
    ok(cam.card_images() === 7 && s.scene === null, `${MODEL}: ${cam.card_images()} pictures in the second session, the scene ${s.scene}`);
    // INFO's detail view before PLAY has shown the pictures: the size its still information has for each, as LEFT
    // reaches it for the first time (0 x 0 for the two not shown)
    const sizes = [], still = cam.still_record;
    cam.still_record = function (info, img, kind) { still.call(this, info, img, kind); if (img) sizes.push([img.number, lab.sim.read(info + SIZE_AT, 4)]); };
    press('info');
    for (let k = 0; k < 7; k++) press('left', 600);
    delete cam.still_record;
    const first = new Map(sizes.map(([n, b]) => [n, `${b[0] | b[1] << 8}x${b[2] | b[3] << 8}`]).reverse()), size_of = (n) => { if (n >= 6) return '0x0'; const d = decodeJpeg(files[n - 1] ?? card_file(n)), k = raw && n > 1 ? 2 : 1; return `${k * d.width}x${k * d.height}`; };
    ok(first.size === 7 && [...first].every(([n, v]) => v === size_of(n)), `${MODEL}, INFO before PLAY's walk: ${JSON.stringify([...first])}`);
    for (let k = 0; k < 6 && !/DISP_SIMPLE/.test(name()); k++) press('info');
    leftTo(7, 600);
    for (const info of [false, true]) {
      if (info) { press('info'); ok(/DISP_DETAIL/.test(name()), `${MODEL}: INFO: ${name()}`); }
      const box = info ? BOX[MODEL] ?? BOX_720 : null, where = info ? 'INFO' : 'PLAY';
      ok(JSON.stringify(cam.play_box?.box) === JSON.stringify(box ?? [cam.play_box.screen[0] / 2, cam.play_box.screen[1] / 2, ...cam.play_box.screen]), `${MODEL}, ${where}: the box asked ${JSON.stringify(cam.play_box)}`);
      for (let k = 0; k < 7; k++) {
        const img = cam.shown(), decodes = cam.pictures.decodes, n = img.number;
        const bytes = raw && n > 1 ? files[n - 1] : card_file(n), f = await show(`${where}-${n}`);
        if (n >= 6) {
          const dark = f[2].filter((c) => (c & 255) === GREY).length / f[2].length, u = pl.session.status().camapp.play_unshown;
          ok(dark > (info ? 0.7 : 0.9) && u && (n === 6 ? /Orientation is 2/ : /decodeJpeg/).test(u.why), `${MODEL}, ${where}: file ${n}: ${(100 * dark).toFixed(0)}% the display's grey, ${JSON.stringify(u)}`);
        } else {
          const d = decodeJpeg(bytes), q = UPRIGHT[readExif(bytes)?.ifd0.get(0x112) ?? 1];
          const [r, turned, again] = [q, (q + 2) & 3, q].map((turns) => compare(f, d, turns, box));
          console.log(`${MODEL} ${where} file ${n}: ${d.width} x ${d.height}, ${q} turns: ${say(r)}; turned over: ${say(turned)}`);
          // (twice in some 200, on a very busy computer, the first comparison came out as the second's, which no frame can
          // give; the cause is not known. The same calculation twice tells that from a wrong picture)
          ok(say(r) === say(again), `${MODEL}, ${where}: file ${n}: the same comparison twice: ${say(r)}, then ${say(again)}`);
          ok(good(r) && !pl.session.status().camapp.play_unshown, `${MODEL}, ${where}: file ${n}, ${q} quarter turns: ${say(r)}`);
          ok(n === 1 || wrong(turned), `${MODEL}, ${where}: control, file ${n} turned over: ${say(turned)}`);
        }
        s.idle_slice(lab.lab_time() + 300e6); s.frame();
        ok(cam.pictures.decodes === decodes, `${MODEL}, ${where}: file ${n} decoded again while shown (${decodes} to ${cam.pictures.decodes})`);
        press('left', 900);
      }
    }
    // the index view from INFO's detail view (4.8.47): the same files in the cells of its page, each decoded once however
    // often the page is drawn; then the detail view again, whose place the GUI's request 8 names there; then the picture
    // of Orientation 6 at two times (4.8.48): the middle of it as turned, which fills the display (900 x 1200 of E143's
    // 900 x 600). Six files are decoded: the progressive one is not, and Orientation 2 is refused after its decode
    const [into, back] = indexKeys(MODEL), plus = ZOOM_KEYS[MODEL] ?? 'main_dial:+1', at0 = cam.pictures.decodes;
    press(into);
    const ix = cam.play_index, page = await show('index'), images = ix.images(cam.play_list.length), at1 = cam.pictures.decodes;
    images.forEach((i, k) => {
      if (i === null) return;
      const { x, y, w, h } = ix.cells[k], n = cam.play_list[i].number, cell = [x + w / 2, y + h / 2, w, h];
      if (n >= 6) {                                                        // (refused: the cell is the grey one without a picture)
        let grey = 0, all = 0;
        for (let v = Math.ceil(y) + 2; v < y + h - 2; v++) for (let u = Math.ceil(x) + 2; u < x + w - 2; u++) { all++; if ((page[2][v * page[0] + u] & 255) === GREY) grey++; }
        ok(all > 1000 && grey / all > 0.9, `${MODEL}, the index view: file ${n} shows a picture: ${(100 * grey / all).toFixed(0)}% of its cell the grey`);
        return;
      }
      const bytes = files[n - 1] ?? card_file(n), d = decodeJpeg(bytes), q = UPRIGHT[readExif(bytes)?.ifd0.get(0x112) ?? 1], r = compare(page, d, q, cell), turned = compare(page, d, (q + 2) & 3, cell);
      console.log(`${MODEL} index view, file ${n}: ${say(r)}; turned over: ${say(turned)}`);
      ok(r.mean < 2 * NEAR && r.far < 0.2 && (n === 1 || wrong(turned)), `${MODEL}, the index view: file ${n}, ${q} quarter turns: ${say(r)}; turned over: ${say(turned)}`);
    });
    s.playview_again();
    ok(images.filter((i) => i !== null).length === 7 && at1 - at0 <= 6 && cam.pictures.decodes === at1, `${MODEL}, the index view: ${images} drawn with ${at1 - at0} decodes, again with ${cam.pictures.decodes - at1}`);
    press(back);
    leftTo(3, 900);
    const six = decodeJpeg(files[2]), box = BOX[MODEL] ?? BOX_720, again = compare(await show('INFO-again'), six, 1, box);
    ok(/DISP_DETAIL/.test(name()) && good(again), `${MODEL}: ${name()} after the index view: file 3 in INFO's box: ${say(again)}`);
    press(plus);
    const f2 = await show('zoom'), [ZW, ZH] = f2, nav = cam.play_nav ?? [0, 0, 0, 0], [vw, vh] = cam.play_view;
    let zn = 0, zfar = 0;
    for (let y = 1; y < ZH; y += 3) for (let x = 1; x < ZW; x += 3) {
      if (Math.abs((x + 0.5) * vw / ZW - nav[0]) <= nav[2] / 2 + 3 && Math.abs((y + 0.5) * vh / ZH - nav[1]) <= nav[3] / 2 + 3) continue;
      // two display heights are the turned picture's 960 lines
      const u = 0.5 + (x + 0.5 - ZW / 2) * (1.5 * ZH / ZW) * (960 / (2 * ZH)) / 720, v = 0.5 + (y + 0.5 - ZH / 2) / (2 * ZH), c = f2[2][y * ZW + x], px = [c & 255, c >> 8 & 255, c >> 16 & 255];
      if (u > 0.01 && u < 0.99) { zn++; if (pixelAt(six, 1, u, v).some((e, k) => Math.abs(e - px[k]) > 2 * FAR)) zfar++; }
    }
    console.log(`${MODEL} ${name()}, file 3 at ${cam.play_zoom.mag} times: ${(100 * zfar / zn).toFixed(1)}% far`);
    ok(/ZOOM_MODE/.test(name()) && cam.play_zoom.mag === 2 && zfar / zn < 0.15, `${MODEL}: ${name()}, file 3 at ${cam.play_zoom.mag} times: ${(100 * zfar / zn).toFixed(1)}% far from the turned picture's middle`);
    press('play', 1500);
    if (!/PLAY/.test(name())) press('play', 1500);
    for (let k = 0; k < 6 && !/DISP_SIMPLE/.test(name()); k++) press('info');
    ok(/DISP_SIMPLE/.test(name()), `${MODEL}: PLAY behind the enlarged view: ${name()}`);
    // PER_ROTATE's getter: the camera on its side (what a shot taken so would have, 8 or 6) turns the picture with it,
    // and setting 89, MODE_ORIENTATION_ROTATE_ONOFF, at 0 turns none
    ok(!!s.acc?.rotate === !NO_ROTATE.has(MODEL), `${MODEL}: PER_ROTATE ${s.acc?.rotate ? 'runs' : 'does not run'}`);
    if (s.acc?.rotate) {
      leftTo(3, 900);
      const d = decodeJpeg(files[2]);
      for (const [roll, pose, on, q] of [[52, 8, 1, 2], [-52, 6, 1, 0], [180, 3, 1, 3], [0, 1, 0, 0], [0, 1, 1, 1]]) {
        s.tilt_input(roll, 0); s.idle_slice(lab.lab_time() + 1200e6);
        s.set(89, on); press('left', 900); press('right', 900);
        const r = compare(await show(`roll${roll}-${on}`), d, q, null), got = s.acc.rotation().exif;
        console.log(`${MODEL} rolled ${roll}, setting 89 ${on}, ${name()}: Orientation 6 with the camera at ${got}, ${q} turns: ${say(r)}`);
        ok(got === pose && good(r), `${MODEL}, rolled ${roll}, setting 89 at ${on}: Orientation 6 with the camera at ${got}, ${q} turns: ${say(r)}`);
      }
    }
    ok(pl.stand_ins_in_use().some((x) => x === 'H-REQ' || x === 'S-K3IMG') && !pl.stand_ins_in_use().includes('S-SCENE'), `${MODEL}: the stand-ins: ${pl.stand_ins_in_use().filter((x) => /REQ|K3IMG|SCENE/.test(x))}`);
    press('play', 1500);
    const after = (await show('after'))[2], grey = after.filter((c) => (c & 255) === GREY).length / after.length;
    // (under control camapp 3 a part of E118's display is green then, after a JPEG too, and 46% of it grey; E120 has 91%
    // grey there and E122 92%: X, docs/hle-gaps/4.8.md 4.8.62)
    console.log(`${MODEL} after playback, control camapp ${camapp}: ${(100 * grey).toFixed(1)}% of the display its grey`);
    ok(!s.playview_hold && s.lv === null && grey > (camapp === '3' && MODEL === 'E118' ? 0.4 : 0.8), `${MODEL}: after playback (${name()}) the plane is ${s.playview_hold ? 'held' : 'free'}, ${(100 * grey).toFixed(0)}% of the display its grey`);
  } catch (e) { ok(false, `${MODEL}, the second session: ${e.stack.slice(0, 900)}`); }
  const turns = !!one.s.acc?.rotate;
  try { one.pl.close_session(); } catch { /* closed */ }
  if (raw) {
    // two files more: one whose start of the preview has no value and names a JPEG behind the maker note, and a JPEG under a
    // RAW picture's name. Each is the display's grey in PLAY, with its reason, and in the index view, and the session goes on
    const wrongStart = rawFile(four3, 1, [1920, 1440], { data: four3.length }), v = new DataView(wrongStart.buffer), behind = 60 + 118 + four3.length;
    wrongStart.set(four3, behind); v.setUint32(124, 0, true); v.setUint32(128, behind - 60, true);
    cardPut(card, [[8, wrongStart], [9, four3]].map(([n, bytes]) => ({ path: `${dir}/P101000${n}.ORF`, bytes })));
    one = open();
    try {
      const { pl, s, name, press } = one, cam = s.camapp, dark = (f) => f[2].filter((c) => (c & 255) === GREY).length / f[2].length;
      press('s1'); press('play', 1500);
      for (let k = 0; k < 6 && !/DISP_SIMPLE/.test(name()); k++) press('info');
      // (under control camapp 3 E118's plane is attached at the first picture shown, not at one refused: file 7, a JPEG's
      // too, so a picture is shown first there)
      for (const [n, why] of [...(camapp === '3' ? [[2, null]] : []), [9, /RAW picture whose file is no raw file/], [8, /tag 0x101 is 0 of the type 4/], [2, null]]) {
        for (let k = 0; k < 9 && cam.shown().number !== n; k++) press('left', 900);
        const f = s.frame(), u = pl.session.status().camapp.play_unshown, r = compare(f, decodeJpeg(four3), 0, null);
        ok(cam.shown().number === n && (why ? dark(f) > 0.9 && why.test(u?.why) && u.path.endsWith(`P101000${n}.ORF`) : good(r) && !u), `${MODEL}, damaged: file ${n} in PLAY: ${(100 * dark(f)).toFixed(0)}% the display's grey, ${JSON.stringify(u)}, ${say(r)}`);
      }
      press(indexKeys(MODEL)[0]);
      const ix = cam.play_index, page = s.frame(), images = ix.images(cam.play_list.length), cells = [];
      images.forEach((i, k) => {
        const n = i === null ? 0 : cam.play_list[i].number, { x, y, w, h } = ix.cells[k];
        if ([2, 8, 9].includes(n)) cells.push([n, compare(page, decodeJpeg(four3), 0, [x + w / 2, y + h / 2, w, h])]);
      });
      ok(cells.length === 3 && cells.every(([n, r]) => (n === 2 ? r.far < 0.2 : wrong(r))), `${MODEL}, damaged: the index view's cells: ${cells.map(([n, r]) => `file ${n} ${say(r)}`).join('; ')}`);
      console.log(`${MODEL} damaged raw files: ${cells.map(([n, r]) => `file ${n} ${say(r)}`).join('; ')}`);
      // a file changed on the card in the session, of the same length: its new preview is shown, in PLAY and in the index
      // view, and no longer the one read before (control: the new one is not the old)
      const at2 = images.findIndex((i) => i !== null && cam.play_list[i].number === 2), box2 = ix.cells[at2], cell2 = () => [box2.x + box2.w / 2, box2.y + box2.h / 2, box2.w, box2.h];
      const old = onCard(files[1]), anew = rawFile(withOrientation(four3, 1), 3, [1920, 1440]);
      ok(old.length === anew.length && Buffer.compare(old, anew) !== 0, `${MODEL}: the changed file's length ${old.length}, ${anew.length}`);
      const put = (bytes) => cardPut(card, [{ path: `${dir}/P1010002.ORF`, bytes }]);
      const is = (where, r, control) => ok(good(r) && wrong(control), `${MODEL}, a raw file changed on the card, ${where}: ${say(r)}; as before the change ${say(control)}`);
      put(anew);
      const jpeg = decodeJpeg(four3);
      press(indexKeys(MODEL)[1]);
      const to = (n) => { for (let k = 0; k < 9 && cam.shown().number !== n; k++) press('left', 900); };
      to(2); is('PLAY', compare(s.frame(), jpeg, 2, null), compare(s.frame(), jpeg, 0, null));
      press(indexKeys(MODEL)[0]);                                               // (the page drawn again)
      const cellNow = s.frame();
      is('the index view', { ...compare(cellNow, jpeg, 2, cell2()), bars: 1 }, compare(cellNow, jpeg, 0, cell2()));
      press(indexKeys(MODEL)[1]);
      to(2); put(old); press('left', 900); to(2); is('changed back while PLAY shows it', compare(s.frame(), jpeg, 0, null), compare(s.frame(), jpeg, 2, null));
      console.log(`${MODEL} a raw file changed on the card: index ${say(compare(cellNow, jpeg, 2, cell2()))}, PLAY ${say(compare(s.frame(), jpeg, 0, null))}`);
    } catch (e) { ok(false, `${MODEL}, the damaged raw files: ${e.stack.slice(0, 900)}`); }
    try { one.pl.close_session(); } catch { /* closed */ }
  }
  if (!turns) return { checks, bad };
  // shots of the camera on its side (PER_ROTATE's getter): the file's Orientation says it, so PLAY with the camera as
  // it was shows the picture as taken, and level upright
  one = open();
  try {
    const { pl, s, lab, press } = one, cam = s.camapp, tilt = (roll) => { s.tilt_input(roll, 0); s.idle_slice(lab.lab_time() + 1200e6); };
    press('s1');
    pl.run_input({ type: 'scene', change: { liveview: true, preset: 'chart' } });
    s.idle_slice(lab.lab_time() + 500e6);
    for (const [roll, pose, level] of [[52, 8, 3], [-52, 6, 1], [0, 1, 0]]) {
      tilt(roll);
      press('s1'); press('s2');
      const im = cam.images.at(-1), vol = openVolume((lba, k) => card.read(lba, k)), bytes = vol.data(vol.find(im.file.path.split('\\').slice(1).join('/')));
      const tag = readExif(bytes).ifd0.get(0x112);
      press('play', 1500);
      const there = [s.acc.rotation().exif, cam.play_quarters, cam.shown().number === im.number], as = compare(s.frame(), decodeJpeg(bytes), 0, null);
      tilt(0);
      press('left', 900); press('right', 900);
      const flat = [cam.play_quarters, cam.shown().number === im.number], upright = compare(s.frame(), decodeJpeg(bytes), level, null);
      press('play', 1500);
      ok(tag === pose && JSON.stringify([there, flat]) === JSON.stringify([[pose, 0, true], [level, true]]) && good(as) && good(upright),
        `${MODEL}, a shot with the camera rolled ${roll}: Orientation ${tag}, want ${pose}; shown so ${there}: ${say(as)}; level ${flat}: ${say(upright)}`);
    }
  } catch (e) { ok(false, `${MODEL}, the shots on its side: ${e.stack.slice(0, 900)}`); }
  try { one.pl.close_session(); } catch { /* closed */ }
  return { checks, bad };
}

if (import.meta.url === `file://${process.argv[1]}`) {
  const at = process.argv.indexOf('--out'), units = process.argv.includes('--units'), raw = process.argv.includes('--raw'), camapp = process.argv.includes('--camapp3') ? '3' : '1';
  const r = units ? playFileUnits() : await playFileSession(at > 0 ? process.argv[at + 1] : null, raw, camapp);
  console.log(`playback's picture from its file${units ? ', units' : raw ? ', raw files' : ''}: ${r.checks - r.bad.length}/${r.checks}`);
  r.bad.forEach((x) => console.log('  ', x));
  process.exit(r.bad.length ? 1 : 0);
}
