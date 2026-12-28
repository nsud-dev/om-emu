// REC's RAW picture on the E144 family's REC version (docs/hle-gaps/4.3.md 4.3.113): the shot's Bayer source and what
// the .ORF's route needs, read from the body's code when a session records its first RAW picture (src/lab/rec.mjs
// raw_facts, src/lab/rawframe.mjs geometry). D, read on E137, E144 and E148.
import { insnLength } from '../core/cpu.mjs';
import { hex8 as h8 } from '../util/hex.mjs';
import { u32 } from '../util/bytes.mjs';
import { N4, bytesAt, callAt, callsTo, imageBase, isRet } from './facts-scan.mjs';
import { REC_ENTRY_TRACE, REC_FN_SPAN, REC_IMAGE_SPAN, REC_PARAM_SPAN, recTraceScan, recTraced } from './facts-rec.mjs';

// A field of n bytes at offset o of a record of size bytes: inside it, on the boundary its width asks (at most 4)
const fieldIn = (o, n, size) => Number.isInteger(o) && o >= 0 && o % Math.min(n & -n, 4) === 0 && o + n <= size;
// The fields [name, offset, bytes] a rule read of one record (what, of size bytes): each inside it, none over another.
// Every offset the lab writes through is checked so before a rule returns it. Throws by the field's name.
function checkFields(rule, what, size, fields) {
  const by = [...fields].sort((a, b) => a[1] - b[1]);
  for (const [name, o, n] of by) if (!fieldIn(o, n, size)) throw new Error(`${rule}: ${name} (+${o}, ${n} bytes) is no field of ${what}, ${size} bytes`);
  for (let k = 1; k < by.length; k++) if (by[k - 1][1] + by[k - 1][2] > by[k][1]) throw new Error(`${rule}: ${by[k - 1][0]} (+${by[k - 1][1]}) and ${by[k][0]} (+${by[k][1]}) overlap in ${what}`);
}
// The offsets of a function's instructions from its entry fn, in address order: to the return or jump that no branch
// before it passes, at most span bytes; an image that ends first gives the instructions it holds
function bodyOf(img, fn, span) {
  const at = [], s8 = (o) => img[o] << 24 >> 24;
  for (let p = fn, far = fn; p < fn + span && p < img.length;) {
    at.push(p);
    const b = img[p], b2 = img[p + 1], jmp = b === 0xca || b === 0xcc || b === 0xdc;
    const to = b >= 0xc0 && b <= 0xca ? p + s8(p + 1) : b === 0xcc ? p + ((b2 | img[p + 2] << 8) << 16 >> 16) : b === 0xdc ? p + (u32(img, p + 1) | 0)
      : b === 0xf8 && b2 >= 0xe8 && b2 <= 0xeb ? p + s8(p + 2) : p;
    if (to > far && to < fn + span) far = to;
    const ends = jmp || isRet(img, p) || (b === 0xf0 && ((b2 >= 0xf4 && b2 <= 0xf7) || b2 === 0xfc || b2 === 0xfd));
    p += callAt(img, p)?.len ?? insnLength(b, b2);
    if (ends && p > far) break;
  }
  return at;
}
const D = (o) => h8(0x50000000 + o);
// Whether the function before offset o ends at o in a loop without an exit, as a task's does: `jmp d16` back to a place
// from which the instructions run to that jump, and no branch between leads past it. (A jump forward, or back in a loop
// that a branch leaves, is one in the middle of a function.) Two things it does not see: a branch before the loop's head
// that leads over the loop, and a way out of the loop to LOOP_SPAN or more past the head
const LOOP_SPAN = 0x400;
const loopEnds = (img, o) => {
  const to = o - 3 + ((img[o - 2] | img[o - 1] << 8) << 16 >> 16);
  return img[o - 3] === 0xcc && to >= 0 && to < o - 3 && bodyOf(img, to, LOOP_SPAN).at(-1) === o - 3;
};
// Whether offset o is a function's entry: called, and right after another's return or its loop without an exit
// (loopEnds; the codec's init of E144 has a task before it), or after its own `movm [..],(sp)` behind that return. By
// these bytes alone: it does not see that a return's byte (0xdf, 0xde) three or five before o is another instruction's
// operand, and the call it finds may be the one whose target is in question
export const isEntry = (img, o) => (isRet(img, o - 3) || loopEnds(img, o) || (isRet(img, o - 5) && img[o - 2] === 0xcf)) && callsTo(img, o).length > 0;
// An offset a rule read from a call or a pointer, before it goes to the lab as an address: whole and inside the image, in
// none of the parts [from, to) the rule itself matched, and, for a function, what isEntry takes for an entry. Throws by the value's name
function checkCode(rule, img, own, name, o, fn = true) {
  if (!Number.isInteger(o) || o < 0 || o >= img.length) throw new Error(`${rule}: ${name} ${o === undefined ? 'is no direct call' : `is at ${D(o)}, outside the image`}`);
  const inside = own.find(([from, to]) => o >= from && o < to);
  if (inside) throw new Error(`${rule}: ${name} is at ${D(o)}, inside the code the rule read at ${D(inside[0])}..${D(inside[1])}`);
  if (fn && !isEntry(img, o)) throw new Error(`${rule}: ${name} is at ${D(o)}, which is no function's entry`);
  return 0x50000000 + o;
}
// rec_ImgProCtrl_Src_Bayer's normal-still branch in the E144 family's form (src/lab/rawframe.mjs S-RAWFRAME, where
// the port places no E143 branch): the function by REC's trace of its name (kind 0x3100), and in it the one branch
// that writes the whole Bayer source with no jump, `mov 12,d0; call FORMAT,[],0; movhu d0,(8,a2)`, the stride, the
// frame and the developed size as `mov imm16,d0; movhu d0,(8 + 2k,a2)` for k 1..5, two halfwords 0, then the record's
// two offsets, each with half the developed size added, into +24 and +26 (D: E137 0x503e6da8, E144 0x503ff150, E148
// 0x50403a53, the only two forms seen: E144 and E148 keep the record's address in a register, E137 loads it twice).
// The function's other branches (kind 12's, kind 19's, the 8193 / 8198 modes', the high-resolution one's) end in a jump
// to the shared store of +26, so they have not this form. FORMAT is the switch on the bits (SRC_FORMAT_FORM), whose
// row for 12 gives the format 263. Returns {at, len, F, bits, format, stride, width, height, crop, corner} (at the branch's
// offset, len to its last store of the size, corner the record's two offsets: the developed picture's left and top), or undefined where the trace or a branch of that form is not found;
// throws for two such branches, another switch or format, and a size that is no frame's.
const SRC_BAYER_SPAN = 0x600, SRC_BAYER_BITS = 12, SRC_BAYER_FORMAT = 263;
const SRC_BAYER_FORMS = [[], [0xf1, 0xec]].map((keep) => {
  const size = [0x80, SRC_BAYER_BITS, 0xcd, null, null, 0x00, 0x00, 0xf8, 0x72, 8, ...keep, ...[10, 12, 14, 16, 18].flatMap((o) => [0x2c, null, null, 0xf8, 0x72, o])];
  const load = keep.length ? [] : [0x5c, 0x08], place = (o) => [...load, 0xfa, 0x60, null, null, 0xfa, 0xc0, null, null, 0xf8, 0x72, o];
  return { len: size.length, first: 10 + keep.length, load: load.length, form: [...size, 0x00, 0xf8, 0x72, 20, 0xf8, 0x72, 22, ...place(24), ...place(26)] };
});
// `mov d0,d1; extbu d1`, a row `mov FORMAT,d0; cmp BITS,d1; beq END` each for 8, 9, 10, 12, 14 and 16 bits, a default,
// `END: exthu d0; retf [],0` (E137 0x503e5a1a, E144 0x503fdd9b, E148 0x5040269e, D: the same bytes)
const SRC_FORMAT_ROWS = [8, 9, 10, 12, 14, 16];
const SRC_FORMAT_FORM = [0x81, 0x15, ...SRC_FORMAT_ROWS.flatMap((bits, k) => [0x2c, null, null, 0xa5, bits, 0xc8, 5 + 7 * (SRC_FORMAT_ROWS.length - 1 - k)]), 0x2c, null, null, 0x1c, 0xde, 0x00, 0x00];
export function srcBayerStill(img) {
  const rule = 'srcBayerStill', scan = recTraceScan(img, rule), u16 = (o) => img[o] | img[o + 1] << 8;
  const fn = scan === null ? undefined : recTraced(img, scan, rule, 'rec_ImgProCtrl_Src_Bayer', 0x3100);
  if (fn === undefined) return undefined;
  const found = bodyOf(img, fn, SRC_BAYER_SPAN).flatMap((at) => SRC_BAYER_FORMS.filter((x) => bytesAt(img, at, x.form)).map((x) => ({ at, x })));
  if (found.length > 1) throw new Error(`${rule}: ${found.length} branches write the whole Bayer source (${found.map((g) => h8(0x50000000 + g.at)).join(', ')}), want one`);
  if (!found.length) return undefined;
  const [{ at, x }] = found, where = h8(0x50000000 + at), v = (k) => u16(at + x.first + 6 * k + 1), to = callAt(img, at + 2).to;
  if (to === undefined || !bytesAt(img, to, SRC_FORMAT_FORM)) throw new Error(`${rule}: the branch ${where} calls ${to === undefined ? 'nothing direct' : D(to)}, which is not the switch from bits to a format`);
  checkCode(rule, img, [[fn, at + x.form.length]], 'the switch from bits to a format', to);
  const format = u16(to + 2 + 7 * SRC_FORMAT_ROWS.indexOf(SRC_BAYER_BITS) + 1);
  if (format !== SRC_BAYER_FORMAT) throw new Error(`${rule}: the branch ${where}: ${SRC_BAYER_BITS} bits are the format ${format}, not ${SRC_BAYER_FORMAT}`);
  const [stride, width, height, ...crop] = [0, 1, 2, 3, 4].map(v), p0 = at + x.len + 7 + x.load, p1 = p0 + 11 + x.load;
  if (stride % 10 || width > stride || !width || !height || [width, height, ...crop].some((n) => n % 2) || !crop[0] || !crop[1] || crop[0] > width || crop[1] > height
    || (u16(p0 + 2) & 1) || u16(p1 + 2) !== u16(p0 + 2) + 4 || u16(p0 + 6) !== crop[0] / 2 || u16(p1 + 6) !== crop[1] / 2) {
    throw new Error(`${rule}: the branch ${where} is no frame: stride ${stride}, ${width} x ${height}, developed ${crop.join(' x ')} (half of it ${u16(p0 + 6)}, ${u16(p1 + 6)} from +${u16(p0 + 2)}, +${u16(p1 + 2)})`);
  }
  return { at, len: x.len, F: 8, bits: SRC_BAYER_BITS, format, stride, width, height, crop, corner: [u16(p0 + 2), u16(p1 + 2)] };
}

// The RAW path of the E144 family's REC version (docs/hle-gaps/4.3.md 4.3.113; D, read on E137, E144 and E148): what
// a RAW picture's route needs beside recImageQueue's reading (src/lab/rec.mjs image_queue). The functions are REC's own by their trace names:
// rec_raw_exec (the file buffer: the strip, the header area, the preview's room and the header table's size),
// rec_raw_make_image (the codec's start, the preview's encode, rec_ImgPro_Orf_Result, rec_raw_copy_wbdata, the codec's
// end, the header), rec_raw_cic_start, rec_raw_cic_wait_for_end. A form below is its bytes (null: any) and
// at, its little-endian fields {name: [bytes, offset, ..]}; a field with several offsets must hold one value.
// Returned: {cic: {init, base, irq}, orf_result, orf (rec.mjs orfResult's fields), room_fn (the settings read of the
// preview's room), header (the header area's bytes), strip {bytes, gap (the header table's size,
// rounded up: the bytes between the white-balance data and the strip), width, rows, depth}, copy {fn, strip, wb, wb_bytes, table,
// table_bytes} (the library's copy and where its three calls return: the uncompressed strip's, the white-balance
// data's and the header table's), types
// [the record's two file type fields], corner {settings (the function that
// reads them), of: [[setting, the record's field, the margin added], the same for the top]}}
const RAW_FORMS = {
  room: [{ form: [0xfc, 0xcc, ...N4, 0x90, 0x00, 0x85, null, 0xdd], at: { room: [4, 2], ctx: [1, 9] } }],
  // after the call that asks the header table's size: the size rounded up to unit + 1 bytes (`add 511,d0; add d1,d2;
  // and -512,d0`), before the strip's place is summed: the file's address, the room, that size, the header area
  round: [{ form: [0xfa, 0x07, null, null, 0xfa, 0xc0, null, null, 0xe6, 0xfc, 0xe0, ...N4], at: { addr: [2, 2], unit: [2, 6], mask: [4, 11] } }],
  strip: [{
    form: [
      0xfc, 0xcc, ...N4, 0xe4, 0xf8, 0x12, 0x04, 0xfc, 0xcc, ...N4, 0xf8, 0x12, 0x08, 0x2c, null, null, 0xf8, 0x72,
      0x0c, 0x2c, null, null, 0xf8, 0x72, 0x0e, 0x80, null, 0xf8, 0x52, 0x10, 0x00, 0xf8, 0x52, 0x11, 0xdd],
    at: { header: [4, 2], bytes: [4, 12], width: [2, 20], rows: [2, 26], depth: [1, 32] } }],
  total: [{ form: [0xfc, 0xc2, ...N4], at: { total: [4, 2] } }],
  // the codec's error: the tag 2 (uncompressed), then the copy with the source, the destination and the bytes the
  // start was given
  copy: [{
    form: [
      0x9a, 0x08, 0xf1, 0x6a, 0x72, 0xf1, 0xe8, 0xfa, 0x13, null, null, 0x80, 0x02, 0xfa, 0x73, null, null, 0xf0,
      0x04, 0xf8, 0x20, 0x04, 0x72, 0xdd],
    at: {} }],
  // the header's table: the copy from the firmware's own data (its place src given to a function that answers the
  // address to read it at), and right after it the function that gives its size
  table: [{
    form: [
      0xfc, 0xcc, ...N4, 0xa0, 0x00, 0xc9, 0x05, 0x00, 0xca, null, 0xdd, ...N4, null, null, 0xf1, 0xe1, 0xfc, 0xcc,
      ...N4, 0x98, 0xdd, ...N4, null, null, 0x1c, 0xdf, null, null, 0xfc, 0xcc, ...N4, 0xde, 0x00, 0x00],
    at: { src: [4, 2], alias: [4, 14], bytes: [4, 24, 42] } }],
  wb: [{
    form: [
      0x0c, 0xfa, 0x07, null, null, 0x99, 0xe4, 0xf1, 0xe0, 0xfc, 0xd0, ...N4, 0xfc, 0xcc, ...N4, 0xdd],
    at: { addr: [2, 3], preview: [4, 11], bytes: [4, 17] } }],
  // rec_ImgPro_Orf_Result's reads of its two records, in E144's and E148's order and in E137's
  orf: [{
    form: [
      0x5f, null, 0x92, 0xfa, 0xd3, null, null, 0xf0, 0x43, 0xfa, 0xd2, null, null, 0xf9, 0x14, null, 0xf1, 0xe1,
      0xf1, 0x79, 0xf8, 0x61, 0x28, 0xcd, ...N4, 0xf0, 0x43, 0x99, 0xf9, 0x14, null, 0xf1, 0x61, 0xf8, 0x01, null,
      0x5c, null, 0x85, 0x01, 0xfa, 0x14, null, null, 0x5c, null, 0x0c, 0xfa, 0x10, null, null, 0x5c, null, 0xfc,
      0xcc, ...N4, 0xfa, 0x10, null, null, 0x5c, null, 0xfa, 0x40, null, null, 0x5c, null, 0xf9, 0x14, null, 0xf1,
      0x62, 0xf8, 0x02, null],
    at: { p: [1, 1, 67], prev: [2, 5], base: [2, 11], size: [1, 15, 33, 76], len: [1, 38, 81], x: [1, 40, 48, 55, 73], preview: [4, 58], thumb: [2, 70] } }, {
    form: [
      0x5f, null, 0x92, 0xfa, 0xd3, null, null, 0xf0, 0x43, 0xfa, 0xd2, null, null, 0xf9, 0x14, null, 0xf1, 0x58,
      0xf1, 0xe0, 0xf8, 0x64, 0x28, 0x0c, 0x84, 0xcd, ...N4, 0xf0, 0x43, 0xf9, 0x14, null, 0xf1, 0x58, 0xf1, 0xe0,
      0xf8, 0x04, null, 0x5c, null, 0x80, 0x01, 0xfa, 0x10, null, null, 0x5c, null, 0xfc, 0xcc, ...N4, 0xfa, 0x14,
      null, null, 0x5c, null, 0xfa, 0x10, null, null, 0x5c, null, 0xfa, 0x40, null, null, 0x5c, null, 0xf9, 0x14,
      null, 0xf1, 0x62, 0xf8, 0x02, null],
    at: { p: [1, 1, 69], prev: [2, 5], base: [2, 11], size: [1, 15, 34, 78], len: [1, 41, 83], x: [1, 43, 51, 63, 75], preview: [4, 54], thumb: [2, 72] } }],
  // the codec driver: its init attaches the handler to the IRQ, its start enables 508
  attach: [{ form: [0x85, null, 0x2c, null, null, 0xfc, 0xdc, ...N4, 0xdd], at: { irq: [2, 3] } }],
  enable: [{ form: [0x2c, 0xfc, 0x01, 0xfc, 0x81, ...N4], at: { reg: [4, 5] } }],
  // TAKE's fill of the file type stores it a second time, behind the second slot's: TYPE_COPY bytes on
  copied: [{ form: [0xf1, 0xe8, 0xf0, 0x60, 0xf1, 0xec, 0xfa, 0x70, null, null, 0xfc, 0xcc], at: { to: [2, 8] } }],
  // TAKE's EXIF set, right before the dates: the settings of the developed picture's left and top, each with the frame's
  // margin added (`add 12,d0`), into the shot's record
  corner: [{
    form: [
      0x2c, null, null, 0x90, 0x00, 0x04, 0xdd, ...N4, null, null, 0x5c, 0x08, 0x28, null, 0xfa, 0x70, null, null,
      0x2c, null, null, 0x90, 0x00, 0x04, 0xdd, ...N4, null, null, 0x5c, 0x08, 0x28, null, 0xfa, 0x70, null, null,
      0x5c],
    at: { left: [2, 1], xadd: [1, 16], x: [2, 19], top: [2, 22], yadd: [1, 37], y: [2, 40] } }],
  // REC's own fill of the same two fields from the same two settings (E137 0x503dc2d6, E144 0x503f2d66, E148 0x503f7637)
  again: [{
    form: [
      0x2c, null, null, 0x90, 0x00, 0x04, 0xdd, ...N4, null, null, 0x28, null, 0xfa, null, null, null, 0x2c, null,
      null, 0x90, 0x00, 0x04, 0xdd, ...N4, null, null, 0x28, null, 0xfa, null, null, null],
    at: { left: [2, 1], xadd: [1, 14], x: [2, 17], top: [2, 20], yadd: [1, 33], y: [2, 36] } }],
};
const TYPE_COPY = 4, RAW_TABLE_SPAN = 0x40, RAW_FILL_SPAN = 0x180, RAW_DRIVER_SPAN = 0x100;
// a form's match at p: {at, end, its fields' values}, or null
function matchAt(img, p, { form, at }) {
  if (!bytesAt(img, p, form)) return null;
  const v = { at: p, end: p + form.length };
  for (const [name, [n, ...places]] of Object.entries(at)) {
    const all = places.map((o) => { let x = 0; for (let k = 0; k < n; k++) x += img[p + o + k] * 2 ** (8 * k); return x; });
    if (all.some((x) => x !== all[0])) return null;
    [v[name]] = all;
  }
  return v;
}
// type: where TAKE's fill makes the shot's file type, the record's field it goes to and the settings' reads (rec.mjs typeFill); settings: the
// settings' read recImageQueue found in TAKE's fill
export function recRawQueue(img, rec, E, { type, settings: getter }) {
  const rule = 'recRawQueue', no = (why) => { throw new Error(`${rule}: ${why}`); };
  const scan = recTraceScan(img, rule) ?? no('no REC trace table');
  const traced = (name) => recTraced(img, scan, rule, name, REC_ENTRY_TRACE) ?? no(`no function holds the trace of "${name}"`);
  const calls = (fn, span) => bodyOf(img, fn, span).map((p) => ({ at: p, ...callAt(img, p) })).filter((c) => c.to !== undefined);
  const matches = (form, from, to) => RAW_FORMS[form].flatMap((t) => {
    const m = [], [first] = t.form;
    for (let p = img.indexOf(first, Math.max(0, from)); p >= 0 && p < to; p = img.indexOf(first, p + 1)) { const x = matchAt(img, p, t); if (x) m.push(x); }
    return m;
  });
  const one = (what, form, from, to) => { const m = matches(form, from, to); return m.length === 1 ? m[0] : no(`${m.length} of ${what}${m.length ? ` (${m.map((x) => D(x.at)).join(', ')})` : ''}, want one`); };
  const callTo = (m) => callAt(img, m.end - 1)?.to;
  const exec = traced('rec_raw_exec'), make = traced('rec_raw_make_image'), start = traced('rec_raw_cic_start'), wait = traced('rec_raw_cic_wait_for_end');
  const wbdata = traced('rec_raw_copy_wbdata'), header = traced('rec_raw_make_header'), result = traced('rec_ImgPro_Orf_Result'), created = traced('rec_ImgPro_CreateParam'), param = traced('rec_ImgPro_ImageParam');
  // rec_raw_make_image's steps in their order, the preview's encode with rec_jpeg_make_image's run and release (E, what
  // rec.mjs jpegPoints reads)
  const mk = calls(make, REC_IMAGE_SPAN).map((c) => c.to), steps = [start, created, param, E.run - 0x50000000, result, E.release - 0x50000000, wbdata, wait, header];
  if (JSON.stringify(mk.filter((to) => steps.includes(to))) !== JSON.stringify(steps)) no(`rec_raw_make_image ${D(make)} calls ${mk.map(D).join(', ')}: not the steps ${steps.map(D).join(', ')} once each in this order`);
  if (calls(exec, REC_IMAGE_SPAN).filter((c) => c.to === make).length !== 1) no(`rec_raw_exec ${D(exec)} does not call rec_raw_make_image ${D(make)} once`);
  const startCalls = calls(start, REC_FN_SPAN), driver = startCalls.at(-1)?.to, end = startCalls.at(-1)?.at;
  const room = one("the read of the preview's room in rec_raw_cic_start", 'room', start, end), strip = one("the strip's sizes in rec_raw_cic_start", 'strip', start, end + 1);
  const totals = matches('total', exec, exec + REC_IMAGE_SPAN);
  if (!totals.length || totals.some((t) => t.total !== strip.header + strip.bytes)) no(`rec_raw_exec ${D(exec)} asks for ${totals.map((t) => t.total).join(', ')} bytes, not the header area ${strip.header} and the strip ${strip.bytes}`);
  const copy = one("the uncompressed strip's copy", 'copy', wait, wait + REC_IMAGE_SPAN), wb = one("the white-balance data's copy", 'wb', wbdata, wbdata + REC_FN_SPAN);
  const sizeAt = room.end - 1 + (callAt(img, room.end - 1)?.len ?? 0) + 1, sizeFn = callAt(img, sizeAt)?.to ?? no("rec_raw_cic_start asks no table's size after the preview's room");
  const round = one("the header table's size rounded up in rec_raw_cic_start", 'round', sizeAt + callAt(img, sizeAt).len, sizeAt + callAt(img, sizeAt).len + 1);
  if (round.addr !== wb.addr || (round.mask ^ round.unit) !== -1) no(`the header table's size at ${D(round.at)} is rounded by ${round.unit} and ${h8(round.mask)}, the file's address the packet's +${round.addr}, want +${wb.addr}`);
  const table = one("the header table's copy before its size's function", 'table', sizeFn - RAW_TABLE_SPAN, sizeFn), tableCall = table.at + 29, tableTo = callAt(img, tableCall)?.to;
  if (tableTo === undefined || table.end !== sizeFn + 9 || tableTo !== callTo(copy)) no(`the header table's copy ${D(table.at)} calls ${D(tableTo ?? 0)} and ends at ${D(table.end)}, want the strip's copy ${D(callTo(copy) ?? 0)}, before the size's function ${D(sizeFn)}`);
  if (callTo(copy) === undefined || callTo(copy) !== callTo(wb)) no(`the strip's copy calls ${D(callTo(copy) ?? 0)}, the white-balance data's ${D(callTo(wb) ?? 0)}: want one function`);
  // rec_raw_copy_wbdata's calls: the trace, the shot's thumbnail handle, its address, the preview's room, the copy
  const wbCalls = calls(wbdata, REC_FN_SPAN).filter((c) => c.at < wb.end).map((c) => c.to);
  if (wbCalls.length !== 5 || wbCalls[3] !== callTo(room) || wbCalls[4] !== callTo(wb)) no(`rec_raw_copy_wbdata ${D(wbdata)} calls ${wbCalls.map(D).join(', ')}: want the trace, the thumbnail's handle, its address, the room's function ${D(callTo(room))} and the copy`);
  const orf = one("the records' part of rec_ImgPro_Orf_Result", 'orf', result, result + REC_FN_SPAN);
  // the preview's room is asked for by rec_raw_exec too, and the records' indexes are rec_jpeg_make_image's (E)
  const rooms = matches('room', exec, bodyOf(img, exec, REC_IMAGE_SPAN).at(-1));
  if (!rooms.length || rooms.some((r) => r.room !== room.room || r.ctx !== room.ctx)) no(`the preview's room is the setting ${room.room}, ${room.ctx} in rec_raw_cic_start, ${rooms.map((r) => `${r.room}, ${r.ctx}`).join(' and ') || 'none'} in rec_raw_exec ${D(exec)}`);
  if (orf.prev !== E.view || orf.thumb !== E.thumb) no(`rec_ImgPro_Orf_Result ${D(result)} takes the records of the preview and the thumbnail by the packet's +${orf.prev} and +${orf.thumb}, Jpeg_Result by +${E.view} and +${E.thumb}`);
  if (wb.addr !== rec.jpeg.image.addr || wb.preview !== orf.preview || wb.preview + wb.bytes !== strip.header) no(`the header area of ${strip.header} bytes is not the preview's place ${orf.preview} and the white-balance data's ${wb.bytes} after ${wb.preview} at the packet's +${wb.addr}`);
  // the codec's driver
  const attach = one("the codec's interrupt attach before its start", 'attach', driver - RAW_DRIVER_SPAN, driver), enable = one("the codec's enable", 'enable', driver, driver + 2 * REC_IMAGE_SPAN);
  // the developed picture's left and top, which rec_ImgProCtrl_Src_Bayer and the header's maker note (0x0612, 0x0613) read
  const S = srcBayerStill(img), [x, y] = S?.corner ?? no("rec_ImgProCtrl_Src_Bayer's normal-still branch is not found by its form");
  const corners = matches('corner', 0, img.length).filter((m) => m.x === x && m.y === y), corner = corners.length === 1 ? corners[0] : no(`${corners.length} fills of the developed picture's corner (+${x}, +${y})${corners.length ? ` (${corners.map((m) => D(m.at)).join(', ')})` : ''}, want one`);
  const settings = callAt(img, corner.at + 6).to;
  if (settings !== callAt(img, corner.at + 27)?.to) no(`the corner's two settings at ${D(corner.at)} are read by two functions`);
  if (corner.left === corner.top || corner.left % 16 !== corner.top % 16 || 2 * corner.xadd !== S.width - S.crop[0] || 2 * corner.yadd !== S.height - S.crop[1]) no(`the corner's fill ${D(corner.at)} adds ${corner.xadd} and ${corner.yadd} to the settings ${corner.left} and ${corner.top}: not two of one kind, or not the frame's margins`);
  const again = matches('again', 0, img.length).filter((m) => m.x === x && m.y === y), fill = (m) => [m.left, m.top, m.xadd, m.yadd, callAt(img, m.at + 6)?.to, callAt(img, m.at + (m.end - m.at) / 2 + 6)?.to].join();
  if (again.length !== 1 || fill(again[0]) !== [corner.left, corner.top, corner.xadd, corner.yadd, settings, settings].join()) no(`the corner's fill ${D(corner.at)} takes the settings ${corner.left} and ${corner.top}, REC's own of the same fields ${again.map((m) => `(${D(m.at)}) ${m.left} and ${m.top}`).join(', ') || 'is not found'}: want one, and the same settings, margins and function`);
  if (strip.width !== S.stride || strip.rows !== S.height || strip.depth !== S.bits || strip.bytes !== S.stride / 10 * 16 * S.height) no(`the strip of ${strip.width} x ${strip.rows}, ${strip.depth} bits, ${strip.bytes} bytes is not the Bayer source ${D(S.at)}, ${S.stride} x ${S.height}, ${S.bits} bits`);
  const copied = one("the file type's copy in TAKE's fill", 'copied', type.from, type.from + RAW_FILL_SPAN);
  if (copied.to !== type.at + TYPE_COPY) no(`the file type goes to +${type.at} and its copy to +${copied.to}, not ${TYPE_COPY} bytes on`);
  if (type.quality.fn !== type.raw.fn) no(`the file type's two settings are read by ${h8(type.quality.fn)} and ${h8(type.raw.fn)}: want one function`);
  checkFields(rule, 'the packet', rec.packet.size, [["the preview's index", orf.prev, 1], ["the thumbnail's index", orf.thumb, 1], ["the image's address", wb.addr, 4]]);
  checkFields(rule, "the shot's record", rec.exif.size, [['the file type', type.at, 2], ["the file type's copy", copied.to, 2], ["the corner's left", x, 2], ["the corner's top", y, 2]]);
  checkFields(rule, 'a destination record', orf.size, [['the address', 0, 4], ['the length', orf.len, 4]]);
  // every address the lab is given, by one look: the lab runs the functions, and writes where two of them say
  const own = [...[exec, make, start, wait, wbdata, header, result, created, param].map((fn) => { const p = bodyOf(img, fn, REC_PARAM_SPAN).at(-1); return [fn, p + 1]; }), [table.at, table.end], [corner.at, corner.end], [attach.at, attach.end]];
  const code = (name, o, fn) => checkCode(rule, img, own, name, o, fn), back = (at) => 0x50000000 + at + callAt(img, at).len;
  const fns = { room_fn: code("the function of the preview's room", callTo(room)), copy_fn: code("the library's copy", callTo(copy)), wb_handle: code("the thumbnail's handle", wbCalls[1]), wb_at: code("the thumbnail's address", wbCalls[2]),
    settings: code("the corner's settings", settings), table_at: code("the function of the header table's place", callAt(img, table.at + 13)?.to) };
  code("the read of the file type's settings", type.quality.fn - 0x50000000);
  if (fns.room_fn !== getter || fns.settings !== getter) no(`the settings are read by ${h8(fns.room_fn)} for the preview's room and by ${h8(fns.settings)} for the corner, by ${h8(getter)} in TAKE's fill: want one function`);
  const { base } = imageBase(img);
  if (table.src < base || table.src + table.bytes > base + img.length) no(`the header table ${h8(table.src)}, ${table.bytes} bytes, lies outside the image at ${h8(base)}`);
  return { cic: { init: checkCode(rule, img, own.filter(([from]) => from !== attach.at), "the codec's init", attach.at), base: enable.reg - 8, irq: attach.irq }, orf_result: 0x50000000 + result,
    orf: { prev: orf.prev, thumb: orf.thumb, record: null, base: orf.base, size: orf.size, len: orf.len, preview: orf.preview, room: room.room, room_ctx: room.ctx },
    room_fn: fns.room_fn, header: strip.header, strip: { bytes: strip.bytes, gap: table.bytes + round.unit & round.mask, width: strip.width, rows: strip.rows, depth: strip.depth },
    copy: { fn: fns.copy_fn, strip: back(copy.end - 1), wb: back(wb.end - 1), wb_bytes: wb.bytes, table: back(tableCall), table_bytes: table.bytes, table_src: table.src, table_at: fns.table_at, wb_handle: fns.wb_handle, wb_at: fns.wb_at },
    types: [type.at, copied.to], corner: { settings: fns.settings, of: [[corner.left, x, corner.xadd], [corner.top, y, corner.yadd]] } };
}
