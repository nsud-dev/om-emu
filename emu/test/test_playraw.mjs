// A RAW picture beside JPEGs under control camapp 1 (src/lab/camapp.mjs S-PLAYSEQ, S-PLAYCOMP, S-CARD;
// docs/model-survey.md finding 108): the GUI is told that it is RAW, and card_images counts it.
//   playRawSession    E143, E146, E147: a RAW picture taken, then PLAY and OK under camapp 1 and under camapp 3 (the play
//                     module natively): the image type as the GUI's own call gets it back, the kind of the menu OK opens
//                     (RAW's, not JPEG's) and card_images, the same with both; a JPEG's under camapp 1. The count on a
//                     card with a JPEG, a movie file, a RAW picture and a RAW + JPEG one: three, the movie is none and
//                     the pair one, and after an erase two; in the second slot (E143, E146; the lab has no second slot on
//                     E147) its own. A RAW + JPEG picture has a type and a menu of its own, the same under both.
//                     Controls: the type changed to a JPEG's on its way, the log still saying RAW, opens
//                     the JPEG menu, with a RAW picture and with a pair; the rule refusing a pair, and throwing with a
//                     JPEG (its pattern twice, no reset jump), leaves the JPEG menu and one line in the log; the database's count of JPEGs alone, as card_images was, is not the pictures'
//   playRequestSession E118, E120, E122, whose GUI asks S-PLAYSEQ for the type by a request: the same for a JPEG and for a
//                     RAW file put on the card (made here, a header and no picture), with the control of the type
//   playPairSession   the other bodies (bin/test.mjs has it on E137, E144 and E148): a pair put on the card, a JPEG taken
//                     and a RAW file of its number, and a RAW file alone, under camapp 1
//   pictureTypeUnits  the rule that reads a pair's flag and type (src/fw/facts-picturetype.mjs) on this body's image, and
//                     on copies of it with one of its parts changed
//   keptTypeUnits     the rule's answer kept for an image: no second search of it, another image read again, the flags of
//                     the picture's entry read each time
//   node emu/test/test_playraw.mjs      (OM_EMU_MODEL=... for another body)
//   node emu/test/test_playraw.mjs --rule      the units alone, on any body
import { fileURLToPath } from 'node:url';
import { openVolume } from '../refs/volume.mjs';

const QUALITY = 10, KIND = { J: [1, 0], R: [4, 1], P: [1, 1] };     // MODE_QUALITY and MODE_RAW: JPEG, RAW, RAW + JPEG
const PUT = { M: 'MOV', O: 'ORF', B: 'ORF' };                       // files put on the card: a movie, a RAW file made here (B: of the number before)
// the GUI's call of its get_img_type, answered by the component or in its place by S-PLAYCOMP
const GET_IMG_TYPE = 0x50ACF174;
// these send the play module the synchronous request 2 (getImageType) and read the first halfword of its response
export const BY_REQUEST = ['E118', 'E120', 'E122'], BY_MODULE = ['E143', 'E146', 'E147'];   // (these run the module natively too)
const SYNC_REQUEST = 0x50AD4166, SYNC_RESPONSE_GET = 0x50AD46B4, SYNC_RESPONSE = 0x60360C88, SYNC_IMAGE_TYPE = 2;
// The wizard's context keeps its kind at +12: the accessors `movhu (12,a0),d0; retf` and `movhu d0,(12,a0); retf`, found by
// their bytes and the class's next ones. The menu's entry clears the kind by the second: what it held is the menu's
const KIND_ACCESSORS = Buffer.from('f8700cde0000f8600cde0000920062fcccffff0000f87204f87208f8720c', 'hex'), RAW_MENU = 7, JPEG_MENU = 8, PAIR_MENU = 9;
const FIELDS = Buffer.from('9f58f17bf0432256', 'hex');              // the file type function's reads of the kind and the flags
const JPEG_TYPE = 1, RAW_TYPE = 4, PAIR_TYPE = 5, MOVIE_TYPE = 3840, JPEG_KIND = 1;
const WIZARD = /\/ID_ST_WIZARD_MENU_ENTRY$/, J = JSON.stringify;
const tester = () => { const bad = []; let checks = 0; return { bad, ok: (c, what) => { checks++; if (!c) bad.push(what); }, get checks() { return checks; } }; };

const madeRaw = () => { const b = Buffer.alloc(4096); b.write('IIRO', 'latin1'); b.writeUInt32LE(8, 4); return b; };
const folder = (card) => { const v = openVolume((lba, n) => card.read(lba, n)); return v.list(v.find('DCIM')).find((e) => /^\d{3}/.test(e.name)).name; };
// the control's hand on the image type: the GUI gets a JPEG's, whoever answers, and the log says what it said
const jpegTold = (ca, response) => {
  const comp = ca.play_component, answer = ca.play_answer, sim = ca.s.lab.sim;
  ca.play_component = function (name, h, r) { return comp.call(this, name, name === 'get_img_type' ? { finish: (q, o) => h.finish(q, { ...o, d0: JPEG_TYPE }) } : h, r); };
  ca.play_answer = function (p) { answer.call(this, p); if (p.sync === SYNC_IMAGE_TYPE) sim.write(sim.u32(response) >>> 0, Uint8Array.of(JPEG_TYPE, 0)); };
};
// the control of a rule that refuses: the lab's copy of the image with the flags' offset changed
const ruleRefused = (ca) => {
  const lab = ca.s.lab, img = Uint8Array.from(lab.image), b = Buffer.from(img.buffer);
  for (let i = b.indexOf(FIELDS); i >= 0; i = b.indexOf(FIELDS, i + 1)) img[i + 7] = 87;
  lab.image = img;
};
// controls of a rule that throws: the choice of the image type a second time, in the image's unused end; and the reset head's jump gone
const CHOICE_AT = /\xaa\x00\xc0[^]\xaa\x0e\xc1[^]\x56\xfc\xdc[^]{4}\xf3\x88\xf0\xf4/;
const choiceTwice = (image) => {
  const img = Uint8Array.from(image), b = Buffer.from(img.buffer), at = b.toString('latin1').search(CHOICE_AT), to = b.lastIndexOf(Buffer.alloc(64, 0xFF));
  if (at < 0 || to < 0) throw new Error('test: no choice of the image type, or no unused bytes');
  b.copy(b, to + 16, at, at + 19);
  return img;
};
const headGone = (image) => { const img = Uint8Array.from(image); for (let o = 0; o < 0x400; o++) if (img[o] === 0xfc && img[o + 1] === 0xdc && img[o + 6] === 0xf0 && img[o + 7] === 0xf4) img[o + 7] = 0xcb; return img; };
// (the pack's thermistor, S-PACKTEMP, reads its table from this image too: it gets the intact one)
const withImage = (change) => (ca) => {
  const { lab, pack_temp } = ca.s, intact = lab.image, damaged = change(intact), pairs = pack_temp.pairs;
  pack_temp.pairs = () => { lab.image = intact; try { return pairs(); } finally { lab.image = damaged; } };
  lab.image = damaged;
};

// A session: the pictures of shots taken (or put on the card), then PLAY. menu: OK too: the types the GUI's call got, what
// the log says, the menu's kind. erase: the newest erased in playback. second: a card for the second slot
async function run({ camapp = '1', shots, menu = false, erase = false, second = null, before = null, playing = null }) {
  const { loadImage, loadBlock, loadNand, createHash } = await import('../checks/lib/env.mjs');
  const { Player } = await import('../src/lab/player.mjs');
  const { PLAYER_PARSER } = await import('../scenarios/session_replay.mjs');
  const { SdCard } = await import('../src/lab/sdcard.mjs');
  const { MODEL, A, fact } = await import('../src/fw/model.mjs'), { runtime, BASE } = await import('../src/lab/hle.mjs');
  const { DCF_COUNTS_E143 } = await import('../src/fw/facts-const.mjs');
  const first = new SdCard(), out = { card: first };
  if (second) { second.state = 'idle'; second.selected = false; second.bus4 = false; }
  const pl = new Player({ ...PLAYER_PARSER, no_browser: true, idle: 'off', a15: 'on', out: '<out>', no_wait_on_error: true, camapp },
    { rom: loadImage(), resBlock: loadBlock(), nand: loadNand(), createHash, wallClock: () => performance.now() / 1000, card: { open: () => first, save() {} }, ...(second && { card2: { open: () => second, save() {} } }) });
  try {
    pl.open_session();
    const s = pl.session, lab = s.lab, ca = s.camapp, types = [], kinds = [], lines = [], take = ca.take_log.bind(ca);
    ca.take_log = () => { const x = take(); lines.push(...x); return x; };           // (each step takes the log into its record)
    const idle = (ms) => { const to = lab.lab_time() + ms * 1e6; while (lab.lab_time() < to) s.idle_slice(Math.min(to, lab.lab_time() + 50e6)); };
    const key = (k, d, ms) => { s.key(k, d); ca.pump(); idle(ms); }, press = (k, ms = 1200) => { key(k, 'down', 150); key(k, 'up', ms); };
    if (menu) {
      // (read where the GUI's call returns, or its response is fetched, after whoever answered it)
      const tap = (at, fn) => (lab.hooks.has(runtime(at)) ? lab.wrap(at, (prev) => (h, r) => { fn(r); return prev(h, r); }) : lab.observe(at, (l, r) => fn(r), 'test: the image type'));
      if (BY_REQUEST.includes(MODEL)) {
        let id = null;
        tap(A(SYNC_REQUEST), (r) => { id = r.d0 >>> 0; });
        tap(A(SYNC_RESPONSE_GET), () => { if (id === SYNC_IMAGE_TYPE) types.push(lab.sim.u32(lab.sim.u32(A(SYNC_RESPONSE)) >>> 0) & 0xFFFF); });
      } else tap(A(GET_IMG_TYPE), (r) => {
        const ret = r.mdr >>> 0;
        lab.hook_rt(ret, (h, rr) => { lab.hooks.delete(ret); types.push(rr.d0 & 0xFFFF); lab.passthrough(rr); }, 'test: get_img_type\'s return');
      });
      const rom = Buffer.from(loadImage()), at = rom.indexOf(KIND_ACCESSORS);
      if (at < 0 || rom.indexOf(KIND_ACCESSORS, at + 1) >= 0) throw new Error(`${MODEL}: the wizard kind's accessors not found once`);
      lab.observe(BASE + at + 6, (l, r) => { kinds.push(lab.sim.u32((r.a0 >>> 0) + 12) & 0xFFFF); }, 'test: the wizard\'s kind');
    }
    before?.(ca, BY_REQUEST.includes(MODEL) ? A(SYNC_RESPONSE) : null);
    idle(1500);
    for (const [i, k] of [...shots].entries()) {
      if (k in PUT) {
        pl.run_input({ type: 'cardput', files: [{ path: `DCIM/${folder(first)}/P101000${k === 'B' ? i : i + 1}.${PUT[k]}`, base64: madeRaw().toString('base64') }] });
        if (pl.error) throw pl.error;
        idle(1500);
      } else { s.set_group(QUALITY, KIND[k]); idle(300); key('s1', 'down', 600); key('s2', 'down', 1200); key('s2', 'up', 50); key('s1', 'up', 800); }
    }
    const files = (card) => { const v = openVolume((lba, n) => card.read(lba, n)), dcim = v.find('DCIM'), d = dcim && v.list(dcim).find((e) => /^\d{3}/.test(e.name)); return d ? v.list(d).map((e) => e.name).filter((n) => /^P\w{3}\d{4}\./.test(n)).join(' ') : ''; };
    Object.assign(out, { files: files(first), count: ca.card_images(), jpegs: lab.sim.u32(fact('dcf.counts', DCF_COUNTS_E143) + 4 + 4 * JPEG_KIND) >>> 0 });
    if (second) Object.assign(out, { files2: files(second), count2: ca.card_images(1) });
    {                                                // each DCF kind's count another bit: what card_images adds up
      const at = fact('dcf.counts', DCF_COUNTS_E143) + 4, was = lab.sim.read(at, 32).slice(), put = Buffer.alloc(32);
      for (let k = 0; k < 8; k++) put.writeUInt32LE(1 << k, 4 * k);
      lab.sim.write(at, put); out.kinds = ca.card_images(); lab.sim.write(at, was);
    }
    playing?.(ca);
    press('play'); out.gui = s.status().gui_name;
    if (menu) {
      press('ok');
      out.menu = s.status().gui_name; out.types = [...new Set(types)].join(); out.kind = kinds.at(-1) ?? null;
      out.why = [...lines, ...ca.log].map(([, x]) => x).filter((x) => /answered as a JPEG on this body/.test(x));
      out.logged = [...new Set([...lines, ...ca.log].map(([, x]) => /^(?:getImageType|get_img_type): (\d+)$/.exec(x)?.[1]).filter(Boolean))].join();
    }
    if (erase) { press('delete'); press('up'); press('ok', 2700); out.left = { files: files(first), count: ca.card_images() }; }
  } finally { try { pl.close_session(); } catch { /* closed */ } }
  return out;
}

const THROWS = [['the choice of the type twice in the image', choiceTwice, /pictureTypes: 2 choices/], ['no jump in the reset head', headGone, /imageBase: 0 /]];
const COUNTED = 1 << 1 | 1 << 2 | 1 << 3 | 1 << 5;        // a .TIF is the kind 2; the kind 5 is one of playback's list too
const menuOf = (r) => `type ${r.types}, menu ${r.kind} (${r.menu})`, opens = (r, type, kind) => r.types === String(type) && r.kind === kind && WIZARD.test(r.menu);

export async function playRawSession() {
  const t = tester(), { ok } = t;
  try {
    const { MODEL_INFO } = await import('../src/fw/model.mjs');
    const raw = await run({ shots: 'R', menu: true }), own = await run({ shots: 'R', menu: true, camapp: '3' }), jpg = await run({ shots: 'J', menu: true }), told = await run({ shots: 'R', menu: true, before: jpegTold });
    ok([raw, own, told].every((r) => r.files === 'P1010001.ORF') && jpg.files === 'P1010001.JPG', `the cards: ${[raw, own, told, jpg].map((r) => r.files)}`);
    ok(opens(raw, RAW_TYPE, RAW_MENU) && opens(own, RAW_TYPE, RAW_MENU), `OK on a RAW picture: ${menuOf(raw)}, the play module natively ${menuOf(own)}`);
    ok(opens(jpg, JPEG_TYPE, JPEG_MENU), `OK on a JPEG: ${menuOf(jpg)}`);
    ok(told.logged === String(RAW_TYPE) && opens(told, JPEG_TYPE, JPEG_MENU), `(control) the type changed to a JPEG's on its way: the log says ${told.logged}, ${menuOf(told)}`);
    const pair = await run({ shots: 'P', menu: true }), pairOwn = await run({ shots: 'P', menu: true, camapp: '3' }), pairTold = await run({ shots: 'P', menu: true, before: jpegTold });
    ok([pair, pairOwn, pairTold].every((r) => r.files === 'P1010001.JPG P1010001.ORF' && r.count === 1), `the pairs' cards: ${[pair, pairOwn, pairTold].map((r) => `${r.files}, ${r.count} counted`)}`);
    ok(opens(pair, PAIR_TYPE, PAIR_MENU) && opens(pairOwn, PAIR_TYPE, PAIR_MENU), `OK on a RAW + JPEG picture: ${menuOf(pair)}, the play module natively ${menuOf(pairOwn)}`);
    ok(pairTold.logged === String(PAIR_TYPE) && opens(pairTold, JPEG_TYPE, JPEG_MENU), `(control) a pair's type changed to a JPEG's on its way: the log says ${pairTold.logged}, ${menuOf(pairTold)}`);
    const closed = await run({ shots: 'P', menu: true, before: ruleRefused });
    ok(closed.why.length === 1 && /its flags at \+87/.test(closed.why[0]) && opens(closed, JPEG_TYPE, JPEG_MENU), `(control) the rule refusing: ${closed.why.length} lines in the log (${closed.why[0]}), ${menuOf(closed)}`);
    for (const [what, change, why] of THROWS) {
      const r = await run({ shots: 'J', menu: true, playing: withImage(change) });
      ok(r.why.length === 1 && why.test(r.why[0]) && opens(r, JPEG_TYPE, JPEG_MENU), `(control) OK on a JPEG, ${what}: ${r.why.length} lines in the log (${r.why[0]}), ${menuOf(r)}`);
    }
    ok([raw, pair].every((r) => r.why.length === 0), `a refusal in the log of the others: ${J([raw.why, pair.why])}`);
    ok(raw.count === 1 && own.count === 1 && jpg.count === 1, `card_images: one RAW picture ${raw.count}, natively ${own.count}, one JPEG ${jpg.count}`);
    ok(raw.jpegs === 0, `(control) the database's count of JPEGs with one RAW picture: ${raw.jpegs}`);
    ok(raw.kinds === COUNTED, `card_images adds up the DCF kinds ${[0, 1, 2, 3, 4, 5, 6, 7].filter((k) => raw.kinds >> k & 1)}, want 1, 2, 3 and 5`);
    const mixed = await run({ shots: 'JMRP', erase: true });
    ok(mixed.files === 'P1010001.JPG P1010002.MOV P1010003.ORF P1010004.JPG P1010004.ORF' && mixed.count === 3, `a JPEG, a movie, a RAW and a RAW + JPEG picture: ${mixed.count} counted (${mixed.files})`);
    ok(mixed.jpegs === 2, `(control) the count of JPEGs there: ${mixed.jpegs}`);
    ok(mixed.left.files === 'P1010001.JPG P1010002.MOV P1010003.ORF' && mixed.left.count === 2, `the RAW + JPEG picture erased: ${mixed.left.count} counted (${mixed.left.files})`);
    if (MODEL_INFO.card_fs?.second_slot) {
      const two = await run({ shots: 'JRR', second: (await run({ shots: 'JR' })).card });
      ok(two.count === 3 && two.count2 === 2 && two.files2 === 'P1010001.JPG P1010002.ORF', `two cards: ${two.count} (${two.files}) and ${two.count2} (${two.files2})`);
    }
  } catch (e) { ok(false, `the session stopped: ${String(e?.stack ?? e).slice(0, 900)}`); }
  return t;
}

export async function playPairSession() {
  const t = tester(), { ok } = t, MODEL = process.env.OM_EMU_MODEL;
  try {
    const pair = await run({ shots: 'JB', menu: true }), told = await run({ shots: 'JB', menu: true, before: jpegTold }), jpg = await run({ shots: 'J', menu: true }), raw = await run({ shots: 'JO', menu: true });
    ok(pair.files === 'P1010001.JPG P1010001.ORF' && pair.count === 1, `${MODEL}: the pair's card: ${pair.files}, ${pair.count} counted`);
    ok(opens(pair, PAIR_TYPE, PAIR_MENU), `${MODEL}: OK on a RAW + JPEG picture: ${menuOf(pair)}`);
    ok(opens(jpg, JPEG_TYPE, JPEG_MENU), `${MODEL}: OK on a JPEG: ${menuOf(jpg)}`);
    ok(opens(raw, RAW_TYPE, RAW_MENU) && raw.count === 2, `${MODEL}: OK on a RAW file: ${menuOf(raw)}, ${raw.count} counted (${raw.files})`);
    for (const [what, change, why] of THROWS) {
      const r = await run({ shots: 'J', menu: true, playing: withImage(change) });
      ok(r.why.length === 1 && why.test(r.why[0]) && opens(r, JPEG_TYPE, JPEG_MENU), `${MODEL}: (control) OK on a JPEG, ${what}: ${r.why.length} lines in the log (${r.why[0]}), ${menuOf(r)}`);
    }
    ok(told.logged === String(PAIR_TYPE) && opens(told, JPEG_TYPE, JPEG_MENU), `${MODEL}: (control) a pair's type changed to a JPEG's on its way: the log says ${told.logged}, ${menuOf(told)}`);
  } catch (e) { ok(false, `${MODEL}: the session stopped: ${String(e?.stack ?? e).slice(0, 900)}`); }
  return t;
}

export async function pictureTypeUnits() {
  const t = tester(), { ok } = t;
  const { loadImage } = await import('../checks/lib/env.mjs'), { pictureTypes } = await import('../src/fw/facts-picturetype.mjs'), { MODEL } = await import('../src/fw/model.mjs');
  const img = Buffer.from(loadImage()), r = pictureTypes(img);
  if (BY_REQUEST.includes(MODEL)) { ok(/no choice of the image type/.test(r.skip), `${MODEL}: the rule reads ${J(r)}, want none`); return t; }
  ok(r.kind === 88 && r.flags === 86 && r.flag === 2 && r.file === 5 && r.pair === PAIR_TYPE, `${MODEL}: a pair's flag and type: ${J(r)}`);
  if (r.skip) return t;
  ok(r.types[1] === JPEG_TYPE && r.types[3] === RAW_TYPE && r.types[4] === MOVIE_TYPE && r.types.filter((x) => x === r.pair).length === 1, `${MODEL}: the types of a JPEG, a RAW, a movie and of a pair alone: ${r.types}`);
  // (controls) each value the rule gives or rests on changed by one byte, found by its bytes: every one is refused by name
  const has = (bytes) => img.indexOf(Buffer.from(bytes, 'hex')) >= 0, changed = (bytes, k, v) => {
    const o = [], b = Buffer.from(bytes, 'hex');
    for (let i = img.indexOf(b); i >= 0; i = img.indexOf(b, i + 1)) o.push(i);
    const c = Buffer.from(img); o.forEach((i) => { c[i + k] = v; }); return pictureTypes(c);
  };
  const refused = (what, got, why) => ok(why.test(got.skip ?? ''), `${MODEL}: (control) ${what}: ${J(got)}`);
  const EARLY = 'f0668a05f8e102a502c8', LATE = 'f062f8e002a002c9135818';      // the test's two forms
  const file = (v) => (has(EARLY) ? changed(EARLY, 3, v) : changed('8a05ccb400', 1, v));
  for (const v of [87, 90, 22]) refused(`the flags read at +${v}`, changed('9f58f17bf0432256', 7, v), /its flags at \+/);
  for (const v of [89, 24]) refused(`the kind read at +${v}`, changed('9f58f17bf0432256', 1, v), /kind at \+/);
  refused("the flag's mask changed, not its cmp", has(EARLY) ? changed(EARLY, 6, 4) : changed(LATE, 4, 4), /no test of a flag/);
  for (const v of [1, 3, 4, 9, 14]) refused(`the file type ${v} for a pair`, file(v), /places, want one/);
  for (const v of [2, 6, 7]) refused(`the file type ${v} for a pair`, file(v), /places, want one|is not its own|no handler of its own/);
  // (the component's `mov type,d2; bra` one after the other: 1, 2, 4, 5, then the movie's)
  const TYPES = '8a01ca258a02ca218a04ca1d8a05ca192e000f';
  for (const v of [1, 4, 9]) refused(`the image type ${v} for a pair`, changed(TYPES, 13, v), /is not its own/);
  for (const v of [6, 69, 255]) refused(`the image type ${v} for a pair`, changed(TYPES, 13, v), /no handler of its own/);
  for (const [k, what] of [[1, "a JPEG's"], [9, "a RAW's"], [18, "a movie's"]]) refused(`${what} image type changed`, changed(TYPES, k, 7), /gives the file type/);
  refused('the choice changed', changed('aa0ec13356fcdc', 1, 0x0d), /no choice/);
  return t;
}

export async function keptTypeUnits() {
  const t = tester(), { ok } = t;
  const { loadImage } = await import('../checks/lib/env.mjs'), { MODEL } = await import('../src/fw/model.mjs');
  const { CamApp, pictureTypesOf } = await import('../src/lab/camapp.mjs');
  let searches = 0;
  const counted = (img) => { const { indexOf } = img; img.indexOf = function (...a) { searches += 1; return indexOf.apply(this, a); }; return img; };
  const img = counted(Uint8Array.from(loadImage())), first = pictureTypesOf(img), once = searches;
  // a page of 25 pictures, half of them pairs by the flags in their entries
  const flags = Array.from({ length: 25 }, (_, k) => 2 * (k & 1)), ca = { play_cur: 0, play_list: flags.map((_, k) => ({ kind: JPEG_KIND, fnode: k + 1 })), s: { lab: { image: img } }, pair_refused: false, log: [], fnode_flags: (p) => flags[p.fnode - 1] };
  const type = (k) => CamApp.prototype.image_type.call(ca, k), page = () => ca.play_list.map((_, k) => type(k)).join('');
  const pair = BY_REQUEST.includes(MODEL) ? JPEG_TYPE : PAIR_TYPE, want = (odd, even) => flags.map((_, k) => (k & 1 ? odd : even)).join('');
  ok(once > 0 && page() === want(pair, JPEG_TYPE) && searches === once, `${MODEL}: a page's types ${page()}, ${searches - once} more searches of the image than the first look's ${once}`);
  flags.forEach((v, k) => { flags[k] = 2 - v; });
  ok(page() === want(JPEG_TYPE, pair) && searches === once, `${MODEL}: the flags in the entries changed: ${page()}`);
  if (first.skip) return t;
  for (const [what, change, why] of THROWS) {
    ca.s.lab.image = counted(change(img)); ca.pair_refused = false; ca.log = []; searches = 0;
    const got = page(), n = searches;
    ok(got === '1'.repeat(25) && page() === got && searches === n && ca.log.length === 1 && why.test(ca.log[0][1]), `${MODEL}: another image, ${what}: ${got}, ${J(ca.log)}, ${searches - n} more searches`);
  }
  ca.s.lab.image = img;
  ok(page() === want(JPEG_TYPE, pair), `${MODEL}: the first image again: ${page()}`);
  return t;
}

export async function playRequestSession() {
  const t = tester(), { ok } = t, MODEL = process.env.OM_EMU_MODEL;
  try {
    const jpg = await run({ shots: 'J', menu: true }), raw = await run({ shots: 'JO', menu: true }), told = await run({ shots: 'JO', menu: true, before: jpegTold });
    ok(opens(jpg, JPEG_TYPE, JPEG_MENU) && jpg.count === 1, `${MODEL}: OK on a JPEG: ${menuOf(jpg)}, ${jpg.count} counted`);
    ok(opens(raw, RAW_TYPE, RAW_MENU) && raw.count === 2 && raw.jpegs === 1, `${MODEL}: OK on a RAW file: ${menuOf(raw)}, ${raw.count} counted (${raw.files}), ${raw.jpegs} JPEG`);
    ok(told.logged === String(RAW_TYPE) && opens(told, JPEG_TYPE, JPEG_MENU), `${MODEL}: (control) the type changed to a JPEG's in the response: the log says ${told.logged}, ${menuOf(told)}`);
  } catch (e) { ok(false, `${MODEL}: the session stopped: ${String(e?.stack ?? e).slice(0, 900)}`); }
  return t;
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const M = process.env.OM_EMU_MODEL ?? 'E143', session = BY_REQUEST.includes(M) ? playRequestSession : BY_MODULE.includes(M) ? playRawSession : playPairSession;
  let bad = 0;
  for (const [what, run] of [["the rule of a pair's type", pictureTypeUnits], ["its answer kept for an image", keptTypeUnits], ...(process.argv.includes('--rule') ? [] : [["a RAW picture's menu and the picture count", session]])]) {
    const r = await run();
    console.log(`${what}: ${r.checks - r.bad.length}/${r.checks}`);
    r.bad.forEach((x) => console.log('  ', x));
    bad += r.bad.length;
  }
  process.exit(bad ? 1 : 0);
}
