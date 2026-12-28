// The rule for the image type the play component gives a picture (src/lab/camapp.mjs image_type; docs/model-survey.md
// finding 108): how the firmware tells a RAW + JPEG picture from a JPEG.
import { hex8 as h8 } from '../util/hex.mjs';
import { u32 } from '../util/bytes.mjs';
import { FLASH_VIEW } from './facts-const.mjs';
import { bytesAt, callAt, imageBase, oneAt } from './facts-scan.mjs';

// get_img_type's choice by the media API's file type: `cmp 0,d2; blt; cmp 14,d2; bgt; asl2 d2; mov TABLE,a0; mov
// (d2,a0),a0; jmp (a0)` (E143 0x50c4667b), each of the table's places a `mov type,d2` or a clear
const CHOICE = [0xaa, 0x00, 0xc0, null, 0xaa, 0x0e, 0xc1, null, 0x56, 0xfc, 0xdc, null, null, null, null, 0xf3, 0x88, 0xf0, 0xf4], FILE_TYPES = 15;
// the file type function's kind and flags in the fnode, a2: `mov K,a3; add a2,a3; movbu (a3),d0; add F,a2` (E143 0x5040196a)
const FIELDS = [0x9f, null, 0xf1, 0x7b, 0xf0, 0x43, 0x22, null], SPAN = 0x280, CALLS = 0x60;
// the thin function between the two on ten bodies: `exthu d0; mov 0,a0; call; exthu d0; ret [],4` (E137 0x502d1254)
const thin = (img, o) => { const c = bytesAt(img, o, [0x1c, 0x90, 0x00]) ? callAt(img, o + 3) : null; return c && bytesAt(img, o + 3 + c.len, [0x1c, 0xdf, 0x00, 0x04]) ? c.to : o; };
const s8 = (b) => b << 24 >> 24;
// the GUI's table of the wizard OK opens by the type, rows of {type, handler} up to the type 0: `mov TABLE,a1; mov a1,a0;
// add d0,a0; mov (a0),d0; cmp d2,d0; beq; setlb; cmp 0,d0; bne; jmp` (E143 0x510dbc88, the table 0x51311894; on E137 `mov
// TABLE,a1; add a1,a0; mov (a0),d0; cmp d3,d0; ...`, 0x50c8eecf)
const WIZARD = [[0x94, 0xf1, 0x60, 0x70, 0xa8, 0xc8, 0x18, 0xdb, 0xa0, 0x00, 0xc9, 0x05, 0xcc, 0x21, 0x01], [0xf1, 0x74, 0x70, 0xac, 0xc8, 0x18, 0xdb, 0xa0, 0x00, 0xc9, 0x05, 0xcc, 0x2c, 0x01]]
  .map((rest) => [0xfc, 0xdd, null, null, null, null, ...rest]), WIZARD_ROWS = 16;
// what the lab has of its own beside the rule: the fnode's fields as src/lab/storage.mjs reads them (REC.f kind, flags),
// and the types of a JPEG, a RAW and a movie by their file types (src/lab/camapp.mjs IMAGE_TYPES)
const FNODE_KIND = 88, FNODE_FLAGS = 86, KNOWN = [[1, 1], [3, 4], [4, 3840]];

// {kind, flags: the offsets of the DCF kind and the flags in a file's fnode; flag: the flag that makes a file of the kind 1
// a pair; file: the media API's file type of a pair; types: the image type of each file type 0..14; pair: a pair's}, or
// {skip} on a body without this component code (E118, E120 and E122, whose play module answers a request itself). The
// kind 1's test comes in two forms: `movhu (a2),dN; mov 5,d2; and 2,dN; cmp 2,dN; beq` (E143 0x504019b5), and `movhu
// (a2),d0; and 2,d0; cmp 2,d0; bne; a trace; mov 5,d2` (E130 0x502dc494). D on the 16 bodies: 88, 86, the flag 2 and the
// type 5 on each. Each value is held against a second place, or the rule refuses: the two offsets and the types of a
// JPEG, a RAW and a movie against the lab's own, the flag against its `cmp`, the pair's file type against the function's
// others (none gives it too), and its image type against the component's others and the wizard's table, which has a
// handler for it that no other type has
export function pictureTypes(img) {
  const at = oneAt(img, CHOICE, 'pictureTypes', 'choices of the image type'), skip = (why) => ({ skip: `pictureTypes: ${why}` });
  if (at === null) return skip('no choice of the image type by the file type');
  const { base } = imageBase(img), table = u32(img, at + 11) - base, inside = (o) => o >= 0 && o + 4 * FILE_TYPES <= img.length;
  if (!inside(table)) return skip(`the choice at ${h8(FLASH_VIEW + at)} has its table outside the image`);
  const types = Array.from({ length: FILE_TYPES }, (_, k) => {
    const o = u32(img, table + 4 * k) - base;
    return !inside(o) ? null : img[o] === 0x08 ? 0 : img[o] === 0x8a ? s8(img[o + 1]) & 0xffff : img[o] === 0x2e ? img[o + 1] | img[o + 2] << 8 : null;
  });
  if (types.includes(null)) return skip(`the table at ${h8(FLASH_VIEW + table)} leads to no 'mov type,d2' for the file type ${types.indexOf(null)}`);
  const odd = KNOWN.find(([k, type]) => types[k] !== type);
  if (odd) return skip(`the table at ${h8(FLASH_VIEW + table)} gives the file type ${odd[0]} the image type ${types[odd[0]]}, not ${odd[1]}`);
  // (the file type's call is the last but one before the choice, the last a trace of what it gave)
  const calls = [];
  for (let o = at - CALLS; o < at;) { const c = callAt(img, o); if (c && inside(c.to)) { calls.push(c.to); o += c.len; } else o += 1; }
  if (calls.length < 2) return skip(`no call of the file type function before ${h8(FLASH_VIEW + at)}`);
  const from = thin(img, calls.at(-2)), end = from + SPAN, name = `the file type function ${h8(FLASH_VIEW + from)}`;
  const fields = oneAt(img, FIELDS, 'pictureTypes', `reads of the fnode's kind and flags in ${name}`, from, end);
  if (fields === null) return skip(`${name} does not read an fnode's kind and flags`);
  const kind = img[fields + 1], flags = img[fields + 7];
  if (kind !== FNODE_KIND || flags !== FNODE_FLAGS) return skip(`${name} reads the fnode's kind at +${kind} and its flags at +${flags}, not +${FNODE_KIND} and +${FNODE_FLAGS}`);
  for (let o = fields; o < end; o++) {
    const n = (img[o + 1] ^ 0x43) >> 2;                                       // movbu (a3),dN; cmp 1,dN; beq
    if (img[o] !== 0xf0 || (img[o + 1] & 0xf3) !== 0x43 || n > 1 || img[o + 2] !== (0xa0 | 5 * n) || img[o + 3] !== 1 || img[o + 4] !== 0xc8) continue;
    const t = o + 4 + s8(img[o + 5]), m = (img[t + 1] ^ 0x62) >> 2;
    if (img[t] !== 0xf0 || (img[t + 1] & 0xf3) !== 0x62 || m > 1) break;
    const early = img[t + 2] === 0x8a, q = t + (early ? 4 : 2), flag = img[q + 2];
    if (!bytesAt(img, q, [0xf8, 0xe0 | m, null, 0xa0 | 5 * m, flag, early ? 0xc8 : 0xc9])) break;
    if (!early && !bytesAt(img, q + 7, [0x58, null, 0x04, 0x90, null, 0xdd, null, null, null, null, null, null, 0x8a])) break;
    const file = early ? img[t + 3] : img[q + 20];
    let given = 0;                                             // mov file,d2 from the first kind's test to the ret
    for (let k = o; k < end && !(img[k] === 0xdf && img[k + 1] === 0xf0); k++) if (img[k] === 0x8a && img[k + 1] === file) given += 1;
    if (given !== 1) return skip(`${name} gives the file type ${file}, a pair's, in ${given} places, want one`);
    const pair = types[file];
    if (!(pair > 0) || KNOWN.some(([, type]) => type === pair) || types.filter((x) => x === pair).length !== 1) return skip(`${name} gives a pair the file type ${file}, whose image type ${pair ?? '?'} is not its own`);
    const loads = WIZARD.map((form) => oneAt(img, form, 'pictureTypes', "loads of the wizard's table")).filter((x) => x !== null);
    const rows = loads.length === 1 ? u32(img, loads[0] + 2) - base : -1;
    if (rows < 0 || rows + 8 * WIZARD_ROWS > img.length) return skip("the wizard's table is not found");
    const handlers = new Map();
    for (let k = 0; k < WIZARD_ROWS && u32(img, rows + 8 * k) !== 0; k++) handlers.set(u32(img, rows + 8 * k), u32(img, rows + 8 * k + 4));
    const own = handlers.get(pair);
    if (own === undefined || [...handlers.values()].filter((x) => x === own).length !== 1) return skip(`the wizard's table at ${h8(FLASH_VIEW + rows)} has no handler of its own for a pair's image type ${pair}`);
    return { kind, flags, flag, file, types, pair };
  }
  return skip(`${name} has no test of a flag for the kind 1`);
}
