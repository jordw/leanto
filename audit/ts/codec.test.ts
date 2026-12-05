// Hostile JSON at the codecs (runtime/ts/runtime.ts §JSON codecs and the
// generated *.codec.ts): size, depth, duplicate keys, prototype keys.
import * as rt from "./probe/cur/ts/runtime.ts";
import { PtCodec, ShapeCodec, KeyCodec } from "./probe/cur/ts/Probe/Data.codec.ts";
function row(what: string, f: () => unknown) {
  const t0 = performance.now();
  let got: string;
  try { const v = f(); got = typeof v === "bigint" ? `${String(v).length}-digit bigint` : JSON.stringify(v, (_, x) => typeof x === "bigint" ? `${x}n` : x); }
  catch (e) { got = `THREW ${(e as Error).name}${e instanceof rt.DecodeError ? "" : " (not a DecodeError)"}: ${(e as Error).message.slice(0, 90)}`; }
  console.log(`${what}: ${got}  [${(performance.now() - t0).toFixed(0)} ms]`);
}
console.log("== big numbers (a Nat is a string of digits: no length limit)");
for (const d of [1e4, 1e5, 1e6]) row(`natCodec.decode of a ${d}-digit string`, () => rt.natCodec.decode("9".repeat(d)));
row("uintCodec(8).decode of a 1e6-digit string (parsed in full before the range check)", () => rt.uintCodec(8).decode("9".repeat(1e6)));
row("n53Codec.decode(JSON.parse('9007199254740993'))   // rounds in JSON.parse to 2^53", () => rt.n53Codec.decode(JSON.parse("9007199254740993")));
row("n53Codec.decode(JSON.parse('1e3'))", () => rt.n53Codec.decode(JSON.parse("1e3")));
row("n53Codec.decode(JSON.parse('4.0'))", () => rt.n53Codec.decode(JSON.parse("4.0")));
console.log("== duplicate keys: JSON.parse keeps the last silently");
row('PtCodec.decode(JSON.parse(\'{"x":"1","x":"2","y":"0"}\'))', () => PtCodec.decode(JSON.parse('{"x":"1","x":"2","y":"0"}')));
row('mapCodec rejects duplicate map keys: [["1","a"],["1","b"]]', () => rt.mapCodec(rt.natCodec, rt.stringCodec).decode([["1", "a"], ["1", "b"]]));
row('mapCodec with struct keys, duplicate by value', () => rt.mapCodec(PtCodec, rt.natCodec).decode([[{ x: "1", y: "2" }, "1"], [{ y: "2", x: "1" }, "2"]]));
console.log("== prototype keys");
row('PtCodec.decode(JSON.parse(\'{"__proto__":{"x":"9","y":"9"}}\'))', () => PtCodec.decode(JSON.parse('{"__proto__":{"x":"9","y":"9"}}')));
row("PtCodec.decode(Object.create({x:'1', y:'2'}))   // inherited fields", () => PtCodec.decode(Object.create({ x: "1", y: "2" })));
row('ShapeCodec.decode({tag:"constructor"})', () => ShapeCodec.decode({ tag: "constructor" }));
row('ShapeCodec.decode(Object.create({tag:"dot"}))   // inherited tag accepted', () => ShapeCodec.decode(Object.create({ tag: "dot" })));
row("({} as any).polluted after decoding {\"__proto__\":{\"polluted\":1}} everywhere", () => { rt.mapCodec(rt.stringCodec, rt.natCodec).decode(JSON.parse('[["__proto__","1"]]')); KeyCodec.decode(JSON.parse('{"name":"a","pt":{"x":"0","y":"0","__proto__":{"polluted":1}},"c":"red","u":"0","__proto__":{"polluted":1}}')); return ({} as any).polluted ?? "not polluted"; });
console.log("== depth (see deep.test.ts for the generated codecs)");
let nested: unknown = "0";
for (let i = 0; i < 20000; i++) nested = [nested];
const deepList: rt.Codec<unknown> = { encode: (v) => v as rt.Json, decode: (j, p = "$") => Array.isArray(j) ? deepList.decode(j[0], p + "[0]") : rt.natCodec.decode(j, p) };
row("a 20000-deep List (List (… Nat)) value through rt.listCodec nested 20000 times", () => { let c: rt.Codec<any> = rt.natCodec; for (let i = 0; i < 20000; i++) c = rt.listCodec(c); return c.decode(nested) !== undefined; });
console.log("== error messages carry attacker text");
row("natCodec.decode of a 1e6-char string: message length", () => { try { rt.natCodec.decode("x".repeat(1e6)); } catch (e) { return (e as Error).message.length; } });
row("keyPath on a long hostile key (decodeField path)", () => { try { rt.decodeField({}, "$", "k".repeat(1e5), rt.natCodec); } catch (e) { return (e as Error).message.length; } });
