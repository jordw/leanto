import { viaChar, viaInt, viaNat, viaStr, viaU16, viaU32, viaU64, viaU8 } from "./tests/fixtures/small/Fixtures/CallbacksRepr.ts";

// A host that returns a value outside the callback's type. Generated code must stop with an error; returning is the bug.
const bad = (name: string, run: () => unknown): void => {
  try {
    const r = run();
    console.log(`WRONG ${name}: returned ${typeof r} ${String(r)}`);
  } catch (e) {
    console.log(`ok ${name}: error`);
  }
};
const any = (x: unknown) => () => x as never;
bad("u8 256", () => viaU8(any(256), 0));
bad("u8 negative", () => viaU8(any(-1), 0));
bad("u8 fraction", () => viaU8(any(1.5), 0));
bad("u8 a bigint", () => viaU8(any(1n), 0));
bad("u16 65536", () => viaU16(any(65536), 0));
bad("u16 negative", () => viaU16(any(-1), 0));
bad("u32 2^32", () => viaU32(any(4294967296), 0));
bad("u32 negative", () => viaU32(any(-1), 0));
bad("u32 NaN", () => viaU32(any(NaN), 0));
bad("u64 2^64", () => viaU64(any(2n ** 64n), 0n));
bad("u64 negative", () => viaU64(any(-1n), 0n));
bad("u64 a number", () => viaU64(any(1), 0n));
bad("nat a bigint below zero", () => viaNat(any(-(2n ** 64n)), 0n));
bad("int a number", () => viaInt(any(1), 0n));
bad("char a lone surrogate", () => viaChar(any(0xd800), 97));
bad("char beyond Unicode", () => viaChar(any(0x110000), 97));
bad("char negative", () => viaChar(any(-1), 97));
bad("char a string", () => viaChar(any("a"), 97));
bad("char a fraction", () => viaChar(any(97.5), 97));
bad("string a lone low surrogate", () => viaStr(any("\udc00"), ""));
bad("string a reversed pair", () => viaStr(any("\ude00\ud83d"), ""));
bad("string a trailing high surrogate", () => viaStr(any("a\ud83d"), ""));
bad("string a code point", () => viaStr(any(97), ""));
