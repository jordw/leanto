import Leanto.Backend.TypeScript.TSFile
/-!
# The runtime of TypeScript, as a tree

What generated TypeScript calls: a function for each operation that has no operator of its own. `jop` (Leanto/Verification/JS.lean) says what
each does; RuntimeProof.lean proves that these do it. rt.ts is the text of this (Runtime.lean) and, after it, marks.ts, which is written by hand.
-/
namespace Leanto.Backend.TypeScript
open Check.Read (X S Fun)

def rtItems : List Item := [
  .alias ["A list: `null` is empty."] "List" ["A"] (.union [.simple "null", .obj [("head", .simple "A"), ("tail", .name ["List"] [.simple "A"])]]),
  .alias ["An optional value whose value can itself be `null`."] "Boxed" ["A"] (.union [.simple "null", .obj [("val", .simple "A")]]),
  .func [] true [] ⟨"natSub", [("a", ""), ("b", "")], [.ret (.cond (.bin ">" (.id "a") (.id "b")) (.bin "-" (.id "a") (.id "b")) (.int 0 "n"))]⟩
    [.simple "bigint", .simple "bigint"] (.simple "bigint"),
  .func [] true [] ⟨"natDiv", [("a", ""), ("b", "")], [.ret (.cond (.bin "===" (.id "b") (.int 0 "n")) (.int 0 "n") (.bin "/" (.id "a") (.id "b")))]⟩
    [.simple "bigint", .simple "bigint"] (.simple "bigint"),
  .func [] true [] ⟨"natMod", [("a", ""), ("b", "")], [.ret (.cond (.bin "===" (.id "b") (.int 0 "n")) (.id "a") (.bin "%" (.id "a") (.id "b")))]⟩
    [.simple "bigint", .simple "bigint"] (.simple "bigint"),
  .func ["Euclidean: the remainder is never negative. By zero: zero."] true [] ⟨"intDiv", [("a", ""), ("b", "")], [
      .ifS (.bin "===" (.id "b") (.int 0 "n")) [.ret (.int 0 "n")] [],
      .decl "q" "const" (some (.bin "/" (.id "a") (.id "b"))),
      .ret (.cond (.bin ">=" (.bin "%" (.id "a") (.id "b")) (.int 0 "n")) (.id "q") (.cond (.bin ">" (.id "b") (.int 0 "n")) (.bin "-" (.id "q") (.int 1 "n")) (.bin "+" (.id "q") (.int 1 "n"))))]⟩
    [.simple "bigint", .simple "bigint"] (.simple "bigint"),
  .func ["By zero: the dividend."] true [] ⟨"intMod", [("a", ""), ("b", "")], [
      .ifS (.bin "===" (.id "b") (.int 0 "n")) [.ret (.id "a")] [],
      .decl "r" "const" (some (.bin "%" (.id "a") (.id "b"))),
      .ret (.cond (.bin ">=" (.id "r") (.int 0 "n")) (.id "r") (.cond (.bin ">" (.id "b") (.int 0 "n")) (.bin "+" (.id "r") (.id "b")) (.bin "-" (.id "r") (.id "b"))))]⟩
    [.simple "bigint", .simple "bigint"] (.simple "bigint"),
  .func [] true [] ⟨"intToNat", [("a", "")], [.ret (.cond (.bin "<" (.id "a") (.int 0 "n")) (.int 0 "n") (.id "a"))]⟩
    [.simple "bigint"] (.simple "bigint"),
  .comment ["8 to 32 bits are numbers, 64 bits are bigints."],
  .func [] true [] ⟨"uOfNat8", [("a", "")], [.ret (.call (.id "Number") [.call (.mem (.id "BigInt") "asUintN") [.int 8, .id "a"]])]⟩
    [.simple "bigint"] (.simple "number"),
  .func [] true [] ⟨"uOfNat16", [("a", "")], [.ret (.call (.id "Number") [.call (.mem (.id "BigInt") "asUintN") [.int 16, .id "a"]])]⟩
    [.simple "bigint"] (.simple "number"),
  .func [] true [] ⟨"uOfNat32", [("a", "")], [.ret (.call (.id "Number") [.call (.mem (.id "BigInt") "asUintN") [.int 32, .id "a"]])]⟩
    [.simple "bigint"] (.simple "number"),
  .func [] true [] ⟨"uOfNat64", [("a", "")], [.ret (.call (.mem (.id "BigInt") "asUintN") [.int 64, .id "a"])]⟩
    [.simple "bigint"] (.simple "bigint"),
  .func [] true [] ⟨"uAdd8", [("a", ""), ("b", "")], [.ret (.bin "&" (.bin "+" (.id "a") (.id "b")) (.int 255))]⟩
    [.simple "number", .simple "number"] (.simple "number"),
  .func [] true [] ⟨"uAdd16", [("a", ""), ("b", "")], [.ret (.bin "&" (.bin "+" (.id "a") (.id "b")) (.int 65535))]⟩
    [.simple "number", .simple "number"] (.simple "number"),
  .func [] true [] ⟨"uAdd32", [("a", ""), ("b", "")], [.ret (.bin ">>>" (.bin "+" (.id "a") (.id "b")) (.int 0))]⟩
    [.simple "number", .simple "number"] (.simple "number"),
  .func [] true [] ⟨"uAdd64", [("a", ""), ("b", "")], [.ret (.call (.mem (.id "BigInt") "asUintN") [.int 64, .bin "+" (.id "a") (.id "b")])]⟩
    [.simple "bigint", .simple "bigint"] (.simple "bigint"),
  .func [] true [] ⟨"uSub8", [("a", ""), ("b", "")], [.ret (.bin "&" (.bin "-" (.id "a") (.id "b")) (.int 255))]⟩
    [.simple "number", .simple "number"] (.simple "number"),
  .func [] true [] ⟨"uSub16", [("a", ""), ("b", "")], [.ret (.bin "&" (.bin "-" (.id "a") (.id "b")) (.int 65535))]⟩
    [.simple "number", .simple "number"] (.simple "number"),
  .func [] true [] ⟨"uSub32", [("a", ""), ("b", "")], [.ret (.bin ">>>" (.bin "-" (.id "a") (.id "b")) (.int 0))]⟩
    [.simple "number", .simple "number"] (.simple "number"),
  .func [] true [] ⟨"uSub64", [("a", ""), ("b", "")], [.ret (.call (.mem (.id "BigInt") "asUintN") [.int 64, .bin "-" (.id "a") (.id "b")])]⟩
    [.simple "bigint", .simple "bigint"] (.simple "bigint"),
  .func [] true [] ⟨"uMul8", [("a", ""), ("b", "")], [.ret (.bin "&" (.call (.mem (.id "Math") "imul") [.id "a", .id "b"]) (.int 255))]⟩
    [.simple "number", .simple "number"] (.simple "number"),
  .func [] true [] ⟨"uMul16", [("a", ""), ("b", "")], [.ret (.bin "&" (.call (.mem (.id "Math") "imul") [.id "a", .id "b"]) (.int 65535))]⟩
    [.simple "number", .simple "number"] (.simple "number"),
  .func [] true [] ⟨"uMul32", [("a", ""), ("b", "")], [.ret (.bin ">>>" (.call (.mem (.id "Math") "imul") [.id "a", .id "b"]) (.int 0))]⟩
    [.simple "number", .simple "number"] (.simple "number"),
  .func [] true [] ⟨"uMul64", [("a", ""), ("b", "")], [.ret (.call (.mem (.id "BigInt") "asUintN") [.int 64, .bin "*" (.id "a") (.id "b")])]⟩
    [.simple "bigint", .simple "bigint"] (.simple "bigint"),
  .func [] true [] ⟨"uXor8", [("a", ""), ("b", "")], [.ret (.bin ">>>" (.bin "^" (.id "a") (.id "b")) (.int 0))]⟩
    [.simple "number", .simple "number"] (.simple "number"),
  .func [] true [] ⟨"uXor16", [("a", ""), ("b", "")], [.ret (.bin ">>>" (.bin "^" (.id "a") (.id "b")) (.int 0))]⟩
    [.simple "number", .simple "number"] (.simple "number"),
  .func [] true [] ⟨"uXor32", [("a", ""), ("b", "")], [.ret (.bin ">>>" (.bin "^" (.id "a") (.id "b")) (.int 0))]⟩
    [.simple "number", .simple "number"] (.simple "number"),
  .func [] true [] ⟨"uXor64", [("a", ""), ("b", "")], [.ret (.bin "^" (.id "a") (.id "b"))]⟩
    [.simple "bigint", .simple "bigint"] (.simple "bigint"),
  .func [] true [] ⟨"uShr8", [("a", ""), ("b", "")], [.ret (.bin ">>>" (.id "a") (.bin "&" (.id "b") (.int 7)))]⟩
    [.simple "number", .simple "number"] (.simple "number"),
  .func [] true [] ⟨"uShr16", [("a", ""), ("b", "")], [.ret (.bin ">>>" (.id "a") (.bin "&" (.id "b") (.int 15)))]⟩
    [.simple "number", .simple "number"] (.simple "number"),
  .func [] true [] ⟨"uShr32", [("a", ""), ("b", "")], [.ret (.bin ">>>" (.id "a") (.bin "&" (.id "b") (.int 31)))]⟩
    [.simple "number", .simple "number"] (.simple "number"),
  .func [] true [] ⟨"uShr64", [("a", ""), ("b", "")], [.ret (.bin ">>" (.id "a") (.bin "&" (.id "b") (.int 63 "n")))]⟩
    [.simple "bigint", .simple "bigint"] (.simple "bigint"),
  .func ["By code points, as Lean compares strings; `<` compares UTF-16 units."] true [] ⟨"strLt", [("a", ""), ("b", "")], [
      .decl "i" "let" (some (.int 0)),
      .decl "j" "let" (some (.int 0)),
      .whileS (.bin "&&" (.bin "<" (.id "i") (.mem (.id "a") "length")) (.bin "<" (.id "j") (.mem (.id "b") "length"))) [
        .decl "x" "const" (some (.cast "" (.call (.mem (.id "a") "codePointAt") [.id "i"]))),
        .decl "y" "const" (some (.cast "" (.call (.mem (.id "b") "codePointAt") [.id "j"]))),
        .ifS (.bin "!==" (.id "x") (.id "y")) [.ret (.bin "<" (.id "x") (.id "y"))] [],
        .set "i" (.bin "+" (.id "i") (.cond (.bin ">" (.id "x") (.int 65535)) (.int 2) (.int 1))),
        .set "j" (.bin "+" (.id "j") (.cond (.bin ">" (.id "y") (.int 65535)) (.int 2) (.int 1)))],
      .ret (.bin "&&" (.bin ">=" (.id "i") (.mem (.id "a") "length")) (.bin "<" (.id "j") (.mem (.id "b") "length")))]⟩
    [.simple "string", .simple "string"] (.simple "boolean"),
  .func [] true [] ⟨"strChars", [("s", "")], [
      .decl "r" "let" (some (.cast "List<number>" (.sym "null"))),
      .decl "cs" "const" (some (.call (.mem (.id "Array") "from") [.id "s"])),
      .decl "i" "let" (some (.mem (.id "cs") "length")),
      .whileS (.bin ">" (.id "i") (.int 0)) [
        .set "i" (.bin "-" (.id "i") (.int 1)),
        .set "r" (.obj "" [("head", .cast "" (.call (.mem (.cast "" (.idx (.id "cs") (.id "i"))) "codePointAt") [.int 0])), ("tail", .id "r")])],
      .ret (.id "r")]⟩
    [.simple "string"] (.name ["List"] [.simple "number"]),
  .func [] true [] ⟨"strOfChars", [("cs", "")], [
      .decl "r" "let" (some (.str "")),
      .whileS (.bin "!==" (.id "cs") (.sym "null")) [
        .set "r" (.bin "+" (.id "r") (.call (.mem (.id "String") "fromCodePoint") [.mem (.id "cs") "head"])),
        .set "cs" (.mem (.id "cs") "tail")],
      .ret (.id "r")]⟩
    [.name ["List"] [.simple "number"]] (.simple "string"),
  .func ["Not a character: the character 0."] true [] ⟨"charOfNat", [("n", "")], [.ret (.cond (.bin "||" (.bin "<" (.id "n") (.int 55296 "n")) (.bin "&&" (.bin ">" (.id "n") (.int 57343 "n")) (.bin "<" (.id "n") (.int 1114112 "n")))) (.call (.id "Number") [.id "n"]) (.int 0))]⟩
    [.simple "bigint"] (.simple "number"),
  .func [] true ["A"] ⟨"arrSet", [("xs", ""), ("i", ""), ("x", "")], [
      .decl "r" "const" (some (.call (.mem (.id "xs") "slice") [])),
      .setAt "r" (.call (.id "Number") [.id "i"]) (.id "x"),
      .ret (.id "r")]⟩
    [.arr (.simple "A"), .simple "bigint", .simple "A"] (.arr (.simple "A")),
  .func [] true ["A"] ⟨"arrOfList", [("l", "")], [
      .decl "r" "const" (some (.cast "Array<A>" (.arr []))),
      .whileS (.bin "!==" (.id "l") (.sym "null")) [
        .run (.call (.mem (.id "r") "push") [.mem (.id "l") "head"]),
        .set "l" (.mem (.id "l") "tail")],
      .ret (.id "r")]⟩
    [.name ["List"] [.simple "A"]] (.arr (.simple "A")),
  .func ["`xs` backwards, then `ys`."] true ["A"] ⟨"listRevAppend", [("xs", ""), ("ys", "")], [
      .whileS (.bin "!==" (.id "xs") (.sym "null")) [
        .set "ys" (.obj "" [("head", .mem (.id "xs") "head"), ("tail", .id "ys")]),
        .set "xs" (.mem (.id "xs") "tail")],
      .ret (.id "ys")]⟩
    [.name ["List"] [.simple "A"], .name ["List"] [.simple "A"]] (.name ["List"] [.simple "A"]),
  .func [] true ["A"] ⟨"arrToList", [("xs", "")], [
      .decl "r" "let" (some (.cast "List<A>" (.sym "null"))),
      .decl "i" "let" (some (.mem (.id "xs") "length")),
      .whileS (.bin ">" (.id "i") (.int 0)) [
        .set "i" (.bin "-" (.id "i") (.int 1)),
        .set "r" (.obj "" [("head", .cast "" (.idx (.id "xs") (.id "i"))), ("tail", .id "r")])],
      .ret (.id "r")]⟩
    [.arr (.simple "A")] (.name ["List"] [.simple "A"]),
  .alias ["A map, a balanced tree: `null` is empty. Its functions are generated from Leanto/Core/Lib.lean."] "Map" ["K", "V"] (.union [.simple "null", .obj [("size", .simple "bigint"), ("key", .simple "K"), ("val", .simple "V"), ("left", .name ["Map"] [.simple "K", .simple "V"]), ("right", .name ["Map"] [.simple "K", .simple "V"])]]),
  .record ["A set: a map's keys, in order."] "Set" ["A"] [("tree", .name ["Map"] [.simple "A", .simple "boolean"])],
  .func ["Boundary conversions (host arrays ⇄ core lists), used by the printed", "wrappers around exported functions whose signatures mention `List`."] true ["A", "B"] ⟨"listOfArray", [("xs", ""), ("f", "")], [
      .decl "out" "let" (some (.cast "List<B>" (.sym "null"))),
      .decl "i" "let" (some (.mem (.id "xs") "length")),
      .whileS (.bin ">" (.id "i") (.int 0)) [
        .set "i" (.bin "-" (.id "i") (.int 1)),
        .set "out" (.obj "" [("head", .call (.id "f") [.cast "" (.idx (.id "xs") (.id "i"))]), ("tail", .id "out")])],
      .ret (.id "out")]⟩
    [.arr (.simple "A"), .fn [.simple "A"] (.simple "B")] (.name ["List"] [.simple "B"]),
  .func [] true ["A", "B"] ⟨"arrayOfList", [("xs", ""), ("f", "")], [
      .decl "out" "const" (some (.cast "Array<B>" (.arr []))),
      .whileS (.bin "!==" (.id "xs") (.sym "null")) [
        .run (.call (.mem (.id "out") "push") [.call (.id "f") [.mem (.id "xs") "head"]]),
        .set "xs" (.mem (.id "xs") "tail")],
      .ret (.id "out")]⟩
    [.name ["List"] [.simple "A"], .fn [.simple "A"] (.simple "B")] (.name ["Array"] [.simple "B"]),
  .comment ["Whether something is what its type says. What a caller passes is checked where it comes in, and what a host function returns", "where it is called: a value of the wrong type is an error, not an answer."],
  .func [] true [] ⟨"isNat", [("v", "")], [.ret (.bin "&&" (.bin "===" (.un "typeof" (.id "v")) (.str "bigint")) (.bin ">=" (.id "v") (.int 0 "n")))]⟩
    [.simple "unknown"] (.simple "boolean"),
  .func [] true [] ⟨"isInt", [("v", "")], [.ret (.bin "===" (.un "typeof" (.id "v")) (.str "bigint"))]⟩
    [.simple "unknown"] (.simple "boolean"),
  .func [] true [] ⟨"isBool", [("v", "")], [.ret (.bin "===" (.un "typeof" (.id "v")) (.str "boolean"))]⟩
    [.simple "unknown"] (.simple "boolean"),
  .func [] true [] ⟨"isStr", [("v", "")], [
      .ifS (.bin "!==" (.un "typeof" (.id "v")) (.str "string")) [.ret (.sym "false")] [],
      .decl "i" "let" (some (.int 0)),
      .whileS (.bin "<" (.id "i") (.mem (.id "v") "length")) [
        .decl "c" "const" (some (.cast "" (.call (.mem (.id "v") "codePointAt") [.id "i"]))),
        .ifS (.bin "&&" (.bin ">=" (.id "c") (.int 55296)) (.bin "<=" (.id "c") (.int 57343))) [.ret (.sym "false")] [],
        .set "i" (.bin "+" (.id "i") (.cond (.bin ">" (.id "c") (.int 65535)) (.int 2) (.int 1)))],
      .ret (.sym "true")]⟩
    [.simple "unknown"] (.simple "boolean"),
  .func [] true [] ⟨"isChar", [("v", "")], [.ret (.bin "&&" (.bin "&&" (.bin "&&" (.bin "&&" (.bin "===" (.un "typeof" (.id "v")) (.str "number")) (.call (.mem (.id "Number") "isInteger") [.id "v"])) (.bin ">=" (.id "v") (.int 0))) (.bin "<=" (.id "v") (.int 1114111))) (.bin "||" (.bin "<" (.id "v") (.int 55296)) (.bin ">" (.id "v") (.int 57343))))]⟩
    [.simple "unknown"] (.simple "boolean"),
  .func [] false [] ⟨"isU", [("max", ""), ("v", "")], [.ret (.bin "&&" (.bin "&&" (.bin "&&" (.bin "===" (.un "typeof" (.id "v")) (.str "number")) (.call (.mem (.id "Number") "isInteger") [.id "v"])) (.bin ">=" (.id "v") (.int 0))) (.bin "<=" (.id "v") (.id "max")))]⟩
    [.simple "number", .simple "unknown"] (.simple "boolean"),
  .func [] true [] ⟨"isU8", [("v", "")], [.ret (.call (.id "isU") [.int 255, .id "v"])]⟩
    [.simple "unknown"] (.simple "boolean"),
  .func [] true [] ⟨"isU16", [("v", "")], [.ret (.call (.id "isU") [.int 65535, .id "v"])]⟩
    [.simple "unknown"] (.simple "boolean"),
  .func [] true [] ⟨"isU32", [("v", "")], [.ret (.call (.id "isU") [.int 4294967295, .id "v"])]⟩
    [.simple "unknown"] (.simple "boolean"),
  .func [] true [] ⟨"isU64", [("v", "")], [.ret (.bin "&&" (.bin "&&" (.bin "===" (.un "typeof" (.id "v")) (.str "bigint")) (.bin ">=" (.id "v") (.int 0 "n"))) (.bin "<" (.id "v") (.int 18446744073709551616 "n")))]⟩
    [.simple "unknown"] (.simple "boolean"),
  .func [] false [] ⟨"hostFail", [("want", ""), ("v", "")], [.ret (.call (.id "refused") [.str "a callback's result", .id "want", .id "v"])]⟩
    [.simple "string", .simple "unknown"] (.simple "never"),
  .func [] true [] ⟨"hostNat", [("v", "")], [.ret (.cond (.call (.id "isNat") [.id "v"]) (.id "v") (.call (.id "hostFail") [.str "a bigint, not negative", .id "v"]))]⟩
    [.simple "bigint"] (.simple "bigint"),
  .func [] true [] ⟨"hostInt", [("v", "")], [.ret (.cond (.call (.id "isInt") [.id "v"]) (.id "v") (.call (.id "hostFail") [.str "a bigint", .id "v"]))]⟩
    [.simple "bigint"] (.simple "bigint"),
  .func [] true [] ⟨"hostBool", [("v", "")], [.ret (.cond (.call (.id "isBool") [.id "v"]) (.id "v") (.call (.id "hostFail") [.str "a boolean", .id "v"]))]⟩
    [.simple "boolean"] (.simple "boolean"),
  .func [] true [] ⟨"hostStr", [("v", "")], [.ret (.cond (.call (.id "isStr") [.id "v"]) (.id "v") (.call (.id "hostFail") [.str "a string without half surrogate pairs", .id "v"]))]⟩
    [.simple "string"] (.simple "string"),
  .func [] true [] ⟨"hostChar", [("v", "")], [.ret (.cond (.call (.id "isChar") [.id "v"]) (.id "v") (.call (.id "hostFail") [.str "a character's number", .id "v"]))]⟩
    [.simple "number"] (.simple "number"),
  .func [] true [] ⟨"hostU8", [("v", "")], [.ret (.cond (.call (.id "isU8") [.id "v"]) (.id "v") (.call (.id "hostFail") [.str "a number from 0 to 255", .id "v"]))]⟩
    [.simple "number"] (.simple "number"),
  .func [] true [] ⟨"hostU16", [("v", "")], [.ret (.cond (.call (.id "isU16") [.id "v"]) (.id "v") (.call (.id "hostFail") [.str "a number from 0 to 65535", .id "v"]))]⟩
    [.simple "number"] (.simple "number"),
  .func [] true [] ⟨"hostU32", [("v", "")], [.ret (.cond (.call (.id "isU32") [.id "v"]) (.id "v") (.call (.id "hostFail") [.str "a number from 0 to 4294967295", .id "v"]))]⟩
    [.simple "number"] (.simple "number"),
  .func [] true [] ⟨"hostU64", [("v", "")], [.ret (.cond (.call (.id "isU64") [.id "v"]) (.id "v") (.call (.id "hostFail") [.str "a bigint of 64 bits, not negative", .id "v"]))]⟩
    [.simple "bigint"] (.simple "bigint")]

/-- The types in `as T`: what is in a list that begins empty. -/
def rtCasts : List TsTy := [.name ["List"] [.simple "number"], .name ["Array"] [.simple "A"], .name ["List"] [.simple "A"], .name ["List"] [.simple "B"], .name ["Array"] [.simple "B"]]

def rtFile : TsFile := { items := rtItems, casts := rtCasts }

end Leanto.Backend.TypeScript
