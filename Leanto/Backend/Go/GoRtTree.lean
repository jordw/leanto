import Leanto.Backend.Go.GoAst
/-!
# The runtime of Go, as trees

What generated Go calls: numbers, lists, slices, maps and characters. `gop` (GoOps.lean) says what each function does, and GoReal.lean proves that
these do it. `rtFiles` is what gen writes of them.
-/
namespace Leanto.Backend.Go
open Ast

/-! Short names for common forms. -/
namespace Ast
def E.app (f : E) (es : List E) : E := .call f es false
def S.when (q : E) (b : List S) : S := .ifS none q b []
end Ast

/-- num.go -/
def numItems : List Item := [
  .struct [
    "Nat is Lean's Nat: an arbitrary-precision natural number. Values below 2^64",
    "are a plain uint64; larger ones keep their magnitude in a string holding",
    "the memory of its big.Word slice (see wordsString), so a Nat is immutable,",
    "never shares a mutable big.Int, and compares with == (each value has", "exactly one representation). The zero value is 0."] "Nat" [] [
    ⟨[], "small", .name "uint64"⟩, ⟨["the magnitude's words when the value is ≥ 2^64, else \"\""], "big", .name "string"⟩],
  .fn {
    doc := ["NatOf returns n as a Nat."], name := "NatOf", params := [("n", .name "uint64")], rets := [.name "Nat"],
    body := [.ret [.lit (.name "Nat") [("small", .id "n")]]] },
  .const [
    "A big Nat or Int keeps its magnitude as the memory of a []big.Word", "(little-endian words, the highest one not zero) viewed as a string, so",
    "that an operation reads its operands in place and keeps its result", "without copying either: math/big never writes to an operand, and nothing",
    "writes to a result's words once they are a string. Only strings made by", "wordsString may be viewed as words (they are word-aligned), and the",
    "words of one value are always the same bytes, so == compares values."] "wordBytes" (.bin "/" (.name ["bits", "UintSize"] []) (.int 8)),
  .fn {
    doc := ["wordsString is w's memory as a string, without copying. Nothing may", "write to w afterwards."], name := "wordsString",
    params := [("w", .slice (.app ["big", "Word"] []))], rets := [.name "string"],
    body := [
      .ret [
        .app (.name ["unsafe", "String"] []) [
          .conv (.ptr (.name "byte")) (.conv (.app ["unsafe", "Pointer"] []) (.app (.name ["unsafe", "SliceData"] []) [.id "w"])),
          .bin "*" (.app (.id "len") [.id "w"]) (.id "wordBytes")]]] },
  .fn {
    doc := ["stringWords is the words of a string that wordsString made, without", "copying; they must not be written to."],
    name := "stringWords", params := [("s", .name "string")], rets := [.slice (.app ["big", "Word"] [])],
    body := [
      .ret [
        .app (.name ["unsafe", "Slice"] []) [
          .conv (.ptr (.app ["big", "Word"] [])) (.conv (.app ["unsafe", "Pointer"] []) (.app (.name ["unsafe", "StringData"] []) [.id "s"])),
          .bin "/" (.app (.id "len") [.id "s"]) (.id "wordBytes")]]] },
  .fn {
    doc := [
      "ownedWords is the magnitude of z as a string. z is a result nothing else",
      "holds, and must not be used afterwards. Its words are kept in place",
      "unless they would keep a much larger buffer alive (a small difference of", "two large numbers)."],
    name := "ownedWords", params := [("z", .ptr (.app ["big", "Int"] []))], rets := [.name "string"],
    body := [
      .decl ["w"] [.app (.mem (.id "z") "Bits") []],
      .when (.bin ">" (.app (.id "cap") [.id "w"]) (.bin "+" (.bin "*" (.int 2) (.app (.id "len") [.id "w"])) (.int 8))) [
        .set [.id "w"] [.app (.name ["slices", "Clone"] []) [.id "w"]]],
      .ret [.app (.id "wordsString") [.id "w"]]] },
  .fn {
    doc := ["view sets z to n, without copying a big n, and returns z, which must not", "be written to."], recv := some ("n", .name "Nat"),
    name := "view", params := [("z", .ptr (.app ["big", "Int"] []))], rets := [.ptr (.app ["big", "Int"] [])],
    body := [
      .when (.bin "==" (.mem (.id "n") "big") (.str "")) [.ret [.app (.mem (.id "z") "SetUint64") [.mem (.id "n") "small"]]],
      .ret [.app (.mem (.id "z") "SetBits") [.app (.id "stringWords") [.mem (.id "n") "big"]]]] },
  .fn {
    doc := ["natOwned is z (not negative) as a Nat, keeping z's words: z is a result", "nothing else holds, and must not be used afterwards."],
    name := "natOwned", params := [("z", .ptr (.app ["big", "Int"] []))], rets := [.name "Nat"],
    body := [
      .when (.app (.mem (.id "z") "IsUint64") []) [.ret [.lit (.name "Nat") [("small", .app (.mem (.id "z") "Uint64") [])]]],
      .ret [.lit (.name "Nat") [("big", .app (.id "ownedWords") [.id "z"])]]] },
  .fn {
    doc := ["NatFromString parses a decimal literal; it panics on anything else."], name := "NatFromString", params := [("s", .name "string")],
    rets := [.name "Nat"],
    body := [
      .decl ["b", "ok"] [.app (.mem (.app (.id "new") [.type (.app ["big", "Int"] [])]) "SetString") [.id "s", .int 10]],
      .when (.bin "||" (.un "!" (.id "ok")) (.bin "<" (.app (.mem (.id "b") "Sign") []) (.int 0))) [
        .run (.app (.id "panic") [.app (.name ["fmt", "Sprintf"] []) [.str "rt.NatFromString: %q", .id "s"]])],
      .ret [.app (.id "natOwned") [.id "b"]]] },
  .fn {
    doc := ["Uint64 returns n and whether it fits in a uint64."], recv := some ("n", .name "Nat"), name := "Uint64", params := [],
    rets := [.name "uint64", .name "bool"], body := [.ret [.mem (.id "n") "small", .bin "==" (.mem (.id "n") "big") (.str "")]] },
  .fn {
    doc := ["Low64 is n modulo 2^64 (Lean's Nat.toUInt64, and the bits that UInt8 to", "UInt32 truncate further)."],
    recv := some ("n", .name "Nat"), name := "Low64", params := [], rets := [.name "uint64"],
    body := [
      .when (.bin "==" (.mem (.id "n") "big") (.str "")) [.ret [.mem (.id "n") "small"]],
      .decl ["w"] [.app (.id "stringWords") [.mem (.id "n") "big"]],
      .when (.bin "==" (.name ["bits", "UintSize"] []) (.int 32)) [
        .ret [.bin "|" (.bin "<<" (.conv (.name "uint64") (.idx (.id "w") (.int 1))) (.int 32)) (.conv (.name "uint64") (.idx (.id "w") (.int 0)))]],
      .ret [.conv (.name "uint64") (.idx (.id "w") (.int 0))]] },
  .fn {
    doc := ["Int returns n as an int index; Lean proved it in range, so it panics if not."], recv := some ("n", .name "Nat"), name := "Int",
    params := [], rets := [.name "int"],
    body := [
      .when (.bin "||" (.bin "!=" (.mem (.id "n") "big") (.str "")) (.bin ">" (.mem (.id "n") "small") (.name ["math", "MaxInt"] []))) [
        .run (.app (.id "panic") [.str "rt: index out of range"])],
      .ret [.conv (.name "int") (.mem (.id "n") "small")]] },
  .fn {
    recv := some ("n", .name "Nat"), name := "String", params := [], rets := [.name "string"],
    body := [
      .when (.bin "==" (.mem (.id "n") "big") (.str "")) [.ret [.app (.name ["strconv", "FormatUint"] []) [.mem (.id "n") "small", .int 10]]],
      .var ["x"] (.app ["big", "Int"] []) none,
      .ret [.app (.mem (.app (.mem (.id "n") "view") [.un "&" (.id "x")]) "String") []]] },
  .fn {
    doc := ["MarshalJSON writes n as a JSON number, all its digits (as math/big does)."], recv := some ("n", .name "Nat"), name := "MarshalJSON",
    params := [], rets := [.slice (.name "byte"), .name "error"],
    body := [.ret [.conv (.slice (.name "byte")) (.app (.mem (.id "n") "String") []), .id "nil"]] },
  .fn {
    doc := [
      "UnmarshalJSON reads a JSON number that is an integer and not negative, of", "any size. (null leaves n as it is, as encoding/json has it.)"],
    recv := some ("n", .ptr (.name "Nat")), name := "UnmarshalJSON", params := [("text", .slice (.name "byte"))], rets := [.name "error"],
    body := [
      .when (.bin "==" (.conv (.name "string") (.id "text")) (.str "null")) [.ret [.id "nil"]],
      .decl ["z", "err"] [.app (.id "jsonInteger") [.id "text"]],
      .when (.bin "!=" (.id "err") (.id "nil")) [.ret [.id "err"]],
      .when (.bin "<" (.app (.mem (.id "z") "Sign") []) (.int 0)) [
        .ret [.app (.name ["fmt", "Errorf"] []) [.str "rt.Nat: %s is negative", .id "text"]]],
      .set [.un "*" (.id "n")] [.app (.id "natOwned") [.id "z"]],
      .ret [.id "nil"]] },
  .fn {
    doc := ["jsonInteger is the integer that text is, in digits: 1.0 and 1e3 are not."], name := "jsonInteger",
    params := [("text", .slice (.name "byte"))], rets := [.ptr (.app ["big", "Int"] []), .name "error"],
    body := [
      .decl ["z", "ok"] [.app (.mem (.app (.id "new") [.type (.app ["big", "Int"] [])]) "SetString") [.conv (.name "string") (.id "text"), .int 10]],
      .when (.un "!" (.id "ok")) [.ret [.id "nil", .app (.name ["fmt", "Errorf"] []) [.str "rt: expected an integer, got %s", .id "text"]]],
      .ret [.id "z", .id "nil"]] },
  .fn {
    recv := some ("n", .name "Nat"), name := "IsZero", params := [], rets := [.name "bool"],
    body := [.ret [.bin "==" (.id "n") (.lit (.name "Nat") [])]] },
  .fn {
    recv := some ("n", .name "Nat"), name := "Add", params := [("m", .name "Nat")], rets := [.name "Nat"],
    body := [
      .when (.bin "&&" (.bin "==" (.mem (.id "n") "big") (.str "")) (.bin "==" (.mem (.id "m") "big") (.str ""))) [
        .ifS (some (.decl ["s", "c"] [.app (.name ["bits", "Add64"] []) [.mem (.id "n") "small", .mem (.id "m") "small", .int 0]])) (.bin "==" (.id "c") (.int 0)) [
          .ret [.lit (.name "Nat") [("small", .id "s")]]] []],
      .var ["x", "y", "z"] (.app ["big", "Int"] []) none,
      .ret [
        .app (.id "natOwned") [
          .app (.mem (.id "z") "Add") [.app (.mem (.id "n") "view") [.un "&" (.id "x")], .app (.mem (.id "m") "view") [.un "&" (.id "y")]]]]] },
  .fn {
    doc := ["Sub truncates at zero: 3 - 5 = 0."], recv := some ("n", .name "Nat"), name := "Sub", params := [("m", .name "Nat")],
    rets := [.name "Nat"],
    body := [
      .when (.un "!" (.app (.mem (.id "m") "Lt") [.id "n"])) [.ret [.lit (.name "Nat") []]],
      .when (.bin "==" (.mem (.id "n") "big") (.str "")) [
        .ret [.lit (.name "Nat") [("small", .bin "-" (.mem (.id "n") "small") (.mem (.id "m") "small"))]]],
      .var ["x", "y", "z"] (.app ["big", "Int"] []) none,
      .ret [
        .app (.id "natOwned") [
          .app (.mem (.id "z") "Sub") [.app (.mem (.id "n") "view") [.un "&" (.id "x")], .app (.mem (.id "m") "view") [.un "&" (.id "y")]]]]] },
  .fn {
    recv := some ("n", .name "Nat"), name := "Mul", params := [("m", .name "Nat")], rets := [.name "Nat"],
    body := [
      .when (.bin "&&" (.bin "==" (.mem (.id "n") "big") (.str "")) (.bin "==" (.mem (.id "m") "big") (.str ""))) [
        .ifS (some (.decl ["hi", "lo"] [.app (.name ["bits", "Mul64"] []) [.mem (.id "n") "small", .mem (.id "m") "small"]])) (.bin "==" (.id "hi") (.int 0)) [
          .ret [.lit (.name "Nat") [("small", .id "lo")]]] []],
      .var ["x", "y", "z"] (.app ["big", "Int"] []) none,
      .ret [
        .app (.id "natOwned") [
          .app (.mem (.id "z") "Mul") [.app (.mem (.id "n") "view") [.un "&" (.id "x")], .app (.mem (.id "m") "view") [.un "&" (.id "y")]]]]] },
  .fn {
    doc := ["Div is 0 when m is 0."], recv := some ("n", .name "Nat"), name := "Div", params := [("m", .name "Nat")], rets := [.name "Nat"],
    body := [
      .when (.app (.mem (.id "m") "IsZero") []) [.ret [.lit (.name "Nat") []]],
      .when (.bin "&&" (.bin "==" (.mem (.id "n") "big") (.str "")) (.bin "==" (.mem (.id "m") "big") (.str ""))) [
        .ret [.lit (.name "Nat") [("small", .bin "/" (.mem (.id "n") "small") (.mem (.id "m") "small"))]]],
      .var ["x", "y", "z"] (.app ["big", "Int"] []) none,
      .ret [
        .app (.id "natOwned") [
          .app (.mem (.id "z") "Quo") [.app (.mem (.id "n") "view") [.un "&" (.id "x")], .app (.mem (.id "m") "view") [.un "&" (.id "y")]]]]] },
  .fn {
    doc := ["Mod is n when m is 0."], recv := some ("n", .name "Nat"), name := "Mod", params := [("m", .name "Nat")], rets := [.name "Nat"],
    body := [
      .when (.app (.mem (.id "m") "IsZero") []) [.ret [.id "n"]],
      .when (.bin "&&" (.bin "==" (.mem (.id "n") "big") (.str "")) (.bin "==" (.mem (.id "m") "big") (.str ""))) [
        .ret [.lit (.name "Nat") [("small", .bin "%" (.mem (.id "n") "small") (.mem (.id "m") "small"))]]],
      .var ["x", "y", "z"] (.app ["big", "Int"] []) none,
      .ret [
        .app (.id "natOwned") [
          .app (.mem (.id "z") "Rem") [.app (.mem (.id "n") "view") [.un "&" (.id "x")], .app (.mem (.id "m") "view") [.un "&" (.id "y")]]]]] },
  .fn {
    recv := some ("n", .name "Nat"), name := "Cmp", params := [("m", .name "Nat")], rets := [.name "int"],
    body := [
      .when (.bin "&&" (.bin "==" (.mem (.id "n") "big") (.str "")) (.bin "==" (.mem (.id "m") "big") (.str ""))) [
        .switch none [
          ([.bin "<" (.mem (.id "n") "small") (.mem (.id "m") "small")], [.ret [.un "-" (.int 1)]]),
          ([.bin ">" (.mem (.id "n") "small") (.mem (.id "m") "small")], [.ret [.int 1]])] none,
        .ret [.int 0]],
      .var ["x", "y"] (.app ["big", "Int"] []) none,
      .ret [.app (.mem (.app (.mem (.id "n") "view") [.un "&" (.id "x")]) "Cmp") [.app (.mem (.id "m") "view") [.un "&" (.id "y")]]]] },
  .fn {
    recv := some ("n", .name "Nat"), name := "Lt", params := [("m", .name "Nat")], rets := [.name "bool"],
    body := [.ret [.bin "<" (.app (.mem (.id "n") "Cmp") [.id "m"]) (.int 0)]] },
  .fn {
    recv := some ("n", .name "Nat"), name := "Le", params := [("m", .name "Nat")], rets := [.name "bool"],
    body := [.ret [.bin "<=" (.app (.mem (.id "n") "Cmp") [.id "m"]) (.int 0)]] },
  .fn {
    doc := ["ToInt is Lean's Int.ofNat."], recv := some ("n", .name "Nat"), name := "ToInt", params := [], rets := [.name "Int"],
    body := [
      .when (.bin "!=" (.mem (.id "n") "big") (.str "")) [.ret [.lit (.name "Int") [("small", .int 1), ("big", .mem (.id "n") "big")]]],
      .when (.bin "<=" (.mem (.id "n") "small") (.name ["math", "MaxInt64"] [])) [
        .ret [.lit (.name "Int") [("small", .conv (.name "int64") (.mem (.id "n") "small"))]]],
      .var ["z"] (.app ["big", "Int"] []) none,
      .ret [.lit (.name "Int") [("small", .int 1), ("big", .app (.id "ownedWords") [.app (.mem (.id "z") "SetUint64") [.mem (.id "n") "small"]])]]] },
  .struct [
    "Int is Lean's Int: an arbitrary-precision integer, a plain int64 when it",
    "fits, else its sign in small (1 or -1) and its magnitude's words in big as",
    "for Nat (immutable, and comparable with ==). The zero value is 0."] "Int" [] [
    ⟨["the value, or its sign (1 or -1) when big != \"\""], "small", .name "int64"⟩,
    ⟨["the magnitude's words when outside int64, else \"\""], "big", .name "string"⟩],
  .fn {
    doc := ["IntOf returns n as an Int."], name := "IntOf", params := [("n", .name "int64")], rets := [.name "Int"],
    body := [.ret [.lit (.name "Int") [("small", .id "n")]]] },
  .fn {
    doc := ["IntFromString parses a decimal literal; it panics on anything else."], name := "IntFromString", params := [("s", .name "string")],
    rets := [.name "Int"],
    body := [
      .decl ["b", "ok"] [.app (.mem (.app (.id "new") [.type (.app ["big", "Int"] [])]) "SetString") [.id "s", .int 10]],
      .when (.un "!" (.id "ok")) [.run (.app (.id "panic") [.app (.name ["fmt", "Sprintf"] []) [.str "rt.IntFromString: %q", .id "s"]])],
      .ret [.app (.id "intOwned") [.id "b"]]] },
  .fn {
    doc := ["view sets z to a, without copying a big a, and returns z, which must not", "be written to."], recv := some ("a", .name "Int"),
    name := "view", params := [("z", .ptr (.app ["big", "Int"] []))], rets := [.ptr (.app ["big", "Int"] [])],
    body := [
      .when (.bin "==" (.mem (.id "a") "big") (.str "")) [.ret [.app (.mem (.id "z") "SetInt64") [.mem (.id "a") "small"]]],
      .run (.app (.mem (.id "z") "SetBits") [.app (.id "stringWords") [.mem (.id "a") "big"]]),
      .when (.bin "<" (.mem (.id "a") "small") (.int 0)) [.run (.app (.mem (.id "z") "Neg") [.id "z"])],
      .ret [.id "z"]] },
  .fn {
    doc := ["intOwned is z as an Int, keeping z's words: z is a result nothing else", "holds, and must not be used afterwards."],
    name := "intOwned", params := [("z", .ptr (.app ["big", "Int"] []))], rets := [.name "Int"],
    body := [
      .when (.app (.mem (.id "z") "IsInt64") []) [.ret [.lit (.name "Int") [("small", .app (.mem (.id "z") "Int64") [])]]],
      .ret [.lit (.name "Int") [("small", .conv (.name "int64") (.app (.mem (.id "z") "Sign") [])), ("big", .app (.id "ownedWords") [.id "z"])]]] },
  .fn {
    recv := some ("a", .name "Int"), name := "String", params := [], rets := [.name "string"],
    body := [
      .when (.bin "==" (.mem (.id "a") "big") (.str "")) [.ret [.app (.name ["strconv", "FormatInt"] []) [.mem (.id "a") "small", .int 10]]],
      .var ["x"] (.app ["big", "Int"] []) none,
      .ret [.app (.mem (.app (.mem (.id "a") "view") [.un "&" (.id "x")]) "String") []]] },
  .fn {
    doc := ["MarshalJSON writes a as a JSON number, all its digits (as math/big does)."], recv := some ("a", .name "Int"), name := "MarshalJSON",
    params := [], rets := [.slice (.name "byte"), .name "error"],
    body := [.ret [.conv (.slice (.name "byte")) (.app (.mem (.id "a") "String") []), .id "nil"]] },
  .fn {
    doc := ["UnmarshalJSON reads a JSON number that is an integer, of any size. (null", "leaves a as it is, as encoding/json has it.)"],
    recv := some ("a", .ptr (.name "Int")), name := "UnmarshalJSON", params := [("text", .slice (.name "byte"))], rets := [.name "error"],
    body := [
      .when (.bin "==" (.conv (.name "string") (.id "text")) (.str "null")) [.ret [.id "nil"]],
      .decl ["z", "err"] [.app (.id "jsonInteger") [.id "text"]],
      .when (.bin "!=" (.id "err") (.id "nil")) [.ret [.id "err"]],
      .set [.un "*" (.id "a")] [.app (.id "intOwned") [.id "z"]],
      .ret [.id "nil"]] },
  .fn {
    recv := some ("a", .name "Int"), name := "Add", params := [("b", .name "Int")], rets := [.name "Int"],
    body := [
      .when (.bin "&&" (.bin "==" (.mem (.id "a") "big") (.str "")) (.bin "==" (.mem (.id "b") "big") (.str ""))) [
        .decl ["s"] [.bin "+" (.mem (.id "a") "small") (.mem (.id "b") "small")],
        .when (.bin "==" (.bin ">" (.id "s") (.mem (.id "a") "small")) (.bin ">" (.mem (.id "b") "small") (.int 0))) [
          .ret [.lit (.name "Int") [("small", .id "s")]]]],
      .var ["x", "y", "z"] (.app ["big", "Int"] []) none,
      .ret [
        .app (.id "intOwned") [
          .app (.mem (.id "z") "Add") [.app (.mem (.id "a") "view") [.un "&" (.id "x")], .app (.mem (.id "b") "view") [.un "&" (.id "y")]]]]] },
  .fn {
    recv := some ("a", .name "Int"), name := "Sub", params := [("b", .name "Int")], rets := [.name "Int"],
    body := [
      .when (.bin "&&" (.bin "==" (.mem (.id "a") "big") (.str "")) (.bin "==" (.mem (.id "b") "big") (.str ""))) [
        .decl ["s"] [.bin "-" (.mem (.id "a") "small") (.mem (.id "b") "small")],
        .when (.bin "==" (.bin "<" (.id "s") (.mem (.id "a") "small")) (.bin ">" (.mem (.id "b") "small") (.int 0))) [
          .ret [.lit (.name "Int") [("small", .id "s")]]]],
      .var ["x", "y", "z"] (.app ["big", "Int"] []) none,
      .ret [
        .app (.id "intOwned") [
          .app (.mem (.id "z") "Sub") [.app (.mem (.id "a") "view") [.un "&" (.id "x")], .app (.mem (.id "b") "view") [.un "&" (.id "y")]]]]] },
  .fn {
    recv := some ("a", .name "Int"), name := "Mul", params := [("b", .name "Int")], rets := [.name "Int"],
    body := [
      .when (.bin "&&" (.bin "&&" (.bin "&&" (.bin "==" (.mem (.id "a") "big") (.str "")) (.bin "==" (.mem (.id "b") "big") (.str ""))) (.bin "!=" (.mem (.id "a") "small") (.name [
        "math", "MinInt64"] []))) (.bin "!=" (.mem (.id "b") "small") (.name ["math", "MinInt64"] []))) [
        .decl ["hi", "lo"] [
          .app (.name ["bits", "Mul64"] []) [.app (.id "absU") [.mem (.id "a") "small"], .app (.id "absU") [.mem (.id "b") "small"]]],
        .when (.bin "&&" (.bin "==" (.id "hi") (.int 0)) (.bin "<=" (.id "lo") (.name ["math", "MaxInt64"] []))) [
          .when (.bin "!=" (.bin "<" (.mem (.id "a") "small") (.int 0)) (.bin "<" (.mem (.id "b") "small") (.int 0))) [
            .ret [.lit (.name "Int") [("small", .un "-" (.conv (.name "int64") (.id "lo")))]]],
          .ret [.lit (.name "Int") [("small", .conv (.name "int64") (.id "lo"))]]]],
      .var ["x", "y", "z"] (.app ["big", "Int"] []) none,
      .ret [
        .app (.id "intOwned") [
          .app (.mem (.id "z") "Mul") [.app (.mem (.id "a") "view") [.un "&" (.id "x")], .app (.mem (.id "b") "view") [.un "&" (.id "y")]]]]] },
  .fn {
    recv := some ("a", .name "Int"), name := "Neg", params := [], rets := [.name "Int"],
    body := [
      .when (.bin "&&" (.bin "==" (.mem (.id "a") "big") (.str "")) (.bin "!=" (.mem (.id "a") "small") (.name ["math", "MinInt64"] []))) [
        .ret [.lit (.name "Int") [("small", .un "-" (.mem (.id "a") "small"))]]],
      .var ["x", "z"] (.app ["big", "Int"] []) none,
      .ret [.app (.id "intOwned") [.app (.mem (.id "z") "Neg") [.app (.mem (.id "a") "view") [.un "&" (.id "x")]]]]] },
  .fn {
    doc := ["Div is Euclidean (Lean's Int.ediv: the remainder is never negative), and 0", "when b is 0. Go's / truncates instead."],
    recv := some ("a", .name "Int"), name := "Div", params := [("b", .name "Int")], rets := [.name "Int"],
    body := [
      .when (.bin "==" (.id "b") (.lit (.name "Int") [])) [.ret [.lit (.name "Int") []]],
      .when (.bin "&&" (.bin "&&" (.bin "==" (.mem (.id "a") "big") (.str "")) (.bin "==" (.mem (.id "b") "big") (.str ""))) (.un "!" (.bin "&&" (.bin "==" (.mem (.id "a") "small") (.name [
        "math", "MinInt64"] [])) (.bin "==" (.mem (.id "b") "small") (.un "-" (.int 1)))))) [
        .decl ["q", "r"] [.bin "/" (.mem (.id "a") "small") (.mem (.id "b") "small"), .bin "%" (.mem (.id "a") "small") (.mem (.id "b") "small")],
        .when (.bin "<" (.id "r") (.int 0)) [.ifS none (.bin ">" (.mem (.id "b") "small") (.int 0)) [.inc "-" (.id "q")] [.inc "+" (.id "q")]],
        .ret [.lit (.name "Int") [("small", .id "q")]]],
      .var ["x", "y", "z"] (.app ["big", "Int"] []) none,
      .ret [
        .app (.id "intOwned") [
          .app (.mem (.id "z") "Div") [.app (.mem (.id "a") "view") [.un "&" (.id "x")], .app (.mem (.id "b") "view") [.un "&" (.id "y")]]]]] },
  .fn {
    doc := ["Mod is Euclidean (Lean's Int.emod: in [0, |b|)), and a when b is 0."], recv := some ("a", .name "Int"), name := "Mod",
    params := [("b", .name "Int")], rets := [.name "Int"],
    body := [
      .when (.bin "==" (.id "b") (.lit (.name "Int") [])) [.ret [.id "a"]],
      .when (.bin "&&" (.bin "&&" (.bin "==" (.mem (.id "a") "big") (.str "")) (.bin "==" (.mem (.id "b") "big") (.str ""))) (.bin "!=" (.mem (.id "b") "small") (.un "-" (.int 1)))) [
        .decl ["r"] [.bin "%" (.mem (.id "a") "small") (.mem (.id "b") "small")],
        .when (.bin "<" (.id "r") (.int 0)) [
          .ifS none (.bin ">" (.mem (.id "b") "small") (.int 0)) [.setOp "+" (.id "r") (.mem (.id "b") "small")] [
            .setOp "-" (.id "r") (.mem (.id "b") "small")]],
        .ret [.lit (.name "Int") [("small", .id "r")]]],
      .var ["x", "y", "z"] (.app ["big", "Int"] []) none,
      .ret [
        .app (.id "intOwned") [
          .app (.mem (.id "z") "Mod") [.app (.mem (.id "a") "view") [.un "&" (.id "x")], .app (.mem (.id "b") "view") [.un "&" (.id "y")]]]]] },
  .fn {
    recv := some ("a", .name "Int"), name := "Cmp", params := [("b", .name "Int")], rets := [.name "int"],
    body := [
      .when (.bin "&&" (.bin "==" (.mem (.id "a") "big") (.str "")) (.bin "==" (.mem (.id "b") "big") (.str ""))) [
        .switch none [
          ([.bin "<" (.mem (.id "a") "small") (.mem (.id "b") "small")], [.ret [.un "-" (.int 1)]]),
          ([.bin ">" (.mem (.id "a") "small") (.mem (.id "b") "small")], [.ret [.int 1]])] none,
        .ret [.int 0]],
      .var ["x", "y"] (.app ["big", "Int"] []) none,
      .ret [.app (.mem (.app (.mem (.id "a") "view") [.un "&" (.id "x")]) "Cmp") [.app (.mem (.id "b") "view") [.un "&" (.id "y")]]]] },
  .fn {
    recv := some ("a", .name "Int"), name := "Lt", params := [("b", .name "Int")], rets := [.name "bool"],
    body := [.ret [.bin "<" (.app (.mem (.id "a") "Cmp") [.id "b"]) (.int 0)]] },
  .fn {
    recv := some ("a", .name "Int"), name := "Le", params := [("b", .name "Int")], rets := [.name "bool"],
    body := [.ret [.bin "<=" (.app (.mem (.id "a") "Cmp") [.id "b"]) (.int 0)]] },
  .fn {
    doc := ["ToNat is Lean's Int.toNat: negative values become 0."], recv := some ("a", .name "Int"), name := "ToNat", params := [],
    rets := [.name "Nat"],
    body := [.when (.bin "<" (.mem (.id "a") "small") (.int 0)) [.ret [.lit (.name "Nat") []]], .ret [.app (.mem (.id "a") "NatAbs") []]] },
  .fn {
    doc := ["NatAbs is Lean's Int.natAbs."], recv := some ("a", .name "Int"), name := "NatAbs", params := [], rets := [.name "Nat"],
    body := [
      .when (.bin "==" (.mem (.id "a") "big") (.str "")) [.ret [.lit (.name "Nat") [("small", .app (.id "absU") [.mem (.id "a") "small"])]]],
      .var ["x"] (.app ["big", "Int"] []) none,
      .ifS (some (.decl ["m"] [.app (.mem (.id "x") "SetBits") [.app (.id "stringWords") [.mem (.id "a") "big"]]])) (.app (.mem (.id "m") "IsUint64") []) [
        .ret [.lit (.name "Nat") [("small", .app (.mem (.id "m") "Uint64") [])]]] [],
      .ret [.lit (.name "Nat") [("big", .mem (.id "a") "big")]]] },
  .fn {
    name := "absU", params := [("x", .name "int64")], rets := [.name "uint64"],
    body := [.when (.bin "<" (.id "x") (.int 0)) [.ret [.conv (.name "uint64") (.un "-" (.id "x"))]], .ret [.conv (.name "uint64") (.id "x")]] },
  .fn {
    doc := ["CharOfNat is Lean's Char.ofNat: 0 unless n is a Unicode scalar value (not", "a surrogate, at most U+10FFFF). A Char is a rune."],
    name := "CharOfNat", params := [("n", .name "Nat")], rets := [.name "rune"],
    body := [
      .decl ["v", "ok"] [.app (.mem (.id "n") "Uint64") []],
      .when (.un "!" (.id "ok")) [.ret [.int 0]],
      .when (.bin "||" (.bin "<" (.id "v") (.int 55296)) (.bin "&&" (.bin ">" (.id "v") (.int 57343)) (.bin "<=" (.id "v") (.int 1114111)))) [
        .ret [.conv (.name "rune") (.id "v")]],
      .ret [.int 0]] }]

/-- rt.go -/
def rtItems : List Item := [
  .struct ["List is a list: nil is empty."] "List" ["T"] [⟨[], "Head", .name "T"⟩, ⟨[], "Tail", .ptr (.app ["List"] [.name "T"])⟩],
  .fn {
    doc := ["Cons is the list of head, then tail."], name := "Cons", generics := ["T"],
    params := [("head", .name "T"), ("tail", .ptr (.app ["List"] [.name "T"]))], rets := [.ptr (.app ["List"] [.name "T"])],
    body := [.ret [.un "&" (.lit (.app ["List"] [.name "T"]) [("", .id "head"), ("", .id "tail")])]] },
  .fn {
    doc := ["Some is an optional value that is there; nil is one that is not."], name := "Some", generics := ["T"], params := [("v", .name "T")],
    rets := [.ptr (.name "T")], body := [.decl ["p"] [.app (.id "new") [.type (.name "T")]], .set [.un "*" (.id "p")] [.id "v"], .ret [.id "p"]] },
  .struct ["Pair is two values."] "Pair" ["A", "B"] [⟨[], "A", .name "A"⟩, ⟨[], "B", .name "B"⟩],
  .fn {
    name := "PairOf", generics := ["A", "B"], params := [("a", .name "A"), ("b", .name "B")], rets := [.app ["Pair"] [.name "A", .name "B"]],
    body := [.ret [.lit (.app ["Pair"] [.name "A", .name "B"]) [("", .id "a"), ("", .id "b")]]] },
  .struct ["Map is a map, a balanced tree: nil is empty. Its functions are generated", "from Leanto/Core/Lib.lean."] "Map" ["K", "V"] [
    ⟨[], "Size", .name "Nat"⟩, ⟨[], "Key", .name "K"⟩, ⟨[], "Val", .name "V"⟩, ⟨[], "Left", .ptr (.app ["Map"] [.name "K", .name "V"])⟩,
    ⟨[], "Right", .ptr (.app ["Map"] [.name "K", .name "V"])⟩],
  .struct ["A yes is a map, as a weak pointer, and the function that said yes of it: two", "types of Lean's can be one of Go's."] "yes" [] [
    ⟨[], "of", .name "any"⟩, ⟨[], "is", .name "uintptr"⟩],
  .var [
    "asked is what Asked had a yes for, each at a place by its address. It keeps",
    "no map alive, and two that share a place are asked about in turn."] "asked" (.array 4096 (.app ["atomic", "Pointer"] [.name "yes"])),
  .fn {
    doc := [
      "Asked reports whether is(m), which it doesn't ask twice of a map of 64",
      "entries or more, nor of the parts of that size: of a map with a new entry,",
      "only what is new is gone through. No map is changed after it is made."],
    recv := some ("m", .ptr (.app ["Map"] [.name "K", .name "V"])), name := "Asked",
    params := [("is", .func [.ptr (.app ["Map"] [.name "K", .name "V"])] [.name "bool"])], rets := [.name "bool"],
    body := [
      .when (.bin "||" (.bin "==" (.id "m") (.id "nil")) (.bin "&&" (.bin "==" (.mem (.mem (.id "m") "Size") "big") (.str "")) (.bin "<" (.mem (.mem (.id "m") "Size") "small") (.int 64)))) [
        .ret [.app (.id "is") [.id "m"]]],
      .decl ["place"] [
        .un "&" (.idx (.id "asked") (.bin ">>" (.bin "*" (.conv (.name "uint32") (.bin ">>" (.conv (.name "uintptr") (.conv (.app [
          "unsafe", "Pointer"] []) (.id "m"))) (.int 4))) (.int 2654435761)) (.int 20)))],
      .decl ["this"] [
        .lit (.name "yes") [
          ("", .app (.name ["weak", "Make"] []) [.id "m"]), ("", .app (.mem (.app (.name ["reflect", "ValueOf"] []) [.id "is"]) "Pointer") [])]],
      .ifS (some (.decl ["x"] [.app (.mem (.id "place") "Load") []])) (.bin "&&" (.bin "!=" (.id "x") (.id "nil")) (.bin "==" (.un "*" (.id "x")) (.id "this"))) [
        .ret [.id "true"]] [],
      .when (.un "!" (.app (.id "is") [.id "m"])) [.ret [.id "false"]],
      .run (.app (.mem (.id "place") "Store") [.un "&" (.id "this")]),
      .ret [.id "true"]] },
  .struct ["Set is a set: a map's keys, in order."] "Set" ["T"] [⟨[], "Tree", .ptr (.app ["Map"] [.name "T", .name "bool"])⟩],
  .fn {
    doc := ["Is reports whether x was made by the constructor T."], name := "Is", generics := ["T"], params := [("x", .name "any")],
    rets := [.name "bool"], body := [.decl ["_", "ok"] [.is (.id "x") (.name "T")], .ret [.id "ok"]] },
  .fn {
    doc := ["Same is x: it keeps the compiler from working out a constant that does not", "fit, where a value wraps."], name := "Same",
    generics := ["T"], params := [("x", .name "T")], rets := [.name "T"], body := [.ret [.id "x"]] },
  .fn {
    doc := ["StrLt compares by code points, as Lean does."], name := "StrLt", params := [("a", .name "string"), ("b", .name "string")],
    rets := [.name "bool"],
    body := [
      .forS none none none [
        .when (.bin "==" (.id "b") (.str "")) [.ret [.id "false"]],
        .when (.bin "==" (.id "a") (.str "")) [.ret [.id "true"]],
        .decl ["x", "n"] [.app (.name ["utf8", "DecodeRuneInString"] []) [.id "a"]],
        .decl ["y", "m"] [.app (.name ["utf8", "DecodeRuneInString"] []) [.id "b"]],
        .when (.bin "!=" (.id "x") (.id "y")) [.ret [.bin "<" (.id "x") (.id "y")]],
        .set [.id "a", .id "b"] [.slice (.id "a") (some (.id "n")) none none, .slice (.id "b") (some (.id "m")) none none]]] },
  .fn {
    doc := ["cells is a list of n elements to be filled in, next to each other in memory."], name := "cells", generics := ["T"],
    params := [("n", .name "int")], rets := [.slice (.app ["List"] [.name "T"])],
    body := [
      .decl ["c"] [.app (.id "make") [.type (.slice (.app ["List"] [.name "T"])), .id "n"]],
      .forS (some (.decl ["i"] [.int 1])) (some (.bin "<" (.id "i") (.id "n"))) (some (.inc "+" (.id "i"))) [
        .set [.mem (.idx (.id "c") (.bin "-" (.id "i") (.int 1))) "Tail"] [.un "&" (.idx (.id "c") (.id "i"))]],
      .ret [.id "c"]] },
  .fn {
    doc := ["Len is how many elements xs has."], name := "Len", generics := ["T"], params := [("xs", .slice (.name "T"))], rets := [.name "Nat"],
    body := [.ret [.app (.id "NatOf") [.conv (.name "uint64") (.app (.id "len") [.id "xs"])]]] },
  .fn {
    doc := ["SetAt is xs with x at i."], name := "SetAt", generics := ["T"],
    params := [("xs", .slice (.name "T")), ("i", .name "Nat"), ("x", .name "T")], rets := [.slice (.name "T")],
    body := [
      .decl ["r"] [.call (.id "append") [.conv (.slice (.name "T")) (.id "nil"), .id "xs"] true],
      .set [.idx (.id "r") (.app (.mem (.id "i") "Int") [])] [.id "x"],
      .ret [.id "r"]] },
  .fn {
    doc := ["Push is xs, then x."], name := "Push", generics := ["T"], params := [("xs", .slice (.name "T")), ("x", .name "T")],
    rets := [.slice (.name "T")],
    body := [
      .decl ["r"] [.app (.id "make") [.type (.slice (.name "T")), .bin "+" (.app (.id "len") [.id "xs"]) (.int 1)]],
      .run (.app (.id "copy") [.id "r", .id "xs"]),
      .set [.idx (.id "r") (.app (.id "len") [.id "xs"])] [.id "x"],
      .ret [.id "r"]] },
  .fn {
    doc := ["OfList is a list as a slice."], name := "OfList", generics := ["T"], params := [("l", .ptr (.app ["List"] [.name "T"]))],
    rets := [.slice (.name "T")],
    body := [
      .decl ["n"] [.int 0],
      .forS (some (.decl ["k"] [.id "l"])) (some (.bin "!=" (.id "k") (.id "nil"))) (some (.set [.id "k"] [.mem (.id "k") "Tail"])) [
        .inc "+" (.id "n")],
      .decl ["r"] [.app (.id "make") [.type (.slice (.name "T")), .int 0, .id "n"]],
      .forS none (some (.bin "!=" (.id "l") (.id "nil"))) (some (.set [.id "l"] [.mem (.id "l") "Tail"])) [
        .set [.id "r"] [.app (.id "append") [.id "r", .mem (.id "l") "Head"]]],
      .ret [.id "r"]] },
  .fn {
    doc := ["ToList is a slice as a list."], name := "ToList", generics := ["T"], params := [("xs", .slice (.name "T"))],
    rets := [.ptr (.app ["List"] [.name "T"])],
    body := [
      .when (.bin "==" (.app (.id "len") [.id "xs"]) (.int 0)) [.ret [.id "nil"]],
      .decl ["c"] [.app (.name ["cells"] [.name "T"]) [.app (.id "len") [.id "xs"]]],
      .range "i" "" (.id "xs") [.set [.mem (.idx (.id "c") (.id "i")) "Head"] [.idx (.id "xs") (.id "i")]],
      .ret [.un "&" (.idx (.id "c") (.int 0))]] },
  .fn {
    doc := ["ListMap is a slice as a list, with each element mapped (boundary conversions)."], name := "ListMap", generics := ["A", "B"],
    params := [("xs", .slice (.name "A")), ("f", .func [.name "A"] [.name "B"])], rets := [.ptr (.app ["List"] [.name "B"])],
    body := [.ret [.app (.id "ToList") [.app (.id "MapSlice") [.id "xs", .id "f"]]]] },
  .fn {
    doc := ["OfListMap is a list as a slice, with each element mapped (boundary conversions)."], name := "OfListMap", generics := ["A", "B"],
    params := [("l", .ptr (.app ["List"] [.name "A"])), ("f", .func [.name "A"] [.name "B"])], rets := [.slice (.name "B")],
    body := [.ret [.app (.id "MapSlice") [.app (.id "OfList") [.id "l"], .id "f"]]] },
  .fn {
    doc := ["MapSlice is a slice with each element mapped (boundary conversions)."], name := "MapSlice", generics := ["A", "B"],
    params := [("xs", .slice (.name "A")), ("f", .func [.name "A"] [.name "B"])], rets := [.slice (.name "B")],
    body := [
      .decl ["r"] [.app (.id "make") [.type (.slice (.name "B")), .app (.id "len") [.id "xs"]]],
      .range "i" "x" (.id "xs") [.set [.idx (.id "r") (.id "i")] [.app (.id "f") [.id "x"]]],
      .ret [.id "r"]] },
  .fn {
    doc := ["Reverse is l backwards."], name := "Reverse", generics := ["T"], params := [("l", .ptr (.app ["List"] [.name "T"]))],
    rets := [.ptr (.app ["List"] [.name "T"])], body := [.ret [.app (.id "ReverseOnto") [.id "l", .id "nil"]]] },
  .fn {
    doc := ["ReverseOnto is l backwards, then rest."], name := "ReverseOnto", generics := ["T"],
    params := [("l", .ptr (.app ["List"] [.name "T"])), ("rest", .ptr (.app ["List"] [.name "T"]))], rets := [.ptr (.app ["List"] [.name "T"])],
    body := [
      .decl ["n"] [.int 0],
      .forS (some (.decl ["k"] [.id "l"])) (some (.bin "!=" (.id "k") (.id "nil"))) (some (.set [.id "k"] [.mem (.id "k") "Tail"])) [
        .inc "+" (.id "n")],
      .when (.bin "==" (.id "n") (.int 0)) [.ret [.id "rest"]],
      .decl ["c"] [.app (.name ["cells"] [.name "T"]) [.id "n"]],
      .set [.mem (.idx (.id "c") (.bin "-" (.id "n") (.int 1))) "Tail"] [.id "rest"],
      .forS (some (.decl ["i"] [.bin "-" (.id "n") (.int 1)])) (some (.bin ">=" (.id "i") (.int 0))) (some (.inc "-" (.id "i"))) [
        .set [.mem (.idx (.id "c") (.id "i")) "Head"] [.mem (.id "l") "Head"],
        .set [.id "l"] [.mem (.id "l") "Tail"]],
      .ret [.un "&" (.idx (.id "c") (.int 0))]] },
  .fn {
    doc := ["Append is xs, then ys."], name := "Append", generics := ["T"], params := [("xs", .slice (.name "T")), ("ys", .slice (.name "T"))],
    rets := [.slice (.name "T")],
    body := [
      .when (.bin "==" (.app (.id "len") [.id "ys"]) (.int 0)) [.ret [.id "xs"]],
      .ret [.call (.id "append") [.slice (.id "xs") none (some (.app (.id "len") [.id "xs"])) (some (.app (.id "len") [.id "xs"])), .id "ys"] true]] },
  .fn {
    name := "clampIndex", params := [("n", .name "Nat"), ("length", .name "int")], rets := [.name "int"],
    body := [
      .ifS (some (.decl ["v", "ok"] [.app (.mem (.id "n") "Uint64") []])) (.bin "&&" (.id "ok") (.bin "<" (.id "v") (.conv (.name "uint64") (.id "length")))) [
        .ret [.conv (.name "int") (.id "v")]] [],
      .ret [.id "length"]] },
  .fn {
    doc := ["Slice is xs from start up to stop, as far as it goes."], name := "Slice", generics := ["T"],
    params := [("xs", .slice (.name "T")), ("start", .name "Nat"), ("stop", .name "Nat")], rets := [.slice (.name "T")],
    body := [
      .decl ["a", "b"] [
        .app (.id "clampIndex") [.id "start", .app (.id "len") [.id "xs"]], .app (.id "clampIndex") [.id "stop", .app (.id "len") [.id "xs"]]],
      .when (.bin ">=" (.id "a") (.id "b")) [.ret [.id "nil"]],
      .ret [.slice (.id "xs") (some (.id "a")) (some (.id "b")) (some (.id "b"))]] }]

/-- chars.go -/
def charsItems : List Item := [
  .struct [
    "Chars is a list of characters: those of s, and then those of next. s is",
    "empty in the empty list alone. A string is such a list as it is, and a",
    "character is put in front of one by a cell that has only that character."] "Chars" [] [
    ⟨[], "s", .name "string"⟩, ⟨[], "next", .ptr (.name "Chars")⟩],
  .const ["ascii is the one-byte strings."] "ascii" (.str "\x00\x01\x02\x03\x04\x05\x06\x07\x08\x09\x0a\x0b\x0c\x0d\x0e\x0f\x10\x11\x12\x13\x14\x15\x16\x17\x18\x19\x1a\x1b\x1c\x1d\x1e\x1f !\"#$%&'()*+,-./0123456789:;<=>?@ABCDEFGHIJKLMNOPQRSTUVWXYZ[\\]^_`abcdefghijklmnopqrstuvwxyz{|}~\x7f"),
  .fn {
    doc := ["MarshalText writes l as text: in JSON, a string."], recv := some ("l", .name "Chars"), name := "MarshalText", params := [],
    rets := [.slice (.name "byte"), .name "error"], body := [.ret [.conv (.slice (.name "byte")) (.app (.id "StrOfChars") [.id "l"]), .id "nil"]] },
  .fn {
    doc := ["UnmarshalText reads the characters of a text."], recv := some ("l", .ptr (.name "Chars")), name := "UnmarshalText",
    params := [("text", .slice (.name "byte"))], rets := [.name "error"],
    body := [
      .when (.un "!" (.app (.name ["utf8", "Valid"] []) [.id "text"])) [
        .ret [.app (.name ["errors", "New"] []) [.str "rt.Chars: the text is not UTF-8"]]],
      .set [.un "*" (.id "l")] [.app (.id "StrChars") [.conv (.name "string") (.id "text")]],
      .ret [.id "nil"]] },
  .fn {
    doc := ["IsEmpty reports whether l has no elements."], recv := some ("l", .name "Chars"), name := "IsEmpty", params := [],
    rets := [.name "bool"], body := [.ret [.bin "==" (.mem (.id "l") "s") (.str "")]] },
  .fn {
    doc := ["Head is the first character of l, which is not empty."], recv := some ("l", .name "Chars"), name := "Head", params := [],
    rets := [.name "rune"],
    body := [
      .ifS (some (.decl ["c"] [.idx (.mem (.id "l") "s") (.int 0)])) (.bin "<" (.id "c") (.name ["utf8", "RuneSelf"] [])) [
        .ret [.conv (.name "rune") (.id "c")]] [],
      .ret [.app (.mem (.id "l") "head") []]] },
  .fn {
    doc := ["head is Head for a character of more than one byte."], recv := some ("l", .name "Chars"), name := "head", params := [],
    rets := [.name "rune"], body := [.decl ["c", "_"] [.app (.name ["utf8", "DecodeRuneInString"] []) [.mem (.id "l") "s"]], .ret [.id "c"]] },
  .fn {
    doc := ["Tail is l without its first character; l is not empty."], recv := some ("l", .name "Chars"), name := "Tail", params := [],
    rets := [.name "Chars"],
    body := [
      .when (.bin "&&" (.bin ">" (.app (.id "len") [.mem (.id "l") "s"]) (.int 1)) (.bin "<" (.idx (.mem (.id "l") "s") (.int 0)) (.name [
        "utf8", "RuneSelf"] []))) [.set [.mem (.id "l") "s"] [.slice (.mem (.id "l") "s") (some (.int 1)) none none], .ret [.id "l"]],
      .ret [.app (.mem (.id "l") "tail") []]] },
  .fn {
    doc := ["tail is Tail for a character of more than one byte, or the last of s."], recv := some ("l", .name "Chars"), name := "tail",
    params := [], rets := [.name "Chars"],
    body := [
      .decl ["_", "n"] [.app (.name ["utf8", "DecodeRuneInString"] []) [.mem (.id "l") "s"]],
      .when (.bin "<" (.id "n") (.app (.id "len") [.mem (.id "l") "s"])) [
        .ret [.lit (.name "Chars") [("", .slice (.mem (.id "l") "s") (some (.id "n")) none none), ("", .mem (.id "l") "next")]]],
      .when (.bin "==" (.mem (.id "l") "next") (.id "nil")) [.ret [.lit (.name "Chars") []]],
      .ret [.un "*" (.mem (.id "l") "next")]] },
  .fn {
    doc := ["follow is the list of what is in s, which is not empty, then l."], name := "follow",
    params := [("s", .name "string"), ("l", .name "Chars")], rets := [.name "Chars"],
    body := [
      .when (.bin "==" (.mem (.id "l") "s") (.str "")) [.ret [.lit (.name "Chars") [("", .id "s"), ("", .id "nil")]]],
      .decl ["next"] [.app (.id "new") [.type (.name "Chars")]],
      .set [.un "*" (.id "next")] [.id "l"],
      .ret [.lit (.name "Chars") [("", .id "s"), ("", .id "next")]]] },
  .fn {
    doc := ["ConsChar is the list of c, then l."], name := "ConsChar", params := [("c", .name "rune"), ("l", .name "Chars")],
    rets := [.name "Chars"],
    body := [
      .when (.bin "<" (.id "c") (.name ["utf8", "RuneSelf"] [])) [
        .ret [.app (.id "follow") [.slice (.id "ascii") (some (.id "c")) (some (.bin "+" (.id "c") (.int 1))) none, .id "l"]]],
      .ret [.app (.id "follow") [.conv (.name "string") (.id "c"), .id "l"]]] },
  .fn {
    doc := ["CharsOf is the list of cs."], name := "CharsOf", params := [("cs", .dots (.name "rune"))], rets := [.name "Chars"],
    body := [.ret [.lit (.name "Chars") [("", .conv (.name "string") (.id "cs")), ("", .id "nil")]]] },
  .fn {
    doc := ["StrChars is the characters of s."], name := "StrChars", params := [("s", .name "string")], rets := [.name "Chars"],
    body := [.ret [.lit (.name "Chars") [("", .id "s"), ("", .id "nil")]]] },
  .fn {
    doc := ["bytes is how long the text of l is."], recv := some ("l", .name "Chars"), name := "bytes", params := [], rets := [.name "int"],
    body := [
      .decl ["n"] [.app (.id "len") [.mem (.id "l") "s"]],
      .forS none (some (.bin "!=" (.mem (.id "l") "next") (.id "nil"))) none [
        .set [.id "l"] [.un "*" (.mem (.id "l") "next")],
        .setOp "+" (.id "n") (.app (.id "len") [.mem (.id "l") "s"])],
      .ret [.id "n"]] },
  .fn {
    doc := ["StrOfChars is the string of some characters."], name := "StrOfChars", params := [("l", .name "Chars")], rets := [.name "string"],
    body := [
      .when (.bin "==" (.mem (.id "l") "next") (.id "nil")) [.ret [.mem (.id "l") "s"]],
      .decl ["b"] [.app (.id "make") [.type (.slice (.name "byte")), .int 0, .app (.mem (.id "l") "bytes") []]],
      .forS none (some (.bin "!=" (.mem (.id "l") "next") (.id "nil"))) none [
        .set [.id "b"] [.call (.id "append") [.id "b", .mem (.id "l") "s"] true],
        .set [.id "l"] [.un "*" (.mem (.id "l") "next")]],
      .ret [.conv (.name "string") (.call (.id "append") [.id "b", .mem (.id "l") "s"] true)]] },
  .fn {
    doc := ["ReverseChars is l backwards."], name := "ReverseChars", params := [("l", .name "Chars")], rets := [.name "Chars"],
    body := [.ret [.app (.id "ReverseCharsOnto") [.id "l", .lit (.name "Chars") []]]] },
  .fn {
    doc := ["ReverseCharsOnto is l backwards, then rest."], name := "ReverseCharsOnto",
    params := [("l", .name "Chars"), ("rest", .name "Chars")], rets := [.name "Chars"],
    body := [
      .when (.bin "==" (.mem (.id "l") "s") (.str "")) [.ret [.id "rest"]],
      .decl ["b"] [.app (.id "make") [.type (.slice (.name "byte")), .app (.mem (.id "l") "bytes") []]],
      .decl ["at"] [.app (.id "len") [.id "b"]],
      .forS none (some (.bin "!=" (.mem (.id "l") "s") (.str ""))) none [
        .decl ["n"] [.int 1],
        .when (.bin ">=" (.idx (.mem (.id "l") "s") (.int 0)) (.name ["utf8", "RuneSelf"] [])) [
          .set [.id "_", .id "n"] [.app (.name ["utf8", "DecodeRuneInString"] []) [.mem (.id "l") "s"]]],
        .setOp "-" (.id "at") (.id "n"),
        .run (.app (.id "copy") [.slice (.id "b") (some (.id "at")) none none, .slice (.mem (.id "l") "s") none (some (.id "n")) none]),
        .set [.id "l"] [.app (.mem (.id "l") "Tail") []]],
      .ret [.app (.id "follow") [.conv (.name "string") (.id "b"), .id "rest"]]] },
  .fn {
    doc := ["SliceOfChars is some characters as a slice."], name := "SliceOfChars", params := [("l", .name "Chars")],
    rets := [.slice (.name "rune")], body := [.ret [.conv (.slice (.name "rune")) (.app (.id "StrOfChars") [.id "l"])]] },
  .fn {
    doc := ["IsStr tells whether s is valid UTF-8, as Lean's strings are."], name := "IsStr", params := [("s", .name "string")],
    rets := [.name "bool"], body := [.ret [.app (.name ["utf8", "ValidString"] []) [.id "s"]]] },
  .fn {
    doc := ["IsChar tells whether c is a character: not every rune is one."], name := "IsChar", params := [("c", .name "rune")],
    rets := [.name "bool"],
    body := [
      .ret [
        .bin "&&" (.bin "&&" (.bin ">=" (.id "c") (.int 0)) (.bin "<=" (.id "c") (.int 1114111))) (.bin "||" (.bin "<" (.id "c") (.int 55296)) (.bin ">" (.id "c") (.int 57343)))]] },
  .fn {
    doc := ["HostStr is what a host function returned as a string, refused if it is not valid UTF-8."], name := "HostStr",
    params := [("s", .name "string")], rets := [.name "string"],
    body := [
      .when (.un "!" (.app (.name ["utf8", "ValidString"] []) [.id "s"])) [
        .run (.app (.id "panic") [.str "a callback's result: expected a string of UTF-8"])],
      .ret [.id "s"]] },
  .fn {
    doc := ["HostChar is what a host function returned as a character, refused if it is not one."], name := "HostChar",
    params := [("c", .name "rune")], rets := [.name "rune"],
    body := [
      .when (.bin "||" (.bin "||" (.bin "<" (.id "c") (.int 0)) (.bin ">" (.id "c") (.int 1114111))) (.bin "&&" (.bin ">=" (.id "c") (.int 55296)) (.bin "<=" (.id "c") (.int 57343)))) [
        .run (.app (.id "panic") [.str "a callback's result: expected a character"])],
      .ret [.id "c"]] }]

/-- The files of the package `rt`, as gen writes them. -/
def rtFiles : List (String × String) :=
  let note (ls : List String) : List String := ls.map fun l => if l.isEmpty then "//" else "// " ++ l
  [("rt.go", Ast.file (note ["Package rt is what generated Go calls: the types of Lean's data, and one", "function per operation that has no operator of its own. `gop`",
      "(Leanto/Backend/Go/GoOps.lean) says what each operation does, and proves that equal to", "the operation of Leanto/Core/Core.lean. Nothing here changes a value it was given."])
      "rt" (["reflect", "sync/atomic", "unicode/utf8", "unsafe", "weak"].map ("", ·)) rtItems),
   ("num.go", Ast.file (note ["Lean's Nat and Int. Leanto/Backend/Go/GoReal.lean proves what these functions return."] ++ [""]) "rt"
      (["fmt", "math", "math/big", "math/bits", "slices", "strconv", "unsafe"].map ("", ·)) numItems),
   ("chars.go", Ast.file [] "rt" (["errors", "unicode/utf8"].map ("", ·)) charsItems)]

end Leanto.Backend.Go
