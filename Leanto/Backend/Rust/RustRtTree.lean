import Leanto.Backend.Rust.RustAst
/-!
# The runtime of Rust, as trees

What generated Rust calls: numbers, lists, arrays and maps. `rsop` (RustOps.lean) says what each function does, and RustReal.lean proves that these
do it. `numText` and `rtText` are what gen writes of them.
-/
namespace Leanto.Backend.Rust
open Ast

/-- `impl tr<R> for L` for owned and borrowed operands and for literals, by `f(&L, &R)`. -/
def operator (ty tr m f lit : String) : List Item :=
  let t : Ty := .path [ty]; let r : Ty := .ref none false t; let n : Ty := .path [lit]
  let one (a b : Ty) (x y : E) : Item := .impl [] [] [] (some (.app [tr] [b])) a [("Output", t)] []
    [{ name := m, self := .own, params := [(.bind false "b", b)], ret := some t, body := .gives (.call (.path [f]) [x, y]) }]
  let self : E := .path ["self"]; let b : E := .path ["b"]; let to (e : E) : E := .un "&" e
  let big (e : E) : E := to (.call (.path [ty, "from"]) [e])
  [one t t (to self) (to b), one t r (to self) b, one r t self (to b), one r r self b,
   one t n (to self) (big b), one r n self (big b), one n t (big self) (to b), one n r (big self) b]
def operators (ty lit : String) : List Item :=
  let f (op : String) := s!"{ty.toLower}_{op}"
  operator ty "Add" "add" (f "add") lit ++ operator ty "Sub" "sub" (f "sub") lit ++ operator ty "Mul" "mul" (f "mul") lit ++
    operator ty "Div" "div" (f "div") lit ++ operator ty "Rem" "rem" (f "rem") lit

/-- num.rs: natural numbers. -/
def natItems : List Item := [
  .use false ["num_bigint"] ["BigInt", "BigUint"], .use false ["num_integer", "Integer"] [], .use false ["num_traits"] ["Signed", "ToPrimitive"],
  .use false ["std", "cmp", "Ordering"] [], .use false ["std", "fmt"] [], .use false ["std", "ops"] ["Add", "Div", "Mul", "Rem", "Sub"],
  .use false ["std", "str", "FromStr"] [], .use false ["std", "sync", "Arc"] [],
  .struct ["Lean's `Nat`: a natural number of any size."] ["Clone", "PartialEq", "Eq", "Hash"] [] true "Nat" [] (.tuple [.path ["N"]]),
  .enum ["Invariant: `Big` only holds values above `u64::MAX`."] ["Clone", "PartialEq", "Eq", "Hash"] [] false "N" [] [
    ([], "Small", .tuple [.path ["u64"]]), ([], "Big", .tuple [.app ["Arc"] [.path ["BigUint"]]])],
  .impl [] [] [] none (.path ["Nat"]) [] [("ZERO", .path ["Nat"], .call (.path ["Nat"]) [.call (.path ["N", "Small"]) [.int 0]])] [
    { name := "of_big", params := [(.bind false "b", .path ["BigUint"])], ret := some (.path ["Nat"]),
      body := .gives (.matchE (.dot (.path ["b"]) "to_u64") [
        ([.con ["Some"] [.bind false "n"]], none, .call (.path ["Nat"]) [.call (.path ["N", "Small"]) [.path ["n"]]]),
        ([.path ["None"]], none, .call (.path ["Nat"]) [.call (.path ["N", "Big"]) [.call (.path ["Arc", "new"]) [.path ["b"]]]])]) },
    { name := "to_big", self := .ref, params := [], ret := some (.path ["BigUint"]),
      body := .gives (.matchE (.un "&" (.field (.path ["self"]) "0")) [
        ([.con ["N", "Small"] [.bind false "n"]], none, .call (.path ["BigUint", "from"]) [.un "*" (.path ["n"])]),
        ([.con ["N", "Big"] [.bind false "b"]], none, .dot (.un "*" (.un "*" (.path ["b"]))) "clone")]) },
    { doc := ["A literal too large for `u64`."], pub := true, name := "lit", params := [(.bind false "digits", .ref none false (.path ["str"]))],
      ret := some (.path ["Nat"]), body := .gives (.dot (.dot (.path ["digits"]) "parse") "expect" [.str "a decimal literal"]) },
    { pub := true, name := "from_usize", params := [(.bind false "n", .path ["usize"])], ret := some (.path ["Nat"]),
      body := .gives (.call (.path ["Nat"]) [.call (.path ["N", "Small"]) [.cast (.path ["n"]) (.path ["u64"])]]) },
    { pub := true, name := "to_u64", self := .ref, params := [], ret := some (.app ["Option"] [.path ["u64"]]),
      body := .gives (.matchE (.un "&" (.field (.path ["self"]) "0")) [
        ([.con ["N", "Small"] [.bind false "n"]], none, .call (.path ["Some"]) [.un "*" (.path ["n"])]),
        ([.con ["N", "Big"] [.wild]], none, .path ["None"])]) },
    { doc := ["The value as an index; `None` if it is beyond any possible length."], pub := true, name := "to_usize", self := .ref, params := [],
      ret := some (.app ["Option"] [.path ["usize"]]),
      body := .gives (.dot (.dot (.path ["self"]) "to_u64") "and_then" [
        .fn [.bind false "n"] (.dot (.call (.path ["usize", "try_from"]) [.path ["n"]]) "ok")]) },
    { doc := ["The value modulo 2^64 (`UInt64.ofNat`)."], pub := true, name := "to_u64_wrapping", self := .ref, params := [],
      ret := some (.path ["u64"]),
      body := .gives (.matchE (.un "&" (.field (.path ["self"]) "0")) [
        ([.con ["N", "Small"] [.bind false "n"]], none, .un "*" (.path ["n"])),
        ([.con ["N", "Big"] [.bind false "b"]], none, .dot (.dot (.dot (.path ["b"]) "iter_u64_digits") "next") "unwrap_or" [.int 0])]) },
    { doc := ["The value modulo 2^32 (`UInt32.ofNat`)."], pub := true, name := "to_u32_wrapping", self := .ref, params := [],
      ret := some (.path ["u32"]), body := .gives (.cast (.dot (.path ["self"]) "to_u64_wrapping") (.path ["u32"])) },
    { doc := ["The value modulo 2^16 (`UInt16.ofNat`)."], pub := true, name := "to_u16_wrapping", self := .ref, params := [],
      ret := some (.path ["u16"]), body := .gives (.cast (.dot (.path ["self"]) "to_u64_wrapping") (.path ["u16"])) },
    { doc := ["The value modulo 2^8 (`UInt8.ofNat`)."], pub := true, name := "to_u8_wrapping", self := .ref, params := [],
      ret := some (.path ["u8"]), body := .gives (.cast (.dot (.path ["self"]) "to_u64_wrapping") (.path ["u8"])) }],
  .impl [] [] [] (some (.path ["Default"])) (.path ["Nat"]) [] [] [
    { name := "default", params := [], ret := some (.path ["Nat"]), body := .gives (.path ["Nat", "ZERO"]) }],
  .impl [] [] [] (some (.app ["From"] [.path ["u64"]])) (.path ["Nat"]) [] [] [
    { name := "from", params := [(.bind false "n", .path ["u64"])], ret := some (.path ["Nat"]),
      body := .gives (.call (.path ["Nat"]) [.call (.path ["N", "Small"]) [.path ["n"]]]) }],
  .impl [] [] [] (some (.app ["From"] [.path ["BigUint"]])) (.path ["Nat"]) [] [] [
    { name := "from", params := [(.bind false "b", .path ["BigUint"])], ret := some (.path ["Nat"]),
      body := .gives (.call (.path ["Nat", "of_big"]) [.path ["b"]]) }],
  .impl [] [] [] (some (.app ["From"] [.ref none false (.path ["Nat"])])) (.path ["BigUint"]) [] [] [
    { name := "from", params := [(.bind false "n", .ref none false (.path ["Nat"]))], ret := some (.path ["BigUint"]),
      body := .gives (.dot (.path ["n"]) "to_big") }],
  .impl [] [] [] (some (.path ["FromStr"])) (.path ["Nat"]) [("Err", .path ["num_bigint", "ParseBigIntError"])] [] [
    { name := "from_str", params := [(.bind false "s", .ref none false (.path ["str"]))],
      ret := some (.app ["Result"] [.path ["Nat"], .path ["Self", "Err"]]),
      body := .gives (.matchE (.method (.path ["s"]) "parse" [.path ["u64"]] []) [
        ([.con ["Ok"] [.bind false "n"]], none, .call (.path ["Ok"]) [.call (.path ["Nat"]) [.call (.path ["N", "Small"]) [.path ["n"]]]]),
        ([.con ["Err"] [.wild]], none, .dot (.method (.path ["s"]) "parse" [.path ["BigUint"]] []) "map" [.path ["Nat", "of_big"]])]) }],
  .impl [] [] [] (some (.path ["fmt", "Display"])) (.path ["Nat"]) [] [] [
    { name := "fmt", self := .ref, params := [(.bind false "f", .ref none true (.app ["fmt", "Formatter"] [.life "_"]))],
      ret := some (.path ["fmt", "Result"]),
      body := .gives (.matchE (.un "&" (.field (.path ["self"]) "0")) [
        ([.con ["N", "Small"] [.bind false "n"]], none, .call (.path ["fmt", "Display", "fmt"]) [.path ["n"], .path ["f"]]),
        ([.con ["N", "Big"] [.bind false "b"]], none, .call (.path ["fmt", "Display", "fmt"]) [.path ["b"], .path ["f"]])]) }],
  .impl [] [] [] (some (.path ["fmt", "Debug"])) (.path ["Nat"]) [] [] [
    { name := "fmt", self := .ref, params := [(.bind false "f", .ref none true (.app ["fmt", "Formatter"] [.life "_"]))],
      ret := some (.path ["fmt", "Result"]), body := .gives (.call (.path ["fmt", "Display", "fmt"]) [.path ["self"], .path ["f"]]) }],
  .impl [] [] [] (some (.path ["Ord"])) (.path ["Nat"]) [] [] [
    { name := "cmp", self := .ref, params := [(.bind false "other", .ref none false (.path ["Nat"]))], ret := some (.path ["Ordering"]),
      body := .gives (.matchE (.tup [.un "&" (.field (.path ["self"]) "0"), .un "&" (.field (.path ["other"]) "0")]) [
        ([.tup [.con ["N", "Small"] [.bind false "a"], .con ["N", "Small"] [.bind false "b"]]], none, .dot (.path ["a"]) "cmp" [.path ["b"]]),
        ([.tup [.con ["N", "Small"] [.wild], .con ["N", "Big"] [.wild]]], none, .path ["Ordering", "Less"]),
        ([.tup [.con ["N", "Big"] [.wild], .con ["N", "Small"] [.wild]]], none, .path ["Ordering", "Greater"]),
        ([.tup [.con ["N", "Big"] [.bind false "a"], .con ["N", "Big"] [.bind false "b"]]], none, .dot (.path ["a"]) "cmp" [.path ["b"]])]) }],
  .impl [] [] [] (some (.path ["PartialOrd"])) (.path ["Nat"]) [] [] [
    { name := "partial_cmp", self := .ref, params := [(.bind false "other", .ref none false (.path ["Nat"]))],
      ret := some (.app ["Option"] [.path ["Ordering"]]), body := .gives (.call (.path ["Some"]) [.dot (.path ["self"]) "cmp" [.path ["other"]]]) }],
  .impl [] [] [] (some (.app ["PartialEq"] [.path ["u64"]])) (.path ["Nat"]) [] [] [
    { name := "eq", self := .ref, params := [(.bind false "other", .ref none false (.path ["u64"]))], ret := some (.path ["bool"]),
      body := .gives (.bin "==" (.field (.path ["self"]) "0") (.call (.path ["N", "Small"]) [.un "*" (.path ["other"])])) }],
  .impl [] [] [] (some (.app ["PartialEq"] [.path ["Nat"]])) (.path ["u64"]) [] [] [
    { name := "eq", self := .ref, params := [(.bind false "other", .ref none false (.path ["Nat"]))], ret := some (.path ["bool"]),
      body := .gives (.bin "==" (.path ["other"]) (.path ["self"])) }],
  .impl [] [] [] (some (.app ["PartialOrd"] [.path ["u64"]])) (.path ["Nat"]) [] [] [
    { name := "partial_cmp", self := .ref, params := [(.bind false "other", .ref none false (.path ["u64"]))],
      ret := some (.app ["Option"] [.path ["Ordering"]]),
      body := .gives (.call (.path ["Some"]) [.dot (.path ["self"]) "cmp" [.un "&" (.call (.path ["Nat", "from"]) [.un "*" (.path ["other"])])]]) }],
  .impl [] [] [] (some (.app ["PartialOrd"] [.path ["Nat"]])) (.path ["u64"]) [] [] [
    { name := "partial_cmp", self := .ref, params := [(.bind false "other", .ref none false (.path ["Nat"]))],
      ret := some (.app ["Option"] [.path ["Ordering"]]),
      body := .gives (.call (.path ["Some"]) [.dot (.call (.path ["Nat", "from"]) [.un "*" (.path ["self"])]) "cmp" [.path ["other"]]]) }],
  .fn {
    name := "nat_add", params := [(.bind false "a", .ref none false (.path ["Nat"])), (.bind false "b", .ref none false (.path ["Nat"]))],
    ret := some (.path ["Nat"]),
    body := .mk [
      .run (.ifE [
        .isP (.tup [.con ["N", "Small"] [.bind false "x"], .con ["N", "Small"] [.bind false "y"]]) (.tup [
          .un "&" (.field (.path ["a"]) "0"), .un "&" (.field (.path ["b"]) "0")]),
        .isP (.con ["Some"] [.bind false "z"]) (.dot (.path ["x"]) "checked_add" [.un "*" (.path ["y"])])] (.does [
        .run (.ret (some (.call (.path ["Nat"]) [.call (.path ["N", "Small"]) [.path ["z"]]])))]) none)] (some (.call (.path ["Nat", "of_big"]) [
      .bin "+" (.dot (.path ["a"]) "to_big") (.dot (.path ["b"]) "to_big")])) },
  .fn {
    doc := ["Truncates at zero: `3 - 5 = 0`."], name := "nat_sub",
    params := [(.bind false "a", .ref none false (.path ["Nat"])), (.bind false "b", .ref none false (.path ["Nat"]))], ret := some (.path ["Nat"]),
    body := .mk [
      .run (.ifE [.is (.bin "<=" (.path ["a"]) (.path ["b"]))] (.does [.run (.ret (some (.path ["Nat", "ZERO"])))]) none),
      .run (.ifE [
        .isP (.tup [.con ["N", "Small"] [.bind false "x"], .con ["N", "Small"] [.bind false "y"]]) (.tup [
          .un "&" (.field (.path ["a"]) "0"), .un "&" (.field (.path ["b"]) "0")])] (.does [
        .run (.ret (some (.call (.path ["Nat"]) [.call (.path ["N", "Small"]) [.bin "-" (.path ["x"]) (.path ["y"])]])))]) none)] (some (.call (.path [
      "Nat", "of_big"]) [.bin "-" (.dot (.path ["a"]) "to_big") (.dot (.path ["b"]) "to_big")])) },
  .fn {
    name := "nat_mul", params := [(.bind false "a", .ref none false (.path ["Nat"])), (.bind false "b", .ref none false (.path ["Nat"]))],
    ret := some (.path ["Nat"]),
    body := .mk [
      .run (.ifE [
        .isP (.tup [.con ["N", "Small"] [.bind false "x"], .con ["N", "Small"] [.bind false "y"]]) (.tup [
          .un "&" (.field (.path ["a"]) "0"), .un "&" (.field (.path ["b"]) "0")]),
        .isP (.con ["Some"] [.bind false "z"]) (.dot (.path ["x"]) "checked_mul" [.un "*" (.path ["y"])])] (.does [
        .run (.ret (some (.call (.path ["Nat"]) [.call (.path ["N", "Small"]) [.path ["z"]]])))]) none)] (some (.call (.path ["Nat", "of_big"]) [
      .bin "*" (.dot (.path ["a"]) "to_big") (.dot (.path ["b"]) "to_big")])) },
  .fn {
    doc := ["Division by zero is zero."], name := "nat_div",
    params := [(.bind false "a", .ref none false (.path ["Nat"])), (.bind false "b", .ref none false (.path ["Nat"]))], ret := some (.path ["Nat"]),
    body := .mk [
      .run (.ifE [.is (.bin "==" (.un "*" (.path ["b"])) (.int 0))] (.does [.run (.ret (some (.path ["Nat", "ZERO"])))]) none),
      .run (.ifE [
        .isP (.tup [.con ["N", "Small"] [.bind false "x"], .con ["N", "Small"] [.bind false "y"]]) (.tup [
          .un "&" (.field (.path ["a"]) "0"), .un "&" (.field (.path ["b"]) "0")])] (.does [
        .run (.ret (some (.call (.path ["Nat"]) [.call (.path ["N", "Small"]) [.bin "/" (.path ["x"]) (.path ["y"])]])))]) none)] (some (.call (.path [
      "Nat", "of_big"]) [.bin "/" (.dot (.path ["a"]) "to_big") (.dot (.path ["b"]) "to_big")])) },
  .fn {
    doc := ["Modulo zero is the dividend."], name := "nat_rem",
    params := [(.bind false "a", .ref none false (.path ["Nat"])), (.bind false "b", .ref none false (.path ["Nat"]))], ret := some (.path ["Nat"]),
    body := .mk [
      .run (.ifE [.is (.bin "==" (.un "*" (.path ["b"])) (.int 0))] (.does [.run (.ret (some (.dot (.path ["a"]) "clone")))]) none),
      .run (.ifE [
        .isP (.tup [.con ["N", "Small"] [.bind false "x"], .con ["N", "Small"] [.bind false "y"]]) (.tup [
          .un "&" (.field (.path ["a"]) "0"), .un "&" (.field (.path ["b"]) "0")])] (.does [
        .run (.ret (some (.call (.path ["Nat"]) [.call (.path ["N", "Small"]) [.bin "%" (.path ["x"]) (.path ["y"])]])))]) none)] (some (.call (.path [
      "Nat", "of_big"]) [.bin "%" (.dot (.path ["a"]) "to_big") (.dot (.path ["b"]) "to_big")])) }]

/-- num.rs: integers. -/
def intItems : List Item := [
  .struct ["Lean's `Int`: an integer of any size."] ["Clone", "PartialEq", "Eq", "Hash"] [] true "Int" [] (.tuple [.path ["I"]]),
  .enum ["Invariant: `Big` only holds values outside the `i64` range."] ["Clone", "PartialEq", "Eq", "Hash"] [] false "I" [] [
    ([], "Small", .tuple [.path ["i64"]]), ([], "Big", .tuple [.app ["Arc"] [.path ["BigInt"]]])],
  .impl [] [] [] none (.path ["Int"]) [] [("ZERO", .path ["Int"], .call (.path ["Int"]) [.call (.path ["I", "Small"]) [.int 0]])] [
    { name := "of_big", params := [(.bind false "b", .path ["BigInt"])], ret := some (.path ["Int"]),
      body := .gives (.matchE (.dot (.path ["b"]) "to_i64") [
        ([.con ["Some"] [.bind false "n"]], none, .call (.path ["Int"]) [.call (.path ["I", "Small"]) [.path ["n"]]]),
        ([.path ["None"]], none, .call (.path ["Int"]) [.call (.path ["I", "Big"]) [.call (.path ["Arc", "new"]) [.path ["b"]]]])]) },
    { name := "to_big", self := .ref, params := [], ret := some (.path ["BigInt"]),
      body := .gives (.matchE (.un "&" (.field (.path ["self"]) "0")) [
        ([.con ["I", "Small"] [.bind false "n"]], none, .call (.path ["BigInt", "from"]) [.un "*" (.path ["n"])]),
        ([.con ["I", "Big"] [.bind false "b"]], none, .dot (.un "*" (.un "*" (.path ["b"]))) "clone")]) },
    { doc := ["A literal too large for `i64`."], pub := true, name := "lit", params := [(.bind false "digits", .ref none false (.path ["str"]))],
      ret := some (.path ["Int"]), body := .gives (.dot (.dot (.path ["digits"]) "parse") "expect" [.str "a decimal literal"]) },
    { pub := true, name := "to_i64", self := .ref, params := [], ret := some (.app ["Option"] [.path ["i64"]]),
      body := .gives (.matchE (.un "&" (.field (.path ["self"]) "0")) [
        ([.con ["I", "Small"] [.bind false "n"]], none, .call (.path ["Some"]) [.un "*" (.path ["n"])]),
        ([.con ["I", "Big"] [.wild]], none, .path ["None"])]) },
    { doc := ["`Int.toNat`: negative values become 0."], pub := true, name := "to_nat", self := .ref, params := [], ret := some (.path ["Nat"]),
      body := .gives (.matchE (.un "&" (.field (.path ["self"]) "0")) [
        ([.con ["I", "Small"] [.bind false "n"]], none,
          .call (.path ["Nat", "from"]) [.dot (.call (.path ["u64", "try_from"]) [.un "*" (.path ["n"])]) "unwrap_or" [.int 0]]),
        ([.con ["I", "Big"] [.bind false "b"]], none,
          .dot (.dot (.dot (.path ["b"]) "to_biguint") "map" [.path ["Nat", "of_big"]]) "unwrap_or" [.path ["Nat", "ZERO"]])]) },
    { doc := ["`Int.natAbs`."], pub := true, name := "nat_abs", self := .ref, params := [], ret := some (.path ["Nat"]),
      body := .gives (.matchE (.un "&" (.field (.path ["self"]) "0")) [
        ([.con ["I", "Small"] [.bind false "n"]], none, .call (.path ["Nat", "from"]) [.dot (.path ["n"]) "unsigned_abs"]),
        ([.con ["I", "Big"] [.bind false "b"]], none, .call (.path ["Nat", "of_big"]) [.dot (.dot (.path ["b"]) "magnitude") "clone"])]) }],
  .impl [] [] [] (some (.path ["Default"])) (.path ["Int"]) [] [] [
    { name := "default", params := [], ret := some (.path ["Int"]), body := .gives (.path ["Int", "ZERO"]) }],
  .impl [] [] [] (some (.app ["From"] [.path ["i64"]])) (.path ["Int"]) [] [] [
    { name := "from", params := [(.bind false "n", .path ["i64"])], ret := some (.path ["Int"]),
      body := .gives (.call (.path ["Int"]) [.call (.path ["I", "Small"]) [.path ["n"]]]) }],
  .impl [] [] [] (some (.app ["From"] [.path ["BigInt"]])) (.path ["Int"]) [] [] [
    { name := "from", params := [(.bind false "b", .path ["BigInt"])], ret := some (.path ["Int"]),
      body := .gives (.call (.path ["Int", "of_big"]) [.path ["b"]]) }],
  .impl [] [] [] (some (.path ["FromStr"])) (.path ["Int"]) [("Err", .path ["num_bigint", "ParseBigIntError"])] [] [
    { name := "from_str", params := [(.bind false "s", .ref none false (.path ["str"]))],
      ret := some (.app ["Result"] [.path ["Int"], .path ["Self", "Err"]]),
      body := .gives (.matchE (.method (.path ["s"]) "parse" [.path ["i64"]] []) [
        ([.con ["Ok"] [.bind false "n"]], none, .call (.path ["Ok"]) [.call (.path ["Int"]) [.call (.path ["I", "Small"]) [.path ["n"]]]]),
        ([.con ["Err"] [.wild]], none, .dot (.method (.path ["s"]) "parse" [.path ["BigInt"]] []) "map" [.path ["Int", "of_big"]])]) }],
  .impl [] [] [] (some (.path ["fmt", "Display"])) (.path ["Int"]) [] [] [
    { name := "fmt", self := .ref, params := [(.bind false "f", .ref none true (.app ["fmt", "Formatter"] [.life "_"]))],
      ret := some (.path ["fmt", "Result"]),
      body := .gives (.matchE (.un "&" (.field (.path ["self"]) "0")) [
        ([.con ["I", "Small"] [.bind false "n"]], none, .call (.path ["fmt", "Display", "fmt"]) [.path ["n"], .path ["f"]]),
        ([.con ["I", "Big"] [.bind false "b"]], none, .call (.path ["fmt", "Display", "fmt"]) [.path ["b"], .path ["f"]])]) }],
  .impl [] [] [] (some (.path ["fmt", "Debug"])) (.path ["Int"]) [] [] [
    { name := "fmt", self := .ref, params := [(.bind false "f", .ref none true (.app ["fmt", "Formatter"] [.life "_"]))],
      ret := some (.path ["fmt", "Result"]), body := .gives (.call (.path ["fmt", "Display", "fmt"]) [.path ["self"], .path ["f"]]) }],
  .impl [] [] [] (some (.path ["Ord"])) (.path ["Int"]) [] [] [
    { name := "cmp", self := .ref, params := [(.bind false "other", .ref none false (.path ["Int"]))], ret := some (.path ["Ordering"]),
      body := .gives (.matchE (.tup [.un "&" (.field (.path ["self"]) "0"), .un "&" (.field (.path ["other"]) "0")]) [
        ([.tup [.con ["I", "Small"] [.bind false "a"], .con ["I", "Small"] [.bind false "b"]]], none, .dot (.path ["a"]) "cmp" [.path ["b"]]),
        ([.wild], none, .dot (.dot (.path ["self"]) "to_big") "cmp" [.un "&" (.dot (.path ["other"]) "to_big")])]) }],
  .impl [] [] [] (some (.path ["PartialOrd"])) (.path ["Int"]) [] [] [
    { name := "partial_cmp", self := .ref, params := [(.bind false "other", .ref none false (.path ["Int"]))],
      ret := some (.app ["Option"] [.path ["Ordering"]]), body := .gives (.call (.path ["Some"]) [.dot (.path ["self"]) "cmp" [.path ["other"]]]) }],
  .impl [] [] [] (some (.app ["PartialEq"] [.path ["i64"]])) (.path ["Int"]) [] [] [
    { name := "eq", self := .ref, params := [(.bind false "other", .ref none false (.path ["i64"]))], ret := some (.path ["bool"]),
      body := .gives (.bin "==" (.field (.path ["self"]) "0") (.call (.path ["I", "Small"]) [.un "*" (.path ["other"])])) }],
  .impl [] [] [] (some (.app ["PartialEq"] [.path ["Int"]])) (.path ["i64"]) [] [] [
    { name := "eq", self := .ref, params := [(.bind false "other", .ref none false (.path ["Int"]))], ret := some (.path ["bool"]),
      body := .gives (.bin "==" (.path ["other"]) (.path ["self"])) }],
  .impl [] [] [] (some (.app ["PartialOrd"] [.path ["i64"]])) (.path ["Int"]) [] [] [
    { name := "partial_cmp", self := .ref, params := [(.bind false "other", .ref none false (.path ["i64"]))],
      ret := some (.app ["Option"] [.path ["Ordering"]]),
      body := .gives (.call (.path ["Some"]) [.dot (.path ["self"]) "cmp" [.un "&" (.call (.path ["Int", "from"]) [.un "*" (.path ["other"])])]]) }],
  .impl [] [] [] (some (.app ["PartialOrd"] [.path ["Int"]])) (.path ["i64"]) [] [] [
    { name := "partial_cmp", self := .ref, params := [(.bind false "other", .ref none false (.path ["Int"]))],
      ret := some (.app ["Option"] [.path ["Ordering"]]),
      body := .gives (.call (.path ["Some"]) [.dot (.call (.path ["Int", "from"]) [.un "*" (.path ["self"])]) "cmp" [.path ["other"]]]) }],
  .fn {
    name := "int_add", params := [(.bind false "a", .ref none false (.path ["Int"])), (.bind false "b", .ref none false (.path ["Int"]))],
    ret := some (.path ["Int"]),
    body := .mk [
      .run (.ifE [
        .isP (.tup [.con ["I", "Small"] [.bind false "x"], .con ["I", "Small"] [.bind false "y"]]) (.tup [
          .un "&" (.field (.path ["a"]) "0"), .un "&" (.field (.path ["b"]) "0")]),
        .isP (.con ["Some"] [.bind false "z"]) (.dot (.path ["x"]) "checked_add" [.un "*" (.path ["y"])])] (.does [
        .run (.ret (some (.call (.path ["Int"]) [.call (.path ["I", "Small"]) [.path ["z"]]])))]) none)] (some (.call (.path ["Int", "of_big"]) [
      .bin "+" (.dot (.path ["a"]) "to_big") (.dot (.path ["b"]) "to_big")])) },
  .fn {
    name := "int_sub", params := [(.bind false "a", .ref none false (.path ["Int"])), (.bind false "b", .ref none false (.path ["Int"]))],
    ret := some (.path ["Int"]),
    body := .mk [
      .run (.ifE [
        .isP (.tup [.con ["I", "Small"] [.bind false "x"], .con ["I", "Small"] [.bind false "y"]]) (.tup [
          .un "&" (.field (.path ["a"]) "0"), .un "&" (.field (.path ["b"]) "0")]),
        .isP (.con ["Some"] [.bind false "z"]) (.dot (.path ["x"]) "checked_sub" [.un "*" (.path ["y"])])] (.does [
        .run (.ret (some (.call (.path ["Int"]) [.call (.path ["I", "Small"]) [.path ["z"]]])))]) none)] (some (.call (.path ["Int", "of_big"]) [
      .bin "-" (.dot (.path ["a"]) "to_big") (.dot (.path ["b"]) "to_big")])) },
  .fn {
    name := "int_mul", params := [(.bind false "a", .ref none false (.path ["Int"])), (.bind false "b", .ref none false (.path ["Int"]))],
    ret := some (.path ["Int"]),
    body := .mk [
      .run (.ifE [
        .isP (.tup [.con ["I", "Small"] [.bind false "x"], .con ["I", "Small"] [.bind false "y"]]) (.tup [
          .un "&" (.field (.path ["a"]) "0"), .un "&" (.field (.path ["b"]) "0")]),
        .isP (.con ["Some"] [.bind false "z"]) (.dot (.path ["x"]) "checked_mul" [.un "*" (.path ["y"])])] (.does [
        .run (.ret (some (.call (.path ["Int"]) [.call (.path ["I", "Small"]) [.path ["z"]]])))]) none)] (some (.call (.path ["Int", "of_big"]) [
      .bin "*" (.dot (.path ["a"]) "to_big") (.dot (.path ["b"]) "to_big")])) },
  .fn {
    doc := ["Euclidean division (`Int.ediv`): the remainder is never negative.", "Division by zero is zero."], name := "int_div",
    params := [(.bind false "a", .ref none false (.path ["Int"])), (.bind false "b", .ref none false (.path ["Int"]))], ret := some (.path ["Int"]),
    body := .mk [
      .run (.ifE [.is (.bin "==" (.un "*" (.path ["b"])) (.int 0))] (.does [.run (.ret (some (.path ["Int", "ZERO"])))]) none),
      .run (.ifE [
        .isP (.tup [.con ["I", "Small"] [.bind false "x"], .con ["I", "Small"] [.bind false "y"]]) (.tup [
          .un "&" (.field (.path ["a"]) "0"), .un "&" (.field (.path ["b"]) "0")]),
        .isP (.con ["Some"] [.bind false "q"]) (.dot (.path ["x"]) "checked_div_euclid" [.un "*" (.path ["y"])])] (.does [
        .run (.ret (some (.call (.path ["Int"]) [.call (.path ["I", "Small"]) [.path ["q"]]])))]) none),
      .letV (.tup [.bind false "a", .bind false "b"]) (.tup [.dot (.path ["a"]) "to_big", .dot (.path ["b"]) "to_big"]),
      .letV (.tup [.bind false "q", .bind false "r"]) (.dot (.path ["a"]) "div_rem" [.un "&" (.path ["b"])])] (some (.call (.path ["Int", "of_big"]) [
      .ifE [.is (.dot (.path ["r"]) "is_negative")] (.gives (.ifE [.is (.dot (.path ["b"]) "is_positive")] (.gives (.bin "-" (.path ["q"]) (.int 1))) (some (.gives (.bin "+" (.path [
        "q"]) (.int 1)))))) (some (.gives (.path ["q"])))])) },
  .fn {
    doc := ["Euclidean remainder (`Int.emod`): in `[0, |b|)`. Modulo zero is the", "dividend."], name := "int_rem",
    params := [(.bind false "a", .ref none false (.path ["Int"])), (.bind false "b", .ref none false (.path ["Int"]))], ret := some (.path ["Int"]),
    body := .mk [
      .run (.ifE [.is (.bin "==" (.un "*" (.path ["b"])) (.int 0))] (.does [.run (.ret (some (.dot (.path ["a"]) "clone")))]) none),
      .run (.ifE [
        .isP (.tup [.con ["I", "Small"] [.bind false "x"], .con ["I", "Small"] [.bind false "y"]]) (.tup [
          .un "&" (.field (.path ["a"]) "0"), .un "&" (.field (.path ["b"]) "0")]),
        .isP (.con ["Some"] [.bind false "r"]) (.dot (.path ["x"]) "checked_rem_euclid" [.un "*" (.path ["y"])])] (.does [
        .run (.ret (some (.call (.path ["Int"]) [.call (.path ["I", "Small"]) [.path ["r"]]])))]) none),
      .letV (.tup [.bind false "a", .bind false "b"]) (.tup [.dot (.path ["a"]) "to_big", .dot (.path ["b"]) "to_big"]),
      .letV (.bind false "r") (.bin "%" (.un "&" (.path ["a"])) (.un "&" (.path ["b"])))] (some (.call (.path ["Int", "of_big"]) [
      .ifE [.is (.dot (.path ["r"]) "is_negative")] (.gives (.bin "+" (.path ["r"]) (.dot (.path ["b"]) "abs"))) (some (.gives (.path ["r"])))])) }]

/-- num.rs: characters, and an integer from a natural number. -/
def charItems : List Item := [
  .fn {
    doc := ["`Char.ofNat`: `'\\0'` unless `n` is a Unicode scalar value (not a", "surrogate, at most U+10FFFF). A `Char` is a `char`."],
    pub := true, name := "char_of_nat", params := [(.bind false "n", .ref none false (.path ["Nat"]))], ret := some (.path ["char"]),
    body := .gives (.dot (.dot (.dot (.dot (.path ["n"]) "to_u64") "and_then" [
      .fn [.bind false "v"] (.dot (.call (.path ["u32", "try_from"]) [.path ["v"]]) "ok")]) "and_then" [.path ["char", "from_u32"]]) "unwrap_or" [
      .chr 0]) },
  .impl [] [] [] (some (.app ["From"] [.path ["Nat"]])) (.path ["Int"]) [] [] [
    { name := "from", params := [(.bind false "n", .path ["Nat"])], ret := some (.path ["Int"]),
      body := .gives (.matchE (.field (.path ["n"]) "0") [
        ([.con ["N", "Small"] [.bind false "x"]], none,
          .matchE (.call (.path ["i64", "try_from"]) [.path ["x"]]) [
            ([.con ["Ok"] [.bind false "y"]], none, .call (.path ["Int"]) [.call (.path ["I", "Small"]) [.path ["y"]]]),
            ([.con ["Err"] [.wild]], none,
              .call (.path ["Int"]) [.call (.path ["I", "Big"]) [.call (.path ["Arc", "new"]) [.call (.path ["BigInt", "from"]) [.path ["x"]]]]])]),
        ([.con ["N", "Big"] [.bind false "b"]], none,
          .call (.path ["Int"]) [
            .call (.path ["I", "Big"]) [.call (.path ["Arc", "new"]) [.call (.path ["BigInt", "from"]) [.dot (.un "*" (.path ["b"])) "clone"]]]])]) }]]

def numItems : List Item := natItems ++ operators "Nat" "u64" ++ intItems ++ operators "Int" "i64" ++ charItems

/-- rt.rs -/
def rtItems : List Item := [
  .use true ["crate", "num"] ["Int", "Nat", "char_of_nat"], .use false ["std", "fmt"] [], .use false ["std", "ops", "Deref"] [], .use false ["std", "sync", "Arc"] [],
  .struct [
    "A list. A copy of it shares its elements.", "",
    "The elements are in blocks, the first element of the list last, so that one more goes in place if",
    "nothing else holds the block; `1` is how many of the block's elements this list has."] [] [] true "List" [⟨"T", []⟩] (.tuple [
    .app ["Option"] [.app ["Arc"] [.app ["Block"] [.path ["T"]]]], .path ["usize"]]),
  .struct [] [] [] false "Block" [⟨"T", []⟩] (.named [
    ⟨[], false, "items", .app ["Vec"] [.path ["T"]]⟩, ⟨[], false, "tail", .app ["List"] [.path ["T"]]⟩]),
  .fn {
    pub := true, name := "cons", generics := [⟨"T", []⟩],
    params := [(.bind false "head", .path ["T"]), (.bind true "tail", .app ["List"] [.path ["T"]])], ret := some (.app ["List"] [.path ["T"]]),
    body := .mk [
      .letV (.bind false "n") (.field (.path ["tail"]) "1"),
      .run (.ifE [
        .isP (.con ["Some"] [.bind false "block"]) (.dot (.dot (.field (.path ["tail"]) "0") "as_mut") "and_then" [.path ["Arc", "get_mut"]])] (.does [
        .run (.dot (.field (.path ["block"]) "items") "truncate" [.path ["n"]]),
        .run (.dot (.field (.path ["block"]) "items") "push" [.path ["head"]]),
        .set (.field (.path ["tail"]) "1") (.bin "+" (.path ["n"]) (.int 1)),
        .run (.ret (some (.path ["tail"])))]) none)] (some (.call (.path ["List"]) [
      .call (.path ["Some"]) [.call (.path ["Arc", "new"]) [.struct ["Block"] [("items", .vec [.path ["head"]]), ("tail", .path ["tail"])] none]],
      .int 1])) },
  .impl [] [] [⟨"T", []⟩] none (.app ["List"] [.path ["T"]]) [] [] [
    { pub := true, const := true, name := "new", params := [], ret := some (.app ["List"] [.path ["T"]]),
      body := .gives (.call (.path ["List"]) [.path ["None"], .int 0]) },
    { pub := true, name := "is_empty", self := .ref, params := [], ret := some (.path ["bool"]),
      body := .gives (.dot (.field (.path ["self"]) "0") "is_none") },
    { doc := ["The first element, of a list that is not empty."], pub := true, name := "head", self := .ref, params := [],
      ret := some (.ref none false (.path ["T"])),
      body := .gives (.un "&" (.index (.field (.dot (.path ["self"]) "block") "items") (.bin "-" (.field (.path ["self"]) "1") (.int 1)))) },
    { doc := ["What follows the first element, of a list that is not empty."], pub := true, name := "tail", self := .ownMut, params := [],
      ret := some (.app ["List"] [.path ["T"]]),
      body := .mk [
        .run (.ifE [.is (.bin ">" (.field (.path ["self"]) "1") (.int 1))] (.does [
          .setOp "-" (.field (.path ["self"]) "1") (.int 1),
          .run (.ret (some (.path ["self"])))]) none)] (some (.dot (.field (.dot (.path ["self"]) "block") "tail") "clone")) },
    { doc := ["The element that `n` others come before, of a list that has it."], pub := true, name := "nth", self := .ref,
      params := [(.bind false "n", .path ["usize"])], ret := some (.ref none false (.path ["T"])),
      body := .gives (.dot (.dot (.dot (.path ["self"]) "iter") "nth" [.path ["n"]]) "expect" [.str "a list that is long enough"]) },
    { doc := ["Whether there are `n` elements, of a list that has as many."], pub := true, name := "ends_at", self := .ref,
      params := [(.bind false "n", .path ["usize"])], ret := some (.path ["bool"]),
      body := .gives (.dot (.dot (.dot (.path ["self"]) "iter") "nth" [.path ["n"]]) "is_none") },
    { pub := true, name := "iter", self := .ref, params := [], ret := some (.app ["Iter"] [.life "_", .path ["T"]]),
      body := .gives (.struct ["Iter"] [("items", .dot (.dot (.dot (.path ["self"]) "items") "iter") "rev"), ("list", .path ["self"])] none) },
    { doc := ["Whether the list has a block that nothing else holds: freeing can move its elements out."], pub := true, name := "alone",
      self := .refMut, params := [], ret := some (.path ["bool"]),
      body := .gives (.dot (.dot (.dot (.field (.path ["self"]) "0") "as_mut") "and_then" [.path ["Arc", "get_mut"]]) "is_some") },
    { doc := [
        "For freeing: moves an element out of a block that nothing else holds. What is left is what there is still",
        "to free, and need not be the tail: elements that the list no longer showed come out too."],
      pub := true, name := "pop_alone", self := .refMut, params := [], ret := some (.app ["Option"] [.path ["T"]]),
      body := .mk [
        .letV (.bind false "block") (.ask (.dot (.dot (.field (.path ["self"]) "0") "as_mut") "and_then" [.path ["Arc", "get_mut"]])),
        .letV (.bind false "x") (.ask (.dot (.field (.path ["block"]) "items") "pop")),
        .run (.ifE [.is (.dot (.field (.path ["block"]) "items") "is_empty")] (.does [
          .letV (.bind false "tail") (.call (.path ["std", "mem", "take"]) [.un "&mut" (.field (.path ["block"]) "tail")]),
          .set (.un "*" (.path ["self"])) (.path ["tail"])]) (some (.does [
          .set (.field (.path ["self"]) "1") (.dot (.field (.path ["block"]) "items") "len")])))] (some (.call (.path ["Some"]) [.path ["x"]])) },
    { name := "block", self := .ref, params := [], ret := some (.ref none false (.app ["Block"] [.path ["T"]])),
      body := .gives (.dot (.dot (.field (.path ["self"]) "0") "as_ref") "expect" [.str "a list that is not empty"]) },
    { doc := ["This list's elements in its first block, the last one first."], name := "items", self := .ref, params := [],
      ret := some (.ref none false (.slice (.path ["T"]))),
      body := .gives (.dot (.dot (.field (.path ["self"]) "0") "as_ref") "map_or" [
        .un "&" (.arr []),
        .fn [.bind false "b"] (.un "&" (.index (.field (.path ["b"]) "items") (.range none (some (.field (.path ["self"]) "1")))))]) },
    { doc := ["The list whose elements are `items`, the last one first, and then `tail`'s."], name := "of",
      params := [(.bind false "items", .app ["Vec"] [.path ["T"]]), (.bind false "tail", .app ["List"] [.path ["T"]])],
      ret := some (.app ["List"] [.path ["T"]]),
      body := .mk [.letV (.bind false "n") (.dot (.path ["items"]) "len")] (some (.ifE [.is (.bin "==" (.path ["n"]) (.int 0))] (.gives (.path [
        "tail"])) (some (.gives (.call (.path ["List"]) [
        .call (.path ["Some"]) [.call (.path ["Arc", "new"]) [.struct ["Block"] [("items", .path ["items"]), ("tail", .path ["tail"])] none]],
        .path ["n"]]))))) }],
  .impl ["One block after another: the tail's own drop would call itself once for each."] [] [⟨"T", []⟩] (some (.path ["Drop"])) (.app ["List"] [.path ["T"]]) [] [] [
    { name := "drop", self := .refMut, params := [], ret := none,
      body := .does [
        .letV (.bind true "next") (.dot (.field (.path ["self"]) "0") "take"),
        .whileS [.isP (.con ["Some"] [.bind true "block"]) (.dot (.path ["next"]) "and_then" [.path ["Arc", "into_inner"]])] (.does [
          .set (.path ["next"]) (.dot (.field (.field (.path ["block"]) "tail") "0") "take")])] }],
  .impl [] [] [⟨"T", []⟩] (some (.path ["Clone"])) (.app ["List"] [.path ["T"]]) [] [] [
    { name := "clone", self := .ref, params := [], ret := some (.app ["List"] [.path ["T"]]),
      body := .gives (.call (.path ["List"]) [.dot (.field (.path ["self"]) "0") "clone", .field (.path ["self"]) "1"]) }],
  .impl [] [] [⟨"T", []⟩] (some (.path ["Default"])) (.app ["List"] [.path ["T"]]) [] [] [
    { name := "default", params := [], ret := some (.app ["List"] [.path ["T"]]), body := .gives (.call (.path ["List", "new"]) []) }],
  .impl [] [] [⟨"T", [.path ["PartialEq"]]⟩] (some (.path ["PartialEq"])) (.app ["List"] [.path ["T"]]) [] [] [
    { name := "eq", self := .ref, params := [(.bind false "other", .ref none false (.app ["List"] [.path ["T"]]))], ret := some (.path ["bool"]),
      body := .gives (.dot (.dot (.path ["self"]) "iter") "eq" [.dot (.path ["other"]) "iter"]) }],
  .impl [] [] [⟨"T", [.path ["Eq"]]⟩] (some (.path ["Eq"])) (.app ["List"] [.path ["T"]]) [] [] [],
  .impl [] [] [⟨"T", [.path ["fmt", "Debug"]]⟩] (some (.path ["fmt", "Debug"])) (.app ["List"] [.path ["T"]]) [] [] [
    { name := "fmt", self := .ref, params := [(.bind false "f", .ref none true (.app ["fmt", "Formatter"] [.life "_"]))],
      ret := some (.path ["fmt", "Result"]),
      body := .gives (.dot (.dot (.dot (.path ["f"]) "debug_list") "entries" [.dot (.path ["self"]) "iter"]) "finish") }],
  .struct [] [] [] true "Iter" [⟨"'a", []⟩, ⟨"T", []⟩] (.named [
    ⟨[], false, "items", .app ["std", "iter", "Rev"] [.app ["std", "slice", "Iter"] [.life "a", .path ["T"]]]⟩,
    ⟨[], false, "list", .ref (some "a") false (.app ["List"] [.path ["T"]])⟩]),
  .impl [] [] [⟨"'a", []⟩, ⟨"T", []⟩] (some (.path ["Iterator"])) (.app ["Iter"] [.life "a", .path ["T"]]) [
    ("Item", .ref (some "a") false (.path ["T"]))] [] [
    { name := "next", self := .refMut, params := [], ret := some (.app ["Option"] [.ref (some "a") false (.path ["T"])]),
      body := .does [
        .loop (.does [
          .run (.ifE [.isP (.con ["Some"] [.bind false "x"]) (.dot (.field (.path ["self"]) "items") "next")] (.does [
            .run (.ret (some (.call (.path ["Some"]) [.path ["x"]])))]) none),
          .set (.field (.path ["self"]) "list") (.un "&" (.field (.ask (.dot (.field (.field (.path ["self"]) "list") "0") "as_ref")) "tail")),
          .set (.field (.path ["self"]) "items") (.dot (.dot (.dot (.field (.path ["self"]) "list") "items") "iter") "rev")])] }],
  .impl [] [] [⟨"'a", []⟩, ⟨"T", []⟩] (some (.path ["IntoIterator"])) (.ref (some "a") false (.app ["List"] [.path ["T"]])) [
    ("Item", .ref (some "a") false (.path ["T"])), ("IntoIter", .app ["Iter"] [.life "a", .path ["T"]])] [] [
    { name := "into_iter", self := .own, params := [], ret := some (.app ["Iter"] [.life "a", .path ["T"]]),
      body := .gives (.dot (.path ["self"]) "iter") }],
  .impl [] [] [⟨"T", []⟩] (some (.app ["From"] [.app ["Vec"] [.path ["T"]]])) (.app ["List"] [.path ["T"]]) [] [] [
    { name := "from", params := [(.bind true "xs", .app ["Vec"] [.path ["T"]])], ret := some (.app ["List"] [.path ["T"]]),
      body := .mk [.run (.dot (.path ["xs"]) "reverse")] (some (.call (.path ["List", "of"]) [.path ["xs"], .call (.path ["List", "new"]) []])) }],
  .impl [] [] [⟨"T", []⟩] (some (.app ["FromIterator"] [.path ["T"]])) (.app ["List"] [.path ["T"]]) [] [] [
    { name := "from_iter", generics := [⟨"I", [.app ["IntoIterator"] [.bind "Item" (.path ["T"])]]⟩], params := [(.bind false "xs", .path ["I"])],
      ret := some (.app ["List"] [.path ["T"]]),
      body := .gives (.dot (.method (.dot (.path ["xs"]) "into_iter") "collect" [.app ["Vec"] [.path ["T"]]] []) "into") }],
  .struct ["An array. A copy of it shares its elements; a change is made in place if there is no other copy."] ["PartialEq", "Eq"] [] true "Array" [
    ⟨"T", []⟩] (.tuple [.app ["Arc"] [.app ["Vec"] [.path ["T"]]]]),
  .impl [] [] [⟨"T", []⟩] none (.app ["Array"] [.path ["T"]]) [] [] [
    { pub := true, name := "new", params := [], ret := some (.app ["Array"] [.path ["T"]]),
      body := .gives (.call (.path ["Array"]) [.call (.path ["Arc", "new"]) [.call (.path ["Vec", "new"]) []]]) },
    { pub := true, name := "size", self := .ref, params := [], ret := some (.path ["Nat"]),
      body := .gives (.call (.path ["Nat", "from_usize"]) [.dot (.field (.path ["self"]) "0") "len"]) },
    { doc := ["For freeing: the elements, if nothing else holds them."], pub := true, name := "vec_alone", self := .refMut, params := [],
      ret := some (.app ["Option"] [.ref none true (.app ["Vec"] [.path ["T"]])]),
      body := .gives (.call (.path ["Arc", "get_mut"]) [.un "&mut" (.field (.path ["self"]) "0")]) }],
  .impl [] [] [⟨"T", []⟩] (some (.path ["Clone"])) (.app ["Array"] [.path ["T"]]) [] [] [
    { name := "clone", self := .ref, params := [], ret := some (.app ["Array"] [.path ["T"]]),
      body := .gives (.call (.path ["Array"]) [.dot (.field (.path ["self"]) "0") "clone"]) }],
  .impl [] [] [⟨"T", []⟩] (some (.path ["Default"])) (.app ["Array"] [.path ["T"]]) [] [] [
    { name := "default", params := [], ret := some (.app ["Array"] [.path ["T"]]), body := .gives (.call (.path ["Array", "new"]) []) }],
  .impl [] [] [⟨"T", []⟩] (some (.path ["Deref"])) (.app ["Array"] [.path ["T"]]) [("Target", .slice (.path ["T"]))] [] [
    { name := "deref", self := .ref, params := [], ret := some (.ref none false (.slice (.path ["T"]))),
      body := .gives (.un "&" (.field (.path ["self"]) "0")) }],
  .impl [] [] [⟨"T", [.path ["fmt", "Debug"]]⟩] (some (.path ["fmt", "Debug"])) (.app ["Array"] [.path ["T"]]) [] [] [
    { name := "fmt", self := .ref, params := [(.bind false "f", .ref none true (.app ["fmt", "Formatter"] [.life "_"]))],
      ret := some (.path ["fmt", "Result"]), body := .gives (.dot (.field (.path ["self"]) "0") "fmt" [.path ["f"]]) }],
  .impl [] [] [⟨"T", []⟩] (some (.app ["From"] [.app ["Vec"] [.path ["T"]]])) (.app ["Array"] [.path ["T"]]) [] [] [
    { name := "from", params := [(.bind false "xs", .app ["Vec"] [.path ["T"]])], ret := some (.app ["Array"] [.path ["T"]]),
      body := .gives (.call (.path ["Array"]) [.call (.path ["Arc", "new"]) [.path ["xs"]]]) }],
  .struct ["A map, a balanced tree. A copy of it shares its entries."] ["Debug", "PartialEq", "Eq"] [] true "Map" [⟨"K", []⟩, ⟨"V", []⟩] (.tuple [
    .app ["Option"] [.app ["Arc"] [.app ["Node"] [.path ["K"], .path ["V"]]]]]),
  .struct [] ["Debug", "PartialEq", "Eq"] [] true "Node" [⟨"K", []⟩, ⟨"V", []⟩] (.named [
    ⟨[], true, "size", .path ["Nat"]⟩, ⟨[], true, "key", .path ["K"]⟩, ⟨[], true, "val", .path ["V"]⟩,
    ⟨[], true, "left", .app ["Map"] [.path ["K"], .path ["V"]]⟩, ⟨[], true, "right", .app ["Map"] [.path ["K"], .path ["V"]]⟩]),
  .impl [] [] [⟨"K", []⟩, ⟨"V", []⟩] none (.app ["Map"] [.path ["K"], .path ["V"]]) [] [] [
    { pub := true, const := true, name := "new", params := [], ret := some (.app ["Map"] [.path ["K"], .path ["V"]]),
      body := .gives (.call (.path ["Map"]) [.path ["None"]]) },
    { pub := true, name := "is_empty", self := .ref, params := [], ret := some (.path ["bool"]),
      body := .gives (.dot (.field (.path ["self"]) "0") "is_none") },
    { doc := ["Whether the map has a root that nothing else holds: freeing can move it out."], pub := true, name := "alone", self := .refMut,
      params := [], ret := some (.path ["bool"]),
      body := .gives (.dot (.dot (.dot (.field (.path ["self"]) "0") "as_mut") "and_then" [.path ["Arc", "get_mut"]]) "is_some") },
    { doc := ["For freeing: the root, moved out, if nothing else holds it."], pub := true, name := "into_node", self := .own, params := [],
      ret := some (.app ["Option"] [.app ["Node"] [.path ["K"], .path ["V"]]]),
      body := .gives (.call (.path ["Arc", "into_inner"]) [.ask (.field (.path ["self"]) "0")]) },
    { doc := ["The root, of a map that is not empty."], pub := true, name := "node", self := .ref, params := [],
      ret := some (.ref none false (.app ["Node"] [.path ["K"], .path ["V"]])),
      body := .gives (.dot (.dot (.field (.path ["self"]) "0") "as_ref") "expect" [.str "a map that is not empty"]) }],
  .impl [] [] [⟨"K", []⟩, ⟨"V", []⟩] (some (.path ["Clone"])) (.app ["Map"] [.path ["K"], .path ["V"]]) [] [] [
    { name := "clone", self := .ref, params := [], ret := some (.app ["Map"] [.path ["K"], .path ["V"]]),
      body := .gives (.call (.path ["Map"]) [.dot (.field (.path ["self"]) "0") "clone"]) }],
  .impl [] [] [⟨"K", []⟩, ⟨"V", []⟩] (some (.path ["Default"])) (.app ["Map"] [.path ["K"], .path ["V"]]) [] [] [
    { name := "default", params := [], ret := some (.app ["Map"] [.path ["K"], .path ["V"]]), body := .gives (.call (.path ["Map", "new"]) []) }],
  .fn {
    pub := true, name := "node", generics := [⟨"K", []⟩, ⟨"V", []⟩],
    params := [
      (.bind false "size", .path ["Nat"]), (.bind false "key", .path ["K"]), (.bind false "val", .path ["V"]),
      (.bind false "left", .app ["Map"] [.path ["K"], .path ["V"]]), (.bind false "right", .app ["Map"] [.path ["K"], .path ["V"]])],
    ret := some (.app ["Map"] [.path ["K"], .path ["V"]]),
    body := .gives (.call (.path ["Map"]) [
      .call (.path ["Some"]) [
        .call (.path ["Arc", "new"]) [
          .struct ["Node"] [
            ("size", .path ["size"]), ("key", .path ["key"]), ("val", .path ["val"]), ("left", .path ["left"]), ("right", .path ["right"])] none]]]) },
  .struct ["A set: a map's keys, in order."] ["Clone", "Debug", "PartialEq", "Eq"] [] true "Set" [⟨"K", []⟩] (.named [
    ⟨[], true, "tree", .app ["Map"] [.path ["K"], .path ["bool"]]⟩]),
  .fn {
    doc := ["Where in an array `n` is; beyond every array if it is too big for a `usize`."], pub := true, name := "index",
    params := [(.bind false "n", .ref none false (.path ["Nat"]))], ret := some (.path ["usize"]),
    body := .gives (.dot (.dot (.path ["n"]) "to_usize") "unwrap_or" [.path ["usize", "MAX"]]) },
  .fn {
    doc := ["`a < b`, by the UTF-8 bytes: the order of the characters."], pub := true, name := "str_lt",
    params := [(.bind false "a", .ref none false (.path ["str"])), (.bind false "b", .ref none false (.path ["str"]))], ret := some (.path ["bool"]),
    body := .gives (.bin "<" (.path ["a"]) (.path ["b"])) },
  .fn {
    pub := true, name := "chars", params := [(.bind false "s", .ref none false (.path ["str"]))], ret := some (.app ["List"] [.path ["char"]]),
    body := .gives (.call (.path ["List", "of"]) [.dot (.dot (.dot (.path ["s"]) "chars") "rev") "collect", .call (.path ["List", "new"]) []]) },
  .fn {
    pub := true, name := "string", params := [(.bind false "l", .ref none false (.app ["List"] [.path ["char"]]))],
    ret := some (.path ["String"]), body := .gives (.dot (.dot (.path ["l"]) "iter") "collect") },
  .fn {
    doc := ["`xs` with `x` at `i`. The array comes last, so that what is before can still read it."], pub := true, name := "set",
    generics := [⟨"T", [.path ["Clone"]]⟩],
    params := [(.bind false "i", .ref none false (.path ["Nat"])), (.bind false "x", .path ["T"]), (.bind true "xs", .app ["Array"] [.path ["T"]])],
    ret := some (.app ["Array"] [.path ["T"]]),
    body := .mk [
      .set (.index (.call (.path ["Arc", "make_mut"]) [.un "&mut" (.field (.path ["xs"]) "0")]) (.call (.path ["index"]) [.path ["i"]])) (.path ["x"])] (some (.path [
      "xs"])) },
  .fn {
    pub := true, name := "push", generics := [⟨"T", [.path ["Clone"]]⟩],
    params := [(.bind false "x", .path ["T"]), (.bind true "xs", .app ["Array"] [.path ["T"]])], ret := some (.app ["Array"] [.path ["T"]]),
    body := .mk [.run (.dot (.call (.path ["Arc", "make_mut"]) [.un "&mut" (.field (.path ["xs"]) "0")]) "push" [.path ["x"]])] (some (.path ["xs"])) },
  .fn {
    pub := true, name := "append", generics := [⟨"T", [.path ["Clone"]]⟩],
    params := [(.bind true "xs", .app ["Array"] [.path ["T"]]), (.bind false "ys", .ref none false (.app ["Array"] [.path ["T"]]))],
    ret := some (.app ["Array"] [.path ["T"]]),
    body := .mk [.run (.dot (.call (.path ["Arc", "make_mut"]) [.un "&mut" (.field (.path ["xs"]) "0")]) "extend_from_slice" [.path ["ys"]])] (some (.path [
      "xs"])) },
  .fn {
    doc := ["From `i` up to `j`, or to the end."], pub := true, name := "slice", generics := [⟨"T", [.path ["Clone"]]⟩],
    params := [
      (.bind false "xs", .ref none false (.app ["Array"] [.path ["T"]])), (.bind false "i", .ref none false (.path ["Nat"])),
      (.bind false "j", .ref none false (.path ["Nat"]))],
    ret := some (.app ["Array"] [.path ["T"]]),
    body := .mk [.letV (.bind false "end") (.dot (.call (.path ["index"]) [.path ["j"]]) "min" [.dot (.path ["xs"]) "len"])] (some (.dot (.dot (.index (.path [
      "xs"]) (.range (some (.dot (.call (.path ["index"]) [.path ["i"]]) "min" [.path ["end"]])) (some (.path ["end"])))) "to_vec") "into")) },
  .fn {
    pub := true, name := "array", generics := [⟨"T", [.path ["Clone"]]⟩],
    params := [(.bind false "l", .ref none false (.app ["List"] [.path ["T"]]))], ret := some (.app ["Array"] [.path ["T"]]),
    body := .gives (.dot (.method (.dot (.dot (.path ["l"]) "iter") "cloned") "collect" [.app ["Vec"] [.path ["T"]]] []) "into") },
  .fn {
    doc := ["The vector an array holds: no copy when nothing else holds it."], pub := true, name := "into_vec",
    generics := [⟨"T", [.path ["Clone"]]⟩], params := [(.bind false "xs", .app ["Array"] [.path ["T"]])], ret := some (.app ["Vec"] [.path ["T"]]),
    body := .gives (.dot (.call (.path ["Arc", "try_unwrap"]) [.field (.path ["xs"]) "0"]) "unwrap_or_else" [
      .fn [.bind false "v"] (.dot (.un "*" (.path ["v"])) "clone")]) },
  .fn {
    pub := true, name := "list_of", generics := [⟨"T", [.path ["Clone"]]⟩],
    params := [(.bind false "xs", .ref none false (.app ["Array"] [.path ["T"]]))], ret := some (.app ["List"] [.path ["T"]]),
    body := .gives (.dot (.dot (.path ["xs"]) "to_vec") "into") },
  .fn {
    pub := true, name := "reverse", generics := [⟨"T", [.path ["Clone"]]⟩], params := [(.bind false "l", .app ["List"] [.path ["T"]])],
    ret := some (.app ["List"] [.path ["T"]]), body := .gives (.call (.path ["reverse_onto"]) [.path ["l"], .call (.path ["List", "new"]) []]) },
  .fn {
    doc := ["`l` backwards, then `rest`."], pub := true, name := "reverse_onto", generics := [⟨"T", [.path ["Clone"]]⟩],
    params := [(.bind true "l", .app ["List"] [.path ["T"]]), (.bind false "rest", .app ["List"] [.path ["T"]])],
    ret := some (.app ["List"] [.path ["T"]]),
    body := .mk [
      .letV (.bind false "n") (.field (.path ["l"]) "1"),
      .run (.ifE [
        .is (.dot (.path ["rest"]) "is_empty"),
        .isP (.con ["Some"] [.bind false "block"]) (.dot (.dot (.field (.path ["l"]) "0") "as_mut") "and_then" [.path ["Arc", "get_mut"]]),
        .is (.dot (.field (.path ["block"]) "tail") "is_empty")] (.does [
        .run (.dot (.field (.path ["block"]) "items") "truncate" [.path ["n"]]),
        .run (.dot (.field (.path ["block"]) "items") "reverse"),
        .run (.ret (some (.path ["l"])))]) none)] (some (.dot (.dot (.path ["l"]) "iter") "fold" [
      .path ["rest"], .fn [.bind false "r", .bind false "x"] (.call (.path ["cons"]) [.dot (.path ["x"]) "clone", .path ["r"]])])) }]

/-- The files, as gen writes them. -/
def numText : String := Ast.file ["//! `Nat` and `Int`.", "//! `Leanto/Backend/Rust/RustReal.lean` proves what these functions return."] numItems
def rtText : String := Ast.file ["//! What generated Rust calls.", "//!", "//! `rsop` (Leanto/Backend/Rust/RustOps.lean) says what each function does, and is proved equal to the operation of",
  "//! Leanto/Core/Core.lean. The numbers are in num.rs."] rtItems

end Leanto.Backend.Rust
