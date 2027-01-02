import Leanto.Backend.Python.PySyntax
import Leanto.Backend.Dyn.RtTree
/-!
# The runtime of Python, as a tree, and how it is written

What generated Python calls: a function for each operation that has no operator of its own. rt.py is the text of `rtItems`: expressions as a
generated file writes them (PySyntax.lean), with the statements that only the runtime has. `RtFn.erase` is what the proofs say something of
(PyRt.lean): a function without its types.
-/
namespace Leanto.Backend.Python
open Check.Read

abbrev RtS := Dyn.Rt.Stm PyTy
structure RtFn where
  doc : List String := []
  /-- `@e`, above it -/
  with_ : List X := []
  name : String
  generics : List String := []
  params : List (String × PyTy)
  /-- `*x` -/
  rest : Option (String × PyTy) := none
  ret : PyTy
  body : List RtS
  deriving Inhabited
inductive RtItem where
  | comment (ls : List String)
  | alias (doc : List String) (name : String) (params : List String) (t : PyTy)
  /-- a class that `record` makes -/
  | record (doc : List String) (name : String) (params : List String) (base : Option String) (fields : List (String × PyTy))
  /-- any other class: its slots and methods -/
  | cls (doc : List String) (name : String) (slots : List String) (fns : List RtFn)
  | fn (f : RtFn)
  deriving Inhabited

/-! ## Writing -/

partial def rtLines : RtS → List String
  | .set x t e => [s!"{x}{match t with | some t => ": " ++ t.text | none => ""} = {X.text e}"]
  -- (of one name, `x = e` would give it all of `e`)
  | .unpack xs e => [s!"{match xs with | [] => "()" | [x] => x ++ "," | xs => ", ".intercalate xs} = {X.text e}"]
  | .push x e => [s!"{x}.append({X.text e})"]
  | .run e => [X.text e]
  | .setAt x i e => [s!"{x}[{X.text i}] = {X.text e}"]
  | .setF x f e => [s!"{x}.{f} = {X.text e}"]
  | .ret e => [s!"return {X.text e}"]
  | .raise e bare => [s!"raise {X.text e}{if bare then " from None" else ""}"]
  | .cont => ["continue"]
  | .ifS q a b => s!"if {X.text q}:" :: block a ++ if b.isEmpty then [] else "else:" :: block b
  | .whileS q b => s!"while {X.text q}:" :: block b
  | .forS x e b => s!"for {x} in {X.text e}:" :: block b
  | .tryS b cs h => "try:" :: block b ++ s!"except {match cs with | [c] => c | cs => s!"({", ".intercalate cs})"}:" :: block h
where block (b : List RtS) : List String := inner (b.flatMap rtLines)
/-- `self`: it is a method. -/
def RtFn.lines (f : RtFn) (self := false) : List String :=
  let ps := (if self then ["self"] else []) ++ f.params.map (fun (x, t) => s!"{x}: {t.text}") ++ f.rest.toList.map fun (x, t) => s!"*{x}: {t.text}"
  f.with_.map (fun e => "@" ++ X.text e) ++ s!"def {generic f.name f.generics}({", ".intercalate ps}) -> {f.ret.text}:" :: inner (docstring f.doc ++ f.body.flatMap rtLines)
def RtItem.lines : RtItem → List String
  | .comment ls => Python.comment ls
  | .alias d n ps t => Python.comment d ++ [s!"type {generic n ps} = {t.text}"]
  | .record d n ps base fs => "@record" :: s!"class {generic n ps}{match base with | some b => s!"({b})" | none => ""}:" ::
      inner (if d.isEmpty && fs.isEmpty then [] else docstring d ++ [""] ++ fs.map fun (f, t) => s!"{f}: {t.text}")
  | .cls d n ss fs => s!"class {n}:" :: inner (docstring d ++ ["", s!"__slots__ = {X.text (.tup (ss.map .str))}"] ++ fs.flatMap fun f => "" :: f.lines true)
  | .fn f => f.lines

/-! ## What the proofs say something of -/

/-- None: it has a statement that they have no word for. -/
def RtFn.erase (f : RtFn) : Option Dyn.Rt.Func := if f.with_.isEmpty then return ⟨f.name, f.params.map (·.1), f.rest.map (·.1), ← f.body.mapM Dyn.Rt.Stm.erase⟩ else none

/-! ## The file -/

def rtItems : List RtItem := [
  .alias ["A list: `None` is empty, `(head, tail)` is not."] "List" ["A"] (.union [.name "tuple" [.simple "A", .name "List" [.simple "A"]], .simple "None"]),
  .fn {
    doc := ["A class of values with fields.", "", "Type checkers refuse to change a field. Python itself does not: making a", "frozen object takes four times as long."], name := "record", with_ := [.call (.id "dataclass_transform") [.kw "frozen_default" (.id "True")]], generics := ["T"], params := [("cls", .name "type" [.simple "T"])], ret := .name "type" [.simple "T"]
    body := [
      .ret (.call (.call (.id "dataclass") [.kw "slots" (.id "True"), .kw "unsafe_hash" (.id "True")]) [.id "cls"])] },
  .record ["An optional value that is there, when the value itself can be `None`."] "Some" ["A"] none [("val", .simple "A")],
  .cls ["A place for what `bad_map` remembers, which no constructor sets."] "Checked" ["passed"] [
    {
      name := "__init__", params := [], ret := .simple "None"
      body := [
        .setF "self" "passed" (.str "")] },
    {
      doc := ["A copy, and what is read from a file, is checked again."], name := "__reduce__", with_ := [.id "override"], params := [], ret := .simple "Any"
      body := [
        .ret (.tup [.call (.id "type") [.id "self"], .call (.id "tuple") [.call (.id "map") [.obj "lambda" [("f", .call (.id "getattr") [.id "self", .mem (.id "f") "name"])], .call (.id "fields") [.call (.id "untyped") [.id "self"]]]]])] }],
  .record ["A map that is not empty, a balanced tree."] "Node" ["K", "V"] (some "Checked") [("size", .simple "int"), ("key", .simple "K"), ("val", .simple "V"), ("left", .name "Map" [.simple "K", .simple "V"]), ("right", .name "Map" [.simple "K", .simple "V"])],
  .alias ["A map: `None` is empty."] "Map" ["K", "V"] (.union [.name "Node" [.simple "K", .simple "V"], .simple "None"]),
  .record ["A set: a map's keys, in order."] "Set" ["A"] none [("tree", .name "Map" [.simple "A", .simple "bool"])],
  .fn {
    name := "nat_sub", params := [("a", .simple "int"), ("b", .simple "int")], ret := .simple "int"
    body := [
      .ret (.cond (.bin ">" (.id "a") (.id "b")) (.bin "-" (.id "a") (.id "b")) (.int 0))] },
  .fn {
    name := "nat_div", params := [("a", .simple "int"), ("b", .simple "int")], ret := .simple "int"
    body := [
      .ret (.cond (.bin "==" (.id "b") (.int 0)) (.int 0) (.bin "//" (.id "a") (.id "b")))] },
  .fn {
    name := "nat_mod", params := [("a", .simple "int"), ("b", .simple "int")], ret := .simple "int"
    body := [
      .ret (.cond (.bin "==" (.id "b") (.int 0)) (.id "a") (.bin "%" (.id "a") (.id "b")))] },
  .fn {
    doc := ["The remainder is never negative. By zero: zero. (`//` floors, which leaves a negative one when `b` is negative.)"], name := "int_div", params := [("a", .simple "int"), ("b", .simple "int")], ret := .simple "int"
    body := [
      .ifS (.bin "==" (.id "b") (.int 0)) [.ret (.int 0)] [],
      .set "q" none (.bin "//" (.id "a") (.id "b")),
      .ret (.cond (.bin ">=" (.bin "-" (.id "a") (.bin "*" (.id "b") (.id "q"))) (.int 0)) (.id "q") (.bin "+" (.id "q") (.int 1)))] },
  .fn {
    doc := ["By zero: the dividend."], name := "int_mod", params := [("a", .simple "int"), ("b", .simple "int")], ret := .simple "int"
    body := [
      .ret (.cond (.bin "==" (.id "b") (.int 0)) (.id "a") (.bin "%" (.id "a") (.call (.id "abs") [.id "b"])))] },
  .fn {
    name := "int_to_nat", params := [("a", .simple "int")], ret := .simple "int"
    body := [
      .ret (.cond (.bin ">" (.id "a") (.int 0)) (.id "a") (.int 0))] },
  .fn {
    doc := ["Python refuses numbers of more than 4,300 digits: those are halved."], name := "nat_repr", params := [("n", .simple "int")], ret := .simple "str"
    body := [
      .tryS [.ret (.call (.id "str") [.id "n"])] ["ValueError"] [.set "half" none (.bin "//" (.bin "*" (.call (.mem (.id "n") "bit_length") []) (.int 3)) (.int 20)), .unpack ["a", "b"] (.call (.id "divmod") [.id "n", .bin "**" (.int 10) (.id "half")]), .ret (.bin "+" (.call (.id "nat_repr") [.id "a"]) (.call (.mem (.call (.id "nat_repr") [.id "b"]) "rjust") [.id "half", .str "0"]))]] },
  .fn {
    doc := ["A string's characters, as numbers."], name := "chars", params := [("s", .simple "str")], ret := .name "List" [.simple "int"]
    body := [
      .set "r" (some (.name "List" [.simple "int"])) (.id "None"),
      .forS "c" (.call (.id "reversed") [.id "s"]) [.set "r" none (.tup [.call (.id "ord") [.id "c"], .id "r"])],
      .ret (.id "r")] },
  .fn {
    name := "string", params := [("l", .name "List" [.simple "int"])], ret := .simple "str"
    body := [
      .ret (.call (.mem (.str "") "join") [.call (.id "map") [.id "chr", .call (.id "array") [.id "l"]]])] },
  .fn {
    doc := ["The character 0 for what is no character: 0xD800 to 0xDFFF, and above 0x10FFFF."], name := "char_of_nat", params := [("n", .simple "int")], ret := .simple "int"
    body := [
      .ret (.cond (.bin "||" (.bin "<" (.id "n") (.int 55296)) (.bin "&&" (.bin "<" (.int 57343) (.id "n")) (.bin "<=" (.id "n") (.int 1114111)))) (.id "n") (.int 0))] },
  .fn {
    name := "arr_set", generics := ["A"], params := [("xs", .many (.simple "A")), ("i", .simple "int"), ("x", .simple "A")], ret := .many (.simple "A")
    body := [
      .set "r" none (.call (.id "list") [.id "xs"]),
      .setAt "r" (.id "i") (.id "x"),
      .ret (.call (.id "tuple") [.id "r"])] },
  .fn {
    name := "push", generics := ["A"], params := [("xs", .many (.simple "A")), ("x", .simple "A")], ret := .many (.simple "A")
    body := [
      .ret (.tup [.un "*" (.id "xs"), .id "x"])] },
  .fn {
    doc := ["A list as a tuple."], name := "array", generics := ["A"], params := [("l", .name "List" [.simple "A"])], ret := .many (.simple "A")
    body := [
      .set "r" (some (.name "list" [.simple "A"])) (.arr []),
      .whileS (.un "!" (.isNull (.id "l"))) [.push "r" (.idx (.id "l") (.int 0)), .set "l" none (.idx (.id "l") (.int 1))],
      .ret (.call (.id "tuple") [.id "r"])] },
  .fn {
    doc := ["A tuple, or anything that has elements, as a list."], name := "list_of", generics := ["A"], params := [("xs", .name "collections.abc.Iterable" [.simple "A"])], ret := .name "List" [.simple "A"]
    body := [
      .set "r" (some (.name "List" [.simple "A"])) (.id "None"),
      .forS "x" (.call (.id "reversed") [.call (.id "tuple") [.id "xs"]]) [.set "r" none (.tup [.id "x", .id "r"])],
      .ret (.id "r")] },
  .fn {
    name := "reverse", generics := ["A"], params := [("l", .name "List" [.simple "A"])], ret := .name "List" [.simple "A"]
    body := [
      .set "r" (some (.name "List" [.simple "A"])) (.id "None"),
      .whileS (.un "!" (.isNull (.id "l"))) [.set "r" none (.tup [.idx (.id "l") (.int 0), .id "r"]), .set "l" none (.idx (.id "l") (.int 1))],
      .ret (.id "r")] },
  .fn {
    doc := ["`l` backwards, then `rest`."], name := "reverse_onto", generics := ["A"], params := [("l", .name "List" [.simple "A"]), ("rest", .name "List" [.simple "A"])], ret := .name "List" [.simple "A"]
    body := [
      .whileS (.un "!" (.isNull (.id "l"))) [.set "rest" none (.tup [.idx (.id "l") (.int 0), .id "rest"]), .set "l" none (.idx (.id "l") (.int 1))],
      .ret (.id "rest")] },
  .comment ["Checks of what other code passes in: whether `x` is not what it should be."],
  .fn {
    doc := ["`x`, for a check of what a type parameter stands for."], name := "untyped", params := [("x", .simple "object")], ret := .simple "Any"
    body := [
      .ret (.id "x")] },
  .fn {
    doc := ["Half of a surrogate pair can't be encoded."], name := "bad_str", params := [("x", .simple "object")], ret := .simple "bool"
    body := [
      .ifS (.un "!" (.isA (.id "x") ["str"] none)) [.ret (.id "True")] [],
      .ifS (.call (.mem (.id "x") "isascii") []) [.ret (.id "False")] [],
      .tryS [.run (.call (.mem (.id "x") "encode") [])] ["UnicodeEncodeError"] [.ret (.id "True")],
      .ret (.id "False")] },
  .fn {
    name := "bad_char", params := [("x", .simple "object")], ret := .simple "bool"
    body := [
      .ret (.bin "||" (.bin "||" (.un "!" (.isA (.id "x") ["int"] none)) (.bin "<" (.id "x") (.int 0))) (.bin "!=" (.call (.id "char_of_nat") [.id "x"]) (.id "x")))] },
  .fn {
    name := "bad_nats", params := [("x", .simple "Any")], ret := .simple "bool"
    body := [
      .ret (.bin "||" (.call (.id "bad_types") [.id "x", .id "int"]) (.bin "&&" (.bin ">" (.call (.id "len") [.id "x"]) (.int 0)) (.bin "<" (.call (.id "min") [.id "x"]) (.int 0))))] },
  .fn {
    doc := ["Not a tuple of values of these types."], name := "bad_types", params := [("x", .simple "Any")], rest := some ("types", .simple "type"), ret := .simple "bool"
    body := [
      .ifS (.un "!" (.isA (.id "x") ["tuple"] none)) [.ret (.id "True")] [],
      .set "xs" (some (.many (.simple "Any"))) (.id "x"),
      .ret (.un "!" (.bin "<=" (.call (.id "set") [.call (.id "map") [.id "type", .id "xs"]]) (.call (.id "set") [.id "types"])))] },
  .fn {
    name := "bad_array", params := [("x", .simple "Any"), ("bad", .fn [.simple "Any"] (.simple "bool"))], ret := .simple "bool"
    body := [
      .ifS (.un "!" (.isA (.id "x") ["tuple"] none)) [.ret (.id "True")] [],
      .set "xs" (some (.many (.simple "Any"))) (.id "x"),
      .ret (.call (.id "any") [.call (.id "map") [.id "bad", .id "xs"]])] },
  .fn {
    name := "bad_list", generics := ["A"], params := [("x", .union [.name "List" [.simple "A"], .simple "None"]), ("bad", .fn [.simple "A"] (.simple "bool"))], ret := .simple "bool"
    body := [
      .whileS (.un "!" (.isNull (.id "x"))) [.ifS (.un "!" (.isA (.id "x") ["tuple"] none)) [.ret (.id "True")] [], .set "cell" (some (.many (.simple "Any"))) (.id "x"), .ifS (.bin "||" (.bin "!=" (.call (.id "len") [.id "cell"]) (.int 2)) (.call (.id "bad") [.idx (.id "cell") (.int 0)])) [.ret (.id "True")] [], .set "x" none (.idx (.id "cell") (.int 1))],
      .ret (.id "False")] },
  .fn {
    doc := ["Not a map, each node of which `bad` lets pass.", "", "A node that has passed as one of the type `type_`, with all below it, is not looked at again:", "a map that differs from another in an entry has most of its nodes. Nodes are marked at the end:", "one below may be bad."], name := "bad_map", params := [("x", .simple "Any"), ("bad", .fn [.simple "Any"] (.simple "bool")), ("type_", .simple "str")], ret := .simple "bool"
    body := [
      .set "todo" (some (.name "list" [.simple "Any"])) (.arr [.id "x"]),
      .set "new" (some (.name "list" [.name "Node" [.simple "Any", .simple "Any"]])) (.arr []),
      .whileS (.id "todo") [.set "v" none (.call (.mem (.id "todo") "pop") []), .ifS (.isNull (.id "v")) [.cont] [], .ifS (.bin "!=" (.call (.id "type") [.id "v"]) (.id "Node")) [.ret (.id "True")] [], .set "n" (some (.name "Node" [.simple "Any", .simple "Any"])) (.id "v"), .ifS (.bin "==" (.call (.id "getattr") [.id "n", .str "passed", .id "None"]) (.id "type_")) [.cont] [], .ifS (.call (.id "bad") [.id "n"]) [.ret (.id "True")] [], .push "new" (.id "n"), .push "todo" (.mem (.id "n") "left"), .push "todo" (.mem (.id "n") "right")],
      .forS "n" (.id "new") [.setF "n" "passed" (.id "type_")],
      .ret (.id "False")] },
  .fn {
    name := "refused", params := [("place", .simple "str"), ("want", .simple "str"), ("x", .simple "object")], ret := .simple "Exception"
    body := [
      .set "error" none (.cond (.call (.id "in") [.call (.id "type") [.id "x"], .id "int", .id "str"]) (.id "ValueError") (.id "TypeError")),
      .ret (.call (.id "error") [.bin "+" (.bin "+" (.bin "+" (.bin "+" (.bin "+" (.bin "+" (.id "place") (.str ": expected ")) (.id "want")) (.str ", got ")) (.mem (.call (.id "type") [.id "x"]) "__name__")) (.str ": ")) (.slice (.call (.id "ascii") [.id "x"]) (.int 0) (.int 80))])] },
  .fn {
    doc := ["An argument in the host's form (tuples for lists, the host records),", "converted by `f`, or refused where it has another form."], name := "from_host", generics := ["A"], params := [("place", .simple "str"), ("x", .simple "object"), ("f", .fn [] (.simple "A"))], ret := .simple "A"
    body := [
      .tryS [.ret (.call (.id "f") [])] ["TypeError", "AttributeError", "KeyError", "IndexError"] [.raise (.call (.id "refused") [.id "place", .str "a value of the argument's type", .id "x"]) true]] },
  .fn {
    doc := ["As `list_of`, with each element mapped by `f` (boundary conversions)."], name := "list_of_map", generics := ["A", "B"], params := [("xs", .name "collections.abc.Iterable" [.simple "A"]), ("f", .fn [.simple "A"] (.simple "B"))], ret := .name "List" [.simple "B"]
    body := [
      .set "r" (some (.name "List" [.simple "B"])) (.id "None"),
      .forS "x" (.call (.id "reversed") [.call (.id "tuple") [.id "xs"]]) [.set "r" none (.tup [.call (.id "f") [.id "x"], .id "r"])],
      .ret (.id "r")] },
  .fn {
    doc := ["A list's elements mapped by `f`, as a tuple (boundary conversions)."], name := "tuple_of_list_map", generics := ["A", "B"], params := [("xs", .name "List" [.simple "A"]), ("f", .fn [.simple "A"] (.simple "B"))], ret := .many (.simple "B")
    body := [
      .set "r" (some (.name "list" [.simple "B"])) (.arr []),
      .whileS (.un "!" (.isNull (.id "xs"))) [.push "r" (.call (.id "f") [.idx (.id "xs") (.int 0)]), .set "xs" none (.idx (.id "xs") (.int 1))],
      .ret (.call (.id "tuple") [.id "r"])] },
  .fn {
    doc := ["What a host function returned, refused where it is not of the type it should be."], name := "host_result", generics := ["A"], params := [("v", .simple "A"), ("bad", .fn [.simple "Any"] (.simple "bool")), ("want", .simple "str")], ret := .simple "A"
    body := [
      .ifS (.call (.id "bad") [.id "v"]) [.raise (.call (.id "refused") [.str "a callback's result", .id "want", .id "v"])] [],
      .ret (.id "v")] }]

/-- rt.py, as gen writes it. -/
def rtText : String := "\n".intercalate <| [
  "\"\"\"What generated Python calls.", "", "`pyop` (Leanto/Backend/Python/PyOps.lean) says what each function does, and is proved equal to",
  "the operation of Leanto/Core/Core.lean.", "\"\"\"",
  "# The checks at the end look into values of any type.", "# pyright: reportUnknownVariableType=false, reportUnknownArgumentType=false, reportUnknownLambdaType=false, reportUnknownMemberType=false",
  "# This is the text that was proved, which a linter's changes would not be.", "# ruff: noqa",
  "from __future__ import annotations", "", "import collections.abc", "from dataclasses import dataclass, fields", "from typing import Any, dataclass_transform, override"] ++
  rtItems.flatMap (fun i => ["", ""] ++ i.lines) ++ [""]

end Leanto.Backend.Python
