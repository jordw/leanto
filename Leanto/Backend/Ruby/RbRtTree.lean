import Leanto.Backend.Ruby.RbSyntax
import Leanto.Backend.Dyn.RtTree
/-!
# The runtime of Ruby, as a tree, and how it is written

What generated Ruby calls: a method for each operation that has no operator of its own, and the checks. rt.rb is the text of it: expressions as a
generated file writes them (RbSyntax.lean), with the statements that only the runtime has. `RtFn.erase` is what the proofs say something of
(RbRt.lean).
-/
namespace Leanto.Backend.Ruby
open Check.Read

/-- (Ruby has no types.) -/
abbrev RtS := Dyn.Rt.Stm Empty
structure RtFn where
  doc : List String := []
  name : String
  params : List String := []
  body : List RtS
  deriving Inhabited
/-- A class: what it is a kind of, what it includes, its readers, the fields that it is made with and its other methods. -/
structure RtClass where
  doc : List String := []
  name : String
  of : Option String := none
  includes : List String := []
  /-- `attr_accessor` -/
  accessors : List String := []
  fields : List String := []
  copies : Bool := false
  fns : List RtFn := []
  /-- `alias a b` -/
  aliases : List (String × String) := []

/-! ## Writing -/

partial def rtLines : RtS → List String
  | .set x _ e => [s!"{x} = {X.text e}"]
  -- (`x = e` is all of `e`, and not its first element)
  | .unpack xs e => [s!"{match xs with | [] => "*" | [x] => x ++ "," | xs => ", ".intercalate xs} = {X.text e}"]
  | .push x e => [s!"{x} << {X.inner e}"]
  | .run e => [X.text e]
  | .setAt x i e => [s!"{x}[{X.text i}] = {X.text e}"]
  | .setF x f e => [s!"{x}.{f} = {X.text e}"]
  | .ret e => [s!"return {X.text e}"]
  -- (`raise {…}` would give `raise` a block)
  | .raise e _ => let t := X.text e; [if t.startsWith "{" then s!"raise({t})" else s!"raise {t}"]
  | .cont => ["next"]
  | .ifS q a b => s!"if {X.text q}" :: block a ++ (if b.isEmpty then [] else "else" :: block b) ++ ["end"]
  | .whileS q b => s!"while {X.text q}" :: block b ++ ["end"]
  | .forS x e b => s!"{X.inner e}.each do |{x}|" :: block b ++ ["end"]
  | .tryS b cs h => "begin" :: block b ++ s!"rescue {", ".intercalate cs}" :: block h ++ ["end"]
where block (b : List RtS) : List String := inner (b.flatMap rtLines)
def RtFn.lines (f : RtFn) : List String :=
  comment f.doc ++ [s!"def {f.name}({", ".intercalate f.params})"] ++ inner (f.body.flatMap rtLines) ++ ["end"]
def RtClass.lines (c : RtClass) : List String :=
  let names (fs : List String) : String := ", ".intercalate (fs.map (":" ++ ·))
  comment c.doc ++ [s!"class {c.name}{match c.of with | some s => " < " ++ s | none => ""}"] ++ inner (sep ([c.includes.map (s!"include {·}")] ++
    (if c.accessors.isEmpty then [] else [[s!"attr_accessor {names c.accessors}"]]) ++
    (if c.fields.isEmpty then [] else [[s!"attr_reader {names c.fields}"], s!"def initialize({", ".intercalate c.fields})" :: inner (c.fields.map fun f => s!"@{f} = {f}") ++ ["end"]]) ++
    (if c.copies then [s!"def with({", ".intercalate (c.fields.map fun f => s!"{f}: @{f}")})" :: inner [s!"{c.name}.new({", ".intercalate c.fields})"] ++ ["end"]] else []) ++
    c.fns.map RtFn.lines ++ [c.aliases.map fun (a, b) => s!"alias {a} {b}"])) ++ ["end"]

/-! ## What the proofs say something of -/

partial def yields : RtS → Bool
  | .set _ _ e | .unpack _ e | .push _ e | .run e | .setF _ _ e | .ret e | .raise e _ => asks e
  | .setAt _ i e => asks i || asks e
  | .cont => false
  | .ifS q a b => asks q || (a ++ b).any yields
  | .whileS q b | .forS _ q b => asks q || b.any yields
  | .tryS b _ h => (b ++ h).any yields
where asks (e : X) : Bool := X.has (fun | .id "&" => true | _ => false) e
/-- (A method that yields is given a block. What an error says is left out: that `refuse` raises one is all that the proofs say of it, and a part of
what Ruby does to them.) -/
def RtFn.erase (f : RtFn) : Option Dyn.Rt.Func := do
  if f.name == "refuse" then none
  let quiet : X → X := mapX fun | .call (.id "refuse") _ => .call (.id "refuse") [] | e => e
  let rec go : Dyn.Rt.St → Dyn.Rt.St
    | .set x e => .set x (quiet e) | .unpack xs e => .unpack xs (quiet e) | .push x e => .push x (quiet e) | .run e => .run (quiet e) | .setAt x i e => .setAt x (quiet i) (quiet e)
    | .ret e => .ret (quiet e) | .raise e => .raise (quiet e) | .ifS q a b => .ifS (quiet q) (a.map go) (b.map go) | .whileS q b => .whileS (quiet q) (b.map go)
    | .forS x e b => .forS x (quiet e) (b.map go) | .tryS b c h => .tryS (b.map go) c (h.map go)
  return ⟨f.name, f.params ++ (if f.body.any yields then ["&"] else []), none, (← f.body.mapM Dyn.Rt.Stm.erase).map go⟩

/-! ## The file -/

/-- `e`, or the error that `x`, given for `place`, isn't `want`. -/
def orRefuse (q want : X) : RtS := .ret (.cond q (.id "x") (.call (.id "refuse") [.id "x", want, .id "place"]))
def isInt : X := .isA (.id "x") ["::Integer"] none
/-- `l` isn't at its end. -/
def more : X := .un "!" (.isNull (.id "l"))
def rest : RtS := .set "l" none (.mem (.id "l") "tail")
/-- `i` from the last index of `xs` down, with `b` for each. -/
def downFrom (b : List RtS) : List RtS :=
  let less : RtS := .set "i" none (.bin "-" (.id "i") (.int 1))
  [.set "i" none (.mem (.id "xs") "length"), less, .whileS (.bin ">=" (.id "i") (.int 0)) (b ++ [less])]
def join (es : List X) : X := match es with | [] => .str "" | e :: es => es.foldl (.bin "+") e

def rtClasses' : List RtClass := [
  { doc := ["A value with fields, which never change. Two are equal when their classes and fields are."], name := "Record"
    fns := [
      { name := "==", params := ["other"], body := [
          .ret (.bin "||" (.call (.id "equal?") [.id "other"]) (.bin "&&" (.call (.mem (.id "other") "instance_of?") [.mem (.id "self") "class"])
            (.bin "==" (.mem (.id "self") "to_h") (.mem (.id "other") "to_h"))))] },
      { name := "hash", body := [.ret (.mem (.arr [.mem (.id "self") "class", .mem (.id "self") "to_h"]) "hash")] },
      { name := "to_h", body := [
          .ret (.call (.mem (.id "instance_variables") "to_h") [.obj "lambda" [("v", .arr [.mem (.call (.mem (.mem (.id "v") "name") "delete_prefix") [.str "@"]) "to_sym",
            .call (.id "instance_variable_get") [.id "v"]])]])] },
      { name := "deconstruct_keys", params := ["_names"], body := [.ret (.mem (.id "self") "to_h")] },
      { name := "inspect", body := [
          .ret (join [.str "#<", .mem (.mem (.id "self") "class") "to_s", .str " ",
            .call (.mem (.call (.mem (.mem (.id "self") "to_h") "map") [.obj "lambda" [("v", join [.mem (.idx (.id "v") (.int 0)) "to_s", .str "=", .mem (.idx (.id "v") (.int 1)) "inspect"])]]) "join") [.str ", "],
            .str ">"])] }]
    aliases := [("eql?", "=="), ("to_s", "inspect")] },
  { doc := ["A list that is not empty; `nil` is the empty one."], name := "Cons", includes := ["::Enumerable"], fields := ["head", "tail"]
    fns := [
      { name := "each", body := [.set "l" none (.id "self"), .whileS more [.run (.call (.id "&") [.mem (.id "l") "head"]), rest]] },
      { name := "==", params := ["other"], body := [.ret (.bin "&&" (.isA (.id "other") ["Cons"] none) (.bin "==" (.mem (.id "self") "to_a") (.mem (.id "other") "to_a")))] },
      { name := "hash", body := [.ret (.mem (.mem (.id "self") "to_a") "hash")] },
      { name := "inspect", body := [.ret (join [.str "#<", .mem (.mem (.id "self") "class") "to_s", .str " ", .mem (.mem (.id "self") "to_a") "inspect", .str ">"])] }]
    aliases := [("eql?", "=="), ("to_s", "inspect")] },
  { doc := ["An optional value that is there, when the value itself can be `nil`."], name := "Some", of := some "Record", fields := ["val"] },
  { doc := ["A map that is not empty, a balanced tree; `nil` is the empty one. `passed` is what `map_of` remembers, which is no part of the value."]
    name := "Node", of := some "Record", accessors := ["passed"], fields := ["size", "key", "val", "left", "right"]
    fns := [
      { name := "to_h", body := [.ret (.obj "" (["size", "key", "val", "left", "right"].map fun f => (f, .id ("@" ++ f))))] },
      { name := "marshal_dump", body := [.ret (.mem (.mem (.id "self") "to_h") "values")] },
      { name := "marshal_load", params := ["values"], body := [.run (.call (.id "initialize") [.dots (.id "values")])] }] },
  { doc := ["A set: a map's keys, in order. `with` is a copy with other values for some fields."], name := "Set", of := some "Record", fields := ["tree"], copies := true }]

def rtFns : List RtFn := [
  { doc := ["Checks: each returns `x`, or raises. `place` is what `x` was given for."], name := "nat", params := ["x", "place"], body := [
      orRefuse (.bin "&&" isInt (.bin ">=" (.id "x") (.int 0))) (.str "an Integer, not negative")] },
  { name := "int", params := ["x", "place"], body := [orRefuse isInt (.str "an Integer")] },
  { name := "bool", params := ["x", "place"], body := [orRefuse (.bin "||" (.bin "==" (.id "x") (.id "true")) (.bin "==" (.id "x") (.id "false"))) (.str "true or false")] },
  { name := "is", params := ["x", "type", "place"], body := [orRefuse (.call (.mem (.id "x") "is_a?") [.id "type"]) (.mem (.id "type") "to_s")] },
  { name := "optional", params := ["x", "type", "place"], body := [
      orRefuse (.bin "||" (.isNull (.id "x")) (.call (.mem (.id "x") "is_a?") [.id "type"])) (.bin "+" (.mem (.id "type") "to_s") (.str " or nil"))] },
  { name := "one_of", params := ["x", "names", "place"], body := [
      orRefuse (.call (.mem (.id "names") "include?") [.id "x"])
        (.bin "+" (.str "one of ") (.call (.mem (.call (.mem (.id "names") "map") [.obj "lambda" [("v", .mem (.id "v") "inspect")]]) "join") [.str ", "]))] },
  { name := "unsigned", params := ["x", "bits", "place"], body := [
      orRefuse (.bin "&&" (.bin "&&" isInt (.bin ">=" (.id "x") (.int 0))) (.bin "<=" (.mem (.id "x") "bit_length") (.id "bits")))
        (join [.str "an Integer of ", .mem (.id "bits") "to_s", .str " bits, not negative"])] },
  { name := "char", params := ["x", "place"], body := [
      orRefuse (.bin "&&" (.bin "&&" isInt (.bin ">=" (.id "x") (.int 0))) (.bin "==" (.call (.id "char_of_nat") [.id "x"]) (.id "x"))) (.str "a character's number")] },
  { name := "string", params := ["x", "place"], body := [
      .ifS (.bin "&&" (.bin "&&" (.isA (.id "x") ["::String"] none)
          (.bin "||" (.bin "==" (.mem (.id "x") "encoding") (.cls "::Encoding::UTF_8")) (.bin "==" (.mem (.id "x") "encoding") (.cls "::Encoding::US_ASCII"))))
          (.mem (.id "x") "valid_encoding?")) [.ret (.id "x")] [],
      .ret (.call (.id "refuse") [.id "x", .str "a String of UTF-8", .id "place"])] },
  { doc := ["An Array of two, which the block is given."], name := "pair", params := ["x", "place"], body := [
      .ifS (.un "!" (.bin "&&" (.isA (.id "x") ["::Array"] none) (.bin "==" (.mem (.id "x") "length") (.int 2)))) [.run (.call (.id "refuse") [.id "x", .str "an Array of 2", .id "place"])] [],
      .run (.call (.id "&") [.id "x"]), .ret (.id "x")] },
  { name := "array_of", params := ["x", "place"], body := [
      .forS "each" (.call (.id "is") [.id "x", .cls "::Array", .id "place"]) [.run (.call (.id "&") [.id "each"])], .ret (.id "x")] },
  { name := "all", params := ["x", "type", "place"], body := [
      .ifS (.bin "&&" (.isA (.id "x") ["::Array"] none) (.call (.mem (.id "x") "all?") [.id "type"])) [.ret (.id "x")] [],
      .ret (.call (.id "array_of") [.id "x", .obj "lambda" [("v", .call (.id "is") [.id "v", .id "type", .id "place"])], .id "place"])] },
  { name := "nats", params := ["x", "place"], body := [
      .ifS (.bin "&&" (.bin "&&" (.isA (.id "x") ["::Array"] none) (.call (.mem (.id "x") "all?") [.cls "::Integer"]))
          (.bin "||" (.mem (.id "x") "empty?") (.bin ">=" (.mem (.id "x") "min") (.int 0)))) [.ret (.id "x")] [],
      .ret (.call (.id "array_of") [.id "x", .obj "lambda" [("v", .call (.id "nat") [.id "v", .id "place"])], .id "place"])] },
  { name := "list_of", params := ["x", "place"], body := [
      .set "l" none (.id "x"),
      .whileS more [.run (.call (.id "is") [.id "l", .cls "Rt::Cons", .id "place"]), .run (.call (.id "&") [.mem (.id "l") "head"]), rest],
      .ret (.id "x")] },
  { doc := ["A map, each node of which the block lets pass. One that has passed as `type`, with all below it, isn't looked at again: a map that differs",
      "from another in an entry has most of its nodes. (Of a frozen one nothing is remembered.) Nodes are marked at the end: one below may be refused."]
    name := "map_of", params := ["x", "type", "place"], body := [
      .set "todo" none (.arr [.id "x"]), .set "seen" none (.arr []),
      .whileS (.un "!" (.mem (.id "todo") "empty?")) [
        .set "n" none (.mem (.id "todo") "pop"),
        .ifS (.bin "||" (.isNull (.id "n")) (.bin "&&" (.isA (.id "n") ["Rt::Node"] none) (.bin "==" (.mem (.id "n") "passed") (.id "type")))) [.cont] [],
        .run (.call (.id "&") [.call (.id "is") [.id "n", .cls "Rt::Node", .id "place"]]),
        .push "seen" (.id "n"),
        .run (.call (.mem (.id "todo") "push") [.mem (.id "n") "left", .mem (.id "n") "right"])],
      .forS "v" (.id "seen") [.ifS (.un "!" (.mem (.id "v") "frozen?")) [.setF "v" "passed" (.id "type")] []],
      .ret (.id "x")] },
  { name := "refuse", params := ["x", "want", "place"], body := [
      .raise (.new "::ArgumentError" [join [.id "place", .str ": expected ", .id "want", .str ", got ", .mem (.mem (.id "x") "class") "to_s", .str ": ",
        .slice (.mem (.id "x") "inspect") (.int 0) (.int 80)]])] },
  { doc := ["An argument in the host's form (arrays for lists, the host records) converted by the block, or refused where it has another form."]
    name := "from_host", params := ["x", "place"], body := [
      .tryS [.ret (.call (.id "&") [])] ["::NoMethodError", "::TypeError"] [.ret (.call (.id "refuse") [.id "x", .str "a value of the argument's type", .id "place"])]] },
  { name := "nat_sub", params := ["a", "b"], body := [.ret (.cond (.bin ">" (.id "a") (.id "b")) (.bin "-" (.id "a") (.id "b")) (.int 0))] },
  { name := "nat_div", params := ["a", "b"], body := [.ret (.cond (.mem (.id "b") "zero?") (.int 0) (.bin "/" (.id "a") (.id "b")))] },
  { name := "nat_mod", params := ["a", "b"], body := [.ret (.cond (.mem (.id "b") "zero?") (.id "a") (.bin "%" (.id "a") (.id "b")))] },
  { doc := ["The remainder is never negative. By zero: zero. (`div` floors, which leaves a negative one when `b` is negative.)"], name := "int_div", params := ["a", "b"], body := [
      .ifS (.mem (.id "b") "zero?") [.ret (.int 0)] [],
      .set "q" none (.call (.mem (.id "a") "div") [.id "b"]),
      .ret (.cond (.bin ">=" (.bin "-" (.id "a") (.bin "*" (.id "b") (.id "q"))) (.int 0)) (.id "q") (.bin "+" (.id "q") (.int 1)))] },
  { doc := ["By zero: the dividend."], name := "int_mod", params := ["a", "b"], body := [
      .ifS (.mem (.id "b") "zero?") [.ret (.id "a")] [], .ret (.bin "%" (.id "a") (.mem (.id "b") "abs"))] },
  { name := "int_to_nat", params := ["a"], body := [.ret (.cond (.mem (.id "a") "negative?") (.int 0) (.id "a"))] },
  { doc := ["A string's characters, as numbers."], name := "chars", params := ["s"], body := [.ret (.call (.id "list") [.mem (.id "s") "codepoints"])] },
  { name := "str", params := ["l"], body := [.ret (.call (.mem (.call (.id "array") [.id "l"]) "pack") [.str "U*"])] },
  { doc := ["The character 0 for what is no character: 0xD800 to 0xDFFF, and above 0x10FFFF."], name := "char_of_nat", params := ["n"], body := [
      .ret (.cond (.bin "||" (.bin "<" (.id "n") (.int 0xD800)) (.bin "&&" (.bin ">" (.id "n") (.int 0xDFFF)) (.bin "<=" (.id "n") (.int 0x10FFFF)))) (.id "n") (.int 0))] },
  { name := "arr_set", params := ["xs", "i", "x"], body := [.set "r" none (.mem (.id "xs") "dup"), .setAt "r" (.id "i") (.id "x"), .ret (.id "r")] },
  { doc := ["`xs` from `a` up to `b`, as far as it goes."], name := "arr_slice", params := ["xs", "a", "b"], body := [
      .ifS (.bin ">" (.id "b") (.mem (.id "xs") "length")) [.set "b" none (.mem (.id "xs") "length")] [],
      .ret (.cond (.bin ">=" (.id "a") (.id "b")) (.arr []) (.slice (.id "xs") (.id "a") (.bin "-" (.id "b") (.id "a"))))] },
  { doc := ["A list as an array."], name := "array", params := ["l"], body := [.set "r" none (.arr []), .whileS more [.push "r" (.mem (.id "l") "head"), rest], .ret (.id "r")] },
  { doc := ["An array as a list, with each element mapped (boundary conversions)."], name := "list_map", params := ["xs"], body :=
      .set "r" none (.id "nil") :: downFrom [.set "r" none (.new "Rt::Cons" [.call (.id "&") [.idx (.id "xs") (.id "i")], .id "r"])] ++ [.ret (.id "r")] },
  { doc := ["A list as an array, with each element mapped (boundary conversions)."], name := "array_map", params := ["l"], body := [
      .set "r" none (.arr []), .whileS more [.push "r" (.call (.id "&") [.mem (.id "l") "head"]), rest], .ret (.id "r")] },
  { doc := ["An array as a list."], name := "list", params := ["xs"], body :=
      .set "r" none (.id "nil") :: downFrom [.set "r" none (.new "Rt::Cons" [.idx (.id "xs") (.id "i"), .id "r"])] ++ [.ret (.id "r")] },
  { name := "reverse", params := ["l"], body := [.ret (.call (.id "reverse_onto") [.id "l", .id "nil"])] },
  { doc := ["`l` backwards, then `rest`."], name := "reverse_onto", params := ["l", "rest"], body := [
      .whileS more [.set "rest" none (.new "Rt::Cons" [.mem (.id "l") "head", .id "rest"]), rest], .ret (.id "rest")] }]

/-- rt.rb, as gen writes it. -/
def rtText : String := "\n".intercalate (["# frozen_string_literal: true", "", "# What generated Ruby calls. `rbop` (Leanto/Backend/Ruby/RbOps.lean) says what each function",
  "# does, and is proved equal to the operation of Leanto/Core/Core.lean.", "module Leanto", "  module Rt"] ++
  inner (inner (sep (rtClasses'.map RtClass.lines ++ ["class << self" :: inner (sep (rtFns.map RtFn.lines)) ++ ["end"]]))) ++ ["  end", "end", ""])

end Leanto.Backend.Ruby
