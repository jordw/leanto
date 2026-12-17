import Lean
import Leanto.IR
import Leanto.ContractData

/-!
# Helpers every backend shares

Names (`sanitize`, `declIdent`, `snake`, …) and the codec helpers (`codable`,
`params`, `fieldTys`) that more than one backend uses. They were in the
TypeScript, TSCodec and Ruby backends, so the others imported those; here
each backend imports only this file and builds on its own.
-/

namespace Leanto.Backend.Common

open Lean (Name)
open Leanto.IR

/-! ## Consuming entry points -/

/-- A consuming entry point's (Leanto/Own.lean, `consumeWrapper`: its body
returns `consume_ret`) Lean name and what it consumes, from its doc (`Lean:
`step`, consuming `s`: …`): `(step, ", consuming `s`: …")`. -/
def consumeDoc? (f : FnDecl) : Option (String × String) := do
  let d ← f.doc
  let some (.return_ (.prim .consume_ret _)) := f.body.getLast? | none
  let rest ← (d.dropPrefix? "Lean: `").map (·.toString)
  match rest.splitOn "`" with
  | l :: ms => some (l, "`".intercalate ms)
  | [] => none


/-! ## The contract block (proposals/rpc-interface.md, "Contracted exports")

One renderer, for every language: a backend supplies only its comment syntax
(`contractLines f` is the lines of the block, without comment markers, empty
when `gen` was not given `--proofs`). Nothing here is language specific: the
text names the languages whose entry points run a check. -/

/-- The block's first line. `contractBlocks` finds blocks by it. -/
def contractHeader : String := "Contract:"

/-- The line that ends a block. -/
def contractEnd : String := "translation: "

/-- Every language `leanto gen` writes. -/
def allLangs : List String := ["ts", "rb", "py", "java", "go", "rs"]

/-- The languages whose public entry point range-checks a `Nat53`/`Int53`
argument: TypeScript and Ruby (`rt.ckN53`, `n53!`; only for a parameter the
body uses), Python, Java and Go. Rust's entry point has no checks (its types
carry the argument: an `i64` is not range-checked). The list is pinned to
the generated code by tests/contract/drift.py. -/
def n53CheckLangs (usedInBody : Bool) : List String :=
  if usedInBody then ["ts", "rb", "py", "java", "go"] else ["py", "java", "go"]

/-- At most this many spec lines, then "and N more (`leanto contract`)". -/
def contractCap : Nat := 5

open Leanto.Contract in
/-- One spec or exploration line of the block. -/
def specLine (c : FnContract) (s : SpecRef) : String :=
  let axs := if s.axioms.isEmpty then "" else s!"; axioms: {", ".intercalate s.axioms.toList}"
  let kits := String.join (s.kits.toList.map fun k =>
    s!"; kit {k.kit}, which excludes {if k.excludes.isEmpty then "nothing declared" else ", ".intercalate k.excludes.toList}" ++
      (if k.undetermined.isEmpty then "" else s!" (not determined: {", ".intercalate k.undetermined.toList})"))
  let unres := if s.unresolved.isEmpty then "" else s!" (unresolved: {"; ".intercalate s.unresolved.toList})"
  match s.position with
  | .assumes => s!"assumes `{c.fn}`: only in the hypotheses of {s.name} ({s.file}{match s.via with | some v => s!"; through {v}" | none => ""})"
  | .result =>
    let via := match s.via with | some v => s!"; through {v}" | none => ""
    s!"{s.status.label}{unres}: {s.name} ({s.file}{via}{kits}{axs})"

open Leanto.Contract in
def exploredLine (e : ExploredRef) : String :=
  let bs := ", ".intercalate (e.bounds.toList.map fun (k, v) => s!"{k} {v}")
  let bs := if bs.isEmpty then "default bounds" else bs
  s!"{Status.exploredWithinBounds.label}: {e.model} {e.property} ({bs}; {e.states} states, {if e.complete then "every reachable state" else "search cut short"})"

open Leanto.Contract in
/-- The block for a function, one string per line, each starting with two
spaces except the header; `[]` when there is no contract. -/
def contractLinesOf (c : FnContract) (cap : Bool := true)
    (translation : String := translation ++ "; the proofs are about the Lean definition") : List String := Id.run do
  let mut out := [contractHeader]
  if c.checked.isEmpty then
    out := out ++ ["  checked at the call: argument types only"]
  else
    for a in c.checked do
      let ls := a.langs.toList
      let no := allLangs.filter (!ls.contains ·)
      let tail := if no.isEmpty then "" else s!"; not in {", ".intercalate no}"
      out := out ++ [s!"  checked at the call: `{a.param}` is {a.what} (in {", ".intercalate ls}{tail})"]
  unless c.notChecked.isEmpty do
    out := out ++ [s!"  not checked at the call (Lean's signature requires it): {"; ".intercalate (c.notChecked.toList.map (s!"`{·}`"))}"]
  unless c.refinedTypes.isEmpty do
    out := out ++ [s!"  refined argument types (checked by the JSON decoders; a value the host builds itself may not be): {"; ".intercalate c.refinedTypes.toList}"]
  -- the constraining specs and explorations, strongest first, then the
  -- specs that only assume the function
  let constrain := (c.specs.filter (·.position == .result)).map fun s => (s.status.rank, s.name, specLine c s)
  let explored := c.explored.map fun e => (Status.exploredWithinBounds.rank, s!"{e.model}.{e.property}", exploredLine e)
  let sorted := (constrain ++ explored).qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 < b.2.1)
  let assumes := (c.specs.filter (·.position == .assumes)).map fun s => specLine c s
  let lines := sorted.map (·.2.2) ++ assumes
  if lines.isEmpty then
    out := out ++ ["  specs: none"]
  else
    out := out ++ (lines.toList.take (if cap then contractCap else lines.size)).map ("  " ++ ·)
    if cap && lines.size > contractCap then
      -- strongest first, so the hidden lines are the weakest: say what they are
      let rank (r : Nat) : String :=
        match [Status.proved, .provedUnderAssumptions, .exploredWithinBounds, .testedOnly].find? (·.rank == r) with
        | some s => s.label | none => "other"
      let hidden := (sorted.map (rank ·.1)).toList ++ assumes.toList.map (fun _ => "assumes")
      let hidden := hidden.drop contractCap
      let kinds := hidden.eraseDups.map fun k => s!"{(hidden.filter (· == k)).length} {k}"
      out := out ++ [s!"  and {lines.size - contractCap} more: {", ".intercalate kinds} (`leanto contract`)"]
  out := out ++ [s!"  {contractEnd}{translation}"]
  -- each line becomes one comment line: a line break inside one (a long type,
  -- wrapped by Lean's printer) would end the comment in `///`, `//` and `#`
  return out.map fun l => (l.replace "\r" " ").replace "\n" " "

/-- The lines of `f`'s contract block (public functions only). -/
def contractLines (f : FnDecl) : List String :=
  match f.contract with
  | some c => if f.exported then contractLinesOf c else []
  | none => []

/-- The translation label of `f` (`gen --validate`, Leanto/Validate.lean): one
doc line, before the contract block. Empty without `--validate`. -/
def validationLines (f : FnDecl) : List String :=
  match f.validated with
  | some l => [l]
  | none => []

/-- The doc lines a backend prints for `f` beyond its Lean docstring: the
translation label, then the contract block. -/
def docLines (f : FnDecl) : List String :=
  validationLines f ++ contractLines f

/-- The contract blocks of a generated file's text: each a list of lines
with the comment syntax (`///`, `//`, `#`, `*`, `/**`, quotes) and
indentation stripped, from `Contract:` to the translation line. What
`gen --check` compares. -/
def contractBlocks (text : String) : List (List String) := Id.run do
  let strip (l : String) : String :=
    let l := l.trimAscii.toString
    let l := (l.dropWhile fun c => c == '/' || c == '*' || c == '#' || c == ' ' || c == '\t' || c == '"').toString
    l.trimAsciiEnd.toString
  let mut blocks : Array (List String) := #[]
  let mut cur : Option (Array String) := none
  for raw in text.splitOn "\n" do
    let l := strip raw
    match cur with
    | none => if l == contractHeader then cur := some #[l]
    | some acc =>
      let acc := acc.push l
      if (l.dropWhile (· == ' ')).toString.startsWith contractEnd then
        blocks := blocks.push acc.toList; cur := none
      else cur := some acc
  return blocks.toList

/-! ## Names (were in the TypeScript backend) -/

def sanitize (s : String) : String :=
  String.ofList (s.toList.map fun c => if c.isAlphanum || c == '_' then c else '_')

/-- `A.B.C`, `A.B`, `A`: the namespaces a module's names may be relative to,
longest first. -/
def modPrefixes : Name → List Name
  | .anonymous => []
  | p@(.str q _) => p :: modPrefixes q
  | p@(.num q _) => p :: modPrefixes q

/-- Globals the generated code and its codecs use (`String(n)`, `BigInt(…)`,
`Math.max`, `ReadonlyArray<…>`) or a host is likely to: a declaration of
that name would shadow them in its module (TS audit #8), so it gets a `_`. -/
def jsGlobals : List String := [
  "Array", "ReadonlyArray", "BigInt", "Boolean", "Error", "Infinity", "JSON", "Map", "ReadonlyMap", "Math",
  "NaN", "Number", "Object", "Promise", "RangeError", "Reflect", "Set", "ReadonlySet", "String", "Symbol",
  "TypeError", "WeakMap", "WeakRef", "globalThis", "console", "performance", "rt"]

/-- TS identifier of a declaration of module `mod`: the name relative to the
module's namespace, components joined by `_` (`Fixtures.Spike.PosNat.one` →
`PosNat_one`). -/
partial def declIdent (mod n : Name) : String :=
  -- a compiler specialisation `f._at_.g.spec_N`: name it after `g` and `f`
  -- (`List.forIn'.loop._at_.M.Cluster.init.spec_1` → `Cluster_init_forInLoop`)
  let cs := n.components
  match cs.findIdx? (· == `_at_) with
  | some i =>
    -- without a private prefix (`_private.Init.Data.Array.Basic.0.Array.forIn'Unsafe.loop`)
    let fn := (cs.take i).foldl (· ++ ·) .anonymous
    let fn := (Lean.privateToUserName? fn).getD fn
    let f := fn.components.drop 1 |>.map fun c => String.ofList (c.toString.toList.filter Char.isAlphanum)
    let f := match f with
      | [] => "spec"
      | c :: rest => c ++ String.join (rest.map String.capitalize)
    let g := ((cs.drop (i + 1)).dropLast).foldl (· ++ ·) .anonymous
    s!"{declIdent mod g}_{f}"
  | none =>
  -- relative to the longest of the module's enclosing namespaces that holds
  -- `n` (`Billing.simulate` in module `Billing.Sim` is `simulate`)
  let rel := match (modPrefixes mod).find? (fun p => p.isPrefixOf n && n != p) with
    | some p => n.replacePrefix p .anonymous
    | none => n
  -- a copy at nullable type arguments, `f._boxed.OptionNat` → `f_at_OptionNat`
  let parts := rel.components.map fun c => if c == `_boxed then "at" else sanitize c.toString
  let s := "_".intercalate parts
  if Leanto.IR.reserved.contains s || jsGlobals.contains s then s ++ "_" else s

def typeVar (n : String) : String := n.capitalize

/-- The property of a field: `tag` is the discriminant of tagged unions, so a
field of that name is `tag_` (in every structure and union, so that a field
access needs no type). -/
def fieldId (f : String) : String := if f == "tag" then "tag_" else f

/-- The identifier of each type: `declIdent`, numbered within its module
where two collide (`P₁` and `P₂` are both `P_`: `P_`, `P_2`), as functions
are (TS audit #11). -/
def typeIdents (mods : Array Module) : Std.HashMap Name String := Id.run do
  let mut out := {}
  for m in mods do
    out := out.insertMany (IR.declIdents (declIdent m.name) id (m.types.map (·.name))).toList
  return out

/-! ## Codecs (were in TSCodec) -/

/-- Whether values of `t` have a JSON encoding (given the codable types). -/
def codable (ok : Name → Bool) : Ty → Bool := Ty.codable ok

def params : TypeDecl → List String
  | .struct _ ps _ | .union _ ps _ => ps
  | .enum .. => []

def fieldTys : TypeDecl → List Ty
  | .struct _ _ fs => fs.map (·.ty)
  | .union _ _ cs => cs.flatMap (·.fields.map (·.ty))
  | .enum .. => []

/-! ## Workflow trace recorders (docs/workflows.md, proposals/recorders.md) -/

/-- The workflows of `m` a trace recorder is generated for: `@[leanto]`
definitions of type `Leanto.Workflow I S R P A` (with the five types in
that order), exported, without parameters, whose types all have codecs
(`ok`, the codable types, which include `Leanto.Step`). Every backend
generates a recorder for these and for no other definition. -/
def workflows (m : Module) (ok : Name → Bool) : List (FnDecl × List Ty) :=
  m.fns.filterMap fun f =>
    match f.ret with
    | .named `Leanto.Workflow args =>
      if args.length == 5 && f.exported && f.params.isEmpty && f.typeParams.isEmpty &&
          args.all (codable ok) && ok `Leanto.Step then some (f, args) else none
    | _ => none

/-! ## Primitive result types (Go and Rust share one table) -/

/-- `sint<bits>_<name>` → the bit width and the name after `sint<bits>_`
(the signed fixed-width primitives). -/
def sintOp? : IR.Prim → Option (Nat × String)
  | .sint bits n => some (bits, n)
  | _ => none

/-- `uint<bits>_<name>` → the bit width and the name after `uint<bits>_`,
what the Go and Rust backends parse before classifying a `uint*` primitive.
(Each backend also keeps a copy where it needs one for other things; this is
only the one the result-type table needs.) -/
def uintOp? : IR.Prim → Option (Nat × String)
  | .uint bits n => some (bits, n)
  | _ => none

/-- A signed fixed-width primitive's `(bits, name)`: `sint<bits>_<op>`, the
inter-width `sint<s>_to_sint<t>` (name `to_sint<t>`), and the reinterpret
`uint<bits>_to_sint<bits>` (name `of_uint`). -/
def sintOpAny? (op : IR.Prim) : Option (Nat × String) :=
  match sintOp? op with
  | some (b, n) => some (b, n)
  | none =>
    match op.name.splitOn "_to_sint" with
    | [pre, _] => (Prim.ofString? pre >>= uintOp?).map fun (b, _) => (b, "of_uint")
    | _ => none

/-- The result type of a primitive that is constant: it does not depend on
its arguments' types (every `nat_add · _` is a `Nat`; `string_split_on` a
`List String`; `uint8_add` a `UInt8`; …). This is the one table the Go
(`synthPrim`) and Rust (`primTy`) backends consult, so the two hand-written
primitive-result tables cannot drift apart: a new primitive with a constant
result type is added here, once, not to one backend and not the other.

The set is the union of the two backends' constant cases, which agree on
every primitive the conformance suite covers. `go_is_error` is Go-only but
harmless here (Rust never emits it); the `uint*` primitives are constant
given the op name, so they are included too. Arg-dependent primitives
(`list_foldl`, `prod_fst`, `map_get`, `panic`, …) stay in each backend,
whose arg-typing monads differ. -/
def constPrimTy (op : IR.Prim) : Option Ty :=
  if let some (bits, name) := uintOp? op then
    if name == "to_nat" then some .nat
    else if name == "to_sint" || name.startsWith "to_sint" then
      -- `uint<bits>_to_sint<bits2>`: reinterpret the unsigned bits as signed
      (name.drop 7).toNat?.map fun b => .sint b
    else if ["eq", "lt", "le"].contains name then some .bool
    else some (.uint bits)
  else if let some (bits, name) := sintOp? op then
    if name == "to_nat" then some .nat
    else if name == "to_int" then some .int
    else if name == "to_uint" then some (.uint bits)
    else if name == "to_sint" || name.startsWith "to_sint" then
      -- `sint<bits>_to_sint<bits2>`: truncate/widen to the target width
      (name.drop 7).toNat?.map fun b => .sint b
    else if ["eq", "lt", "le"].contains name then some .bool
    else some (.sint bits)
  else
  match op with
  | .nat_eq | .nat_lt | .nat_le | .int_eq | .int_lt | .int_le | .string_eq
  | .bool_eq | .enum_eq | .bool_and | .bool_or | .bool_not | .list_any
  | .list_all | .list_contains | .list_is_empty | .list_done | .list_elem
  | .array_any | .array_all | .map_contains | .map_is_empty | .map_all | .map_any
  | (IR.Prim.tmap .contains) | (IR.Prim.tmap .is_empty) | (IR.Prim.tmap .all) | (IR.Prim.tmap .any) | (IR.Prim.tmap .set_all) | (IR.Prim.tmap .set_any)
  | .set_all | .set_any | .set_eq | .option_is_some | .option_is_none
  | .char_eq | .char_lt | .char_le | .string_lt | .string_contains
  | .string_is_valid | .n53_eq | .n53_lt | .n53_le | .i53_eq | .i53_lt
  | .i53_le | .index_lt | .go_is_error => some .bool
  | .char_of_nat | .string_get => some .char
  | .char_to_nat | .string_utf8_size | .string_prev | .string_length
  | .list_length | .array_size | .map_size | (IR.Prim.tmap .size) | .int_to_nat | .int_nat_abs
  | .n53_to_nat | .nat_pow | .nat_land | .nat_lor | .nat_xor
  | .nat_add | .nat_sub | .nat_mul | .nat_div | .nat_mod | .nat_shr
  | .nat_shl | .nat_max | .nat_min => some .nat
  | .int_add | .int_sub | .int_mul | .int_div | .int_mod | .int_neg
  | .int_of_nat | .i53_to_int => some .int
  | (IR.Prim.float .add) | (IR.Prim.float .sub) | (IR.Prim.float .mul) | (IR.Prim.float .div) | (IR.Prim.float .neg)
  | (IR.Prim.float .floor) | (IR.Prim.float .ceil) | (IR.Prim.float .round) | (IR.Prim.float .abs) | (IR.Prim.float .min)
  | (IR.Prim.float .max) | (IR.Prim.float .sqrt) | (IR.Prim.float .pow) | (IR.Prim.float .of_bits)
  | (IR.Prim.float .of_nat) | (IR.Prim.float .of_int) | (IR.Prim.float .of_scientific)
  | (IR.Prim.float .from_uint8) | (IR.Prim.float .from_uint16) | (IR.Prim.float .from_uint32) | (IR.Prim.float .from_uint64)
  | (IR.Prim.float .from_int8) | (IR.Prim.float .from_int16) | (IR.Prim.float .from_int32) | (IR.Prim.float .from_int64) => some .float
  | (IR.Prim.float .eq) | (IR.Prim.float .lt) | (IR.Prim.float .le) | (IR.Prim.float .is_nan) | (IR.Prim.float .is_inf)
  | (IR.Prim.float .is_finite) => some .bool
  | (IR.Prim.float .to_string) => some .string
  | (IR.Prim.float .to_uint8) => some (.uint 8)
  | (IR.Prim.float .to_uint16) => some (.uint 16)
  | (IR.Prim.float .to_uint32) => some (.uint 32)
  | (IR.Prim.float .to_uint64) => some (.uint 64)
  | (IR.Prim.float .to_int8) => some (.sint 8)
  | (IR.Prim.float .to_int16) => some (.sint 16)
  | (IR.Prim.float .to_int32) => some (.sint 32)
  | (IR.Prim.float .to_int64) => some (.sint 64)
  | (IR.Prim.float .to_bits) => some (.uint 64)
  | .char_val => some (.uint 32)
  | .string_to_list => some (.list .char)
  | .string_to_utf8 => some (.array (.uint 8))
  | .string_of_list | .string_push | .string_singleton | .string_append
  | .nat_repr | .int_repr | .string_intercalate | .string_extract
  | .string_replace | .strbuf_str => some .string
  | .strbuf_of | .strbuf_push | .strbuf_append => some .strBuf
  | .string_split_on => some (.list .string)
  | .list_range => some (.list .nat)
  | .string_find | .string_rev_find | .string_find_str => some (.option .nat)
  | .index_zero | .index_add => some .index
  | .n53_lit | .n53_of_nat | .n53_add | .n53_sub | .n53_mul | .n53_div
  | .n53_mod | .n53_min | .n53_max | .i53_to_n53 => some (.bounded false)
  | .i53_lit | .i53_of_int | .i53_of_nat | .i53_add | .i53_sub | .i53_mul
  | .i53_div | .i53_mod | .i53_min | .i53_max | .i53_neg | .n53_to_i53 =>
    some (.bounded true)
  | _ => none

/-! ## Argument-dependent primitive result rules (Go and Rust share one table)

The constant-result primitives above depend on nothing but the op name. The
rest take their result type from their arguments' types (`list_foldl`'s
accumulator, `prod_fst`'s first component, `map_get`'s value, `&keep`'s
subject, …). `primRule` is the same one table the Go (`synthPrim`) and Rust
(`primTy`) backends consult for those too, so the two hand-written
primitive-result tables cannot drift apart. Both backends interpret a rule
with the same `primRuleTy`, feeding it their own argument typing (Go is pure
`Option Ty`; Rust types every argument up front in its `PM` monad and looks
each up by position). The classification of every argument-dependent op is
shared; only a backend's terminal fallback (Go `_ => none`, Rust `_, _ =>
t0` for the ops this table does not classify) stays per-backend. -/

/-- How an argument-dependent primitive's result type follows from its
arguments. `i`/`j` are argument positions, shared by both backends; a
missing argument yields `none`, which a backend may recover with a fallback
of its own. `elemOf`, `fnRetOf` and `optInner` below are shared projections
on a `Ty` (a list's/array's element, a function's return, an option's inner). -/
inductive PrimRule where
  /-- The type of argument `i`. -/
  | arg (of : Nat)
  /-- The type of argument `i`, or of argument `j` when the `i` one is not
  told (`list_append`, `list_append_owned`, `list_filter`, `array_filter`,
  `list_take`, `list_dropn`: the tail is an empty, untyped literal). -/
  | argOrArg (i j : Nat)
  /-- The type of argument `i`, or `list (arg j)` when the `i` one is not told
  (`list_cons`: a `[]` tail is untyped). -/
  | cons (i j : Nat)
  /-- The type of argument `i`, or the inner of an `option (arg j)` when the
  `i` one is not told (`option_get_d`). -/
  | argOrOptInner (i j : Nat)
  /-- The element type of argument `i`, or the type of argument `j` when it is
  not told (`list_head_d`: a `[]` is untyped). -/
  | elemOrArg (i j : Nat)
  /-- The type of argument `i`, or the return of argument `j` when it is not
  told (`list_foldl`, `list_foldr`, `array_foldl`). -/
  | argOrFnRet (i j : Nat)
  /-- The element type of argument `i` (a list or array). -/
  | elem (of : Nat)
  /-- `option (elem i)` (`list_head`, `list_last`, `list_find`). -/
  | optElem (of : Nat)
  /-- The return type of argument `i` (a function). -/
  | fnRet (of : Nat)
  /-- `option (fnRet i)` (`option_map`). -/
  | optFnRet (of : Nat)
  /-- `list (fnRet i)` (`list_map`, `list_zip_with`, `list_map_idx`). -/
  | listFnRet (of : Nat)
  /-- `list (optInner (fnRet i))` (`list_filter_map`). -/
  | listOptFnRet (of : Nat)
  /-- `option` of argument `i` (`option_some`). -/
  | optArg (of : Nat)
  /-- `list` of argument `i` (`list_replicate`). -/
  | listArg (of : Nat)
  /-- The inner type of an `option` argument (`&try`). -/
  | optInner (of : Nat)
  /-- `prod (arg i) (arg j)` (`prod_mk`). -/
  | prod (i j : Nat)
  /-- The first component of a `prod` argument (`prod_fst`). -/
  | fst (of : Nat)
  /-- The second component of a `prod` argument (`prod_snd`). -/
  | snd (of : Nat)
  /-- `list (prod (elem i) (elem j))` (`list_zip`). -/
  | listProd (i j : Nat)
  /-- `list (prod (elem i) nat)` (`list_zip_idx`). -/
  | listProdNatElem (of : Nat)
  /-- `prod (arg i) (arg i)` (`list_partition`). -/
  | prodArg (of : Nat)
  /-- A `map`: from a `prod (elem i)`, the `map k v` it pairs into (`map_of_list`). -/
  | mapFromElem (of : Nat)
  /-- A `map`: `map (elem i) unit` (`set_of_list`). -/
  | mapUnitElem (of : Nat)
  /-- A `map`'s key type as a list: `list k` of a `map (arg i)` (`map_keys`). -/
  | listMapKey (of : Nat)
  /-- A `map`'s pairs as a list: `list (prod k v)` of a `map (arg i)` (`map_to_list`). -/
  | listMapPairs (of : Nat)
  /-- A `map`'s value type as a list: `list v` of a `map (arg i)` (`map_values`). -/
  | listMapValue (of : Nat)
  /-- A `tmap` (ordered map) from a `prod (elem i)`: `tmap k v` (`tmap_of_list`). -/
  | tmapFromElem (of : Nat)
  /-- A `tmap` (ordered set) from `elem i`: `tmap (elem i) unit` (`tmap_set_of_list`). -/
  | tmapUnitElem (of : Nat)
  /-- `option` of a map's (or ordered map's) key type (`tmap_min_key`). -/
  | optMapKey (of : Nat)
  /-- `option` of a `map (arg i)`'s value type (`map_get`). -/
  | optMapValue (of : Nat)
  /-- A `map (arg i)`'s value type (`map_get_present`, `map_get_d`). -/
  | mapValue (of : Nat)
  /-- The inner of an `option` or `except` argument (Go's `go_value`). -/
  | optOrExceptInner (of : Nat)
  /-- The error type of an `except` argument (Go's `go_err`). -/
  | exceptErr (of : Nat)
  /-- Always `none` (`list_nil`, `array_empty`, `map_empty`, …). -/
  | none
  deriving Inhabited, BEq, Repr

/-- The element of a list or array argument. -/
def elemOf : Option Ty → Option Ty
  | some (.list t) | some (.array t) => some t
  | _ => none

/-- The return type of a function argument. -/
def fnRetOf : Option Ty → Option Ty
  | some (.fn _ r) => some r
  | _ => none

/-- The key and value types of a map argument: a `Std.HashMap` (`map`) or an
ordered `Std.TreeMap` (`tmap`), which the same rules type. -/
def mapView? : Option Ty → Option (Ty × Ty)
  | some (.map k v) | some (.tmap k v) => some (k, v)
  | _ => none

/-- The inner type of an `option` argument. -/
def optInner : Option Ty → Option Ty
  | some (.option t) => some t
  | _ => none

/-- Interpret a `PrimRule` with `arg : Nat → Option Ty` giving each argument
position's type (nothing when it cannot be told or the position does not
exist). Both backends call this with the same rule from `primRule`, so the
type logic itself is shared too; only how `arg` obtains a position's type
(Go's pure `synth`, Rust's `typeOf` run up front) differs. -/
def primRuleTy (arg : Nat → Option Ty) (rule : PrimRule) : Option Ty :=
  match rule with
  | .arg i => arg i
  | .argOrArg i j => match arg i with | some t => some t | none => arg j
  | .cons i j => match arg i with | some t => some t | none => (arg j).map .list
  | .argOrOptInner i j => match arg i with | some t => some t | none => optInner (arg j)
  | .elemOrArg i j => match elemOf (arg i) with | some t => some t | none => arg j
  | .argOrFnRet i j => match arg i with | some t => some t | none => fnRetOf (arg j)
  | .elem i => elemOf (arg i)
  | .optElem i => (elemOf (arg i)).map .option
  | .fnRet i => fnRetOf (arg i)
  | .optFnRet i => (fnRetOf (arg i)).map .option
  | .listFnRet i => (fnRetOf (arg i)).map .list
  | .listOptFnRet i => (optInner (fnRetOf (arg i))).map .list
  | .optArg i => (arg i).map .option
  | .listArg i => (arg i).map .list
  | .optInner i => optInner (arg i)
  | .prod i j => match arg i, arg j with
    | some a, some b => some (.prod a b) | _, _ => none
  | .fst i => match arg i with | some (.prod a _) => some a | _ => none
  | .snd i => match arg i with | some (.prod _ b) => some b | _ => none
  | .listProd i j => match elemOf (arg i), elemOf (arg j) with
    | some a, some b => some (.list (.prod a b)) | _, _ => none
  | .listProdNatElem i => (elemOf (arg i)).map fun t => .list (.prod t .nat)
  | .prodArg i => (arg i).map fun t => .prod t t
  | .mapFromElem i => match elemOf (arg i) with | some (.prod k v) => some (.map k v) | _ => none
  | .mapUnitElem i => (elemOf (arg i)).map (.map · .unit)
  | .tmapFromElem i => match elemOf (arg i) with | some (.prod k v) => some (.tmap k v) | _ => none
  | .tmapUnitElem i => (elemOf (arg i)).map (.tmap · .unit)
  | .listMapKey i => (mapView? (arg i)).map fun (k, _) => .list k
  | .listMapPairs i => (mapView? (arg i)).map fun (k, v) => .list (.prod k v)
  | .listMapValue i => (mapView? (arg i)).map fun (_, v) => .list v
  | .optMapKey i => (mapView? (arg i)).map fun (k, _) => .option k
  | .optMapValue i => (mapView? (arg i)).map fun (_, v) => .option v
  | .mapValue i => (mapView? (arg i)).map (·.2)
  | .optOrExceptInner i => match arg i with | some (.option t) | some (.except _ t) => some t | _ => none
  | .exceptErr i => match arg i with | some (.except e _) => some e | _ => none
  | .none => none

/-- The result-type rule for an argument-dependent primitive (`list_foldl`, …),
one when it is not classified here and the backend's own fallback applies.
This is the table the Go (`synthPrim`) and Rust (`primTy`) backends both
consult; the rules are the union of the two backends' argument-dependent
cases, which agree on every primitive the conformance suite covers. The
constant-result primitives (`nat_add`, `string_split_on`, `uint*`, …) are
`constPrimTy` above; the few Go-only ops (`go_value`, `go_err`, `array_to_list*`)
are classified here all the same, and Rust never emits them. -/
def primRule (op : IR.Prim) : Option PrimRule :=
  match op with
  -- result is the type of an argument
  | .panic | .map_filter | .set_filter | (IR.Prim.tmap .filter) | (IR.Prim.tmap .set_filter) | .«&lam» => some (.arg 1)
  | .panic_unless => some (.arg 2)
  | .«&keep»
  | .array_to_list | .list_reverse | .list_erase_idx | .array_set | .array_push
  | .array_modify | .array_own | .array_push_owned | .array_set_owned
  | .list_rev_own | .list_unrev | .array_freeze | .consume_arg | .consume_ret
  | .array_erase_idx_bang | .array_extract | .list_merge_sort | .list_drop
  | .stack_push | .stack_pop
  | .map_insert | .map_insert_if_new | .map_erase | .map_alter | .map_modify
  | .map_union | .map_inter | .map_diff | .map_insert_many | .set_insert_many
  | (IR.Prim.tmap .insert) | (IR.Prim.tmap .erase)
  => some (.arg 0)
  -- result is an argument, or another when the first is not told (an empty,
  -- untyped literal tail or default)
  | .list_foldl | .list_foldr | .array_foldl | (IR.Prim.tmap .foldl) | (IR.Prim.tmap .set_foldl)
  => some (.argOrFnRet 1 0)
  | .list_append | .list_append_owned | .list_filter | .array_filter | .list_take
  | .list_dropn | .array_to_list_aux => some (.argOrArg 1 0)
  | .list_cons => some (.cons 1 0)
  | .option_get_d => some (.argOrOptInner 1 0)
  -- result is an element type (a list's or array's)
  | .stack_top | .stack_take | .list_sum | .list_at | .array_get | .array_get_d
  => some (.elem 0)
  | .list_head_d => some (.elemOrArg 0 1)
  | .list_get_bang => some (.elem 1)
  -- result is `option (elem i)`
  | .list_head | .list_last => some (.optElem 0)
  | .list_find => some (.optElem 1)
  -- result is a function's return, shaped
  | .list_map | .list_zip_with | .list_map_idx => some (.listFnRet 0)
  | .option_map => some (.optFnRet 0)
  | .list_filter_map => some (.listOptFnRet 0)
  -- result is an argument, shaped
  | .option_some => some (.optArg 0)
  | .list_replicate => some (.listArg 1)
  | .«&try» => some (.optInner 0)
  -- result is a pair of arguments or of their elements
  | .prod_mk => some (.prod 0 1)
  | .list_zip => some (.listProd 0 1)
  | .list_zip_idx => some (.listProdNatElem 0)
  | .list_partition => some (.prodArg 1)
  | .prod_fst => some (.fst 0)
  | .prod_snd => some (.snd 0)
  -- result is a map, list of one, or one of a map's key/value types
  | .map_of_list => some (.mapFromElem 0)
  | .set_of_list => some (.mapUnitElem 0)
  | .map_keys => some (.listMapKey 0)
  | .map_to_list => some (.listMapPairs 0)
  | .map_values => some (.listMapValue 0)
  | .map_get => some (.optMapValue 0)
  | .map_get_present | .map_get_d => some (.mapValue 0)
  | (IR.Prim.tmap .of_list) => some (.tmapFromElem 1)
  | (IR.Prim.tmap .set_of_list) => some (.tmapUnitElem 1)
  | (IR.Prim.tmap .keys) => some (.listMapKey 0)
  | (IR.Prim.tmap .to_list) => some (.listMapPairs 0)
  | (IR.Prim.tmap .values) => some (.listMapValue 0)
  | (IR.Prim.tmap .get) => some (.optMapValue 0)
  | (IR.Prim.tmap .get_d) => some (.mapValue 0)
  | (IR.Prim.tmap .min_key) | (IR.Prim.tmap .max_key) => some (.optMapKey 0)
  -- Go-only results
  | .go_value => some (.optOrExceptInner 0)
  | .go_err => some (.exceptErr 0)
  -- always `none`
  | .list_nil | .array_empty | .map_empty | (IR.Prim.tmap .empty) | .option_none | .except_ok | .except_error
  => some .none
  | _ => none

/-! ## Ruby-style names and literals (were in the Ruby backend; Python and Rust use them) -/

/-- `unitCents` → `unit_cents`, `instBEqMoney` → `inst_b_eq_money`,
`Cluster_init_forInLoop` → `cluster_init_for_in_loop`. -/
def snake (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let mut out := ""
  for i in [0:cs.size] do
    let c := cs[i]!
    if c.isUpper && i > 0 then
      let prev := cs[i - 1]!
      let nextLower := match cs[i + 1]? with | some n => n.isLower | none => false
      if prev != '_' && (prev.isLower || prev.isDigit || (prev.isUpper && nextLower)) then
        out := out.push '_'
    out := out.push c.toLower
  return out

def constName (s : String) : String :=
  let s := sanitize s
  match s.toList with
  | c :: rest => if c.isAlpha then String.ofList (c.toUpper :: rest) else "C" ++ s
  | [] => "C"

/-- `0xFF`, `0xFFFF`, `0xFFFF_FFFF`, `0xFFFF_FFFF_FFFF_FFFF`. -/
def mask (bits : Nat) : String :=
  let groups := List.replicate (bits / 16) "FFFF"
  let rest := if bits % 16 == 8 then ["FF"] else []
  "0x" ++ "_".intercalate (rest ++ groups)

end Leanto.Backend.Common
