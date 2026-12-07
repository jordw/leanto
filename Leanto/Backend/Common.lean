import Lean
import Leanto.IR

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
  let some (.return_ (.prim "consume_ret" _)) := f.body.getLast? | none
  let rest ← (d.dropPrefix? "Lean: `").map (·.toString)
  match rest.splitOn "`" with
  | l :: ms => some (l, "`".intercalate ms)
  | [] => none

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

/-! ## Primitive result types (Go and Rust share one table) -/

/-- `uint<bits>_<name>` → the bit width and the name after `uint<bits>_`,
what the Go and Rust backends parse before classifying a `uint*` primitive.
(Each backend also keeps a copy where it needs one for other things; this is
only the one the result-type table needs.) -/
def uintOp? (op : String) : Option (Nat × String) := do
  if !op.startsWith "uint" then none
  let rest := (op.drop 4).toString
  match rest.splitOn "_" with
  | b :: n => (·, "_".intercalate n) <$> b.toNat?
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
def constPrimTy (op : String) : Option Ty :=
  if let some (bits, name) := uintOp? op then
    if name == "to_nat" then some .nat
    else if ["eq", "lt", "le"].contains name then some .bool
    else some (.uint bits)
  else
  match op with
  | "nat_eq" | "nat_lt" | "nat_le" | "int_eq" | "int_lt" | "int_le" | "string_eq"
  | "bool_eq" | "enum_eq" | "bool_and" | "bool_or" | "bool_not" | "list_any"
  | "list_all" | "list_contains" | "list_is_empty" | "list_done" | "list_elem"
  | "array_any" | "array_all" | "map_contains" | "map_is_empty" | "map_all" | "map_any"
  | "set_all" | "set_any" | "set_eq" | "option_is_some" | "option_is_none"
  | "char_eq" | "char_lt" | "char_le" | "string_lt" | "string_contains"
  | "string_is_valid" | "n53_eq" | "n53_lt" | "n53_le" | "i53_eq" | "i53_lt"
  | "i53_le" | "index_lt" | "go_is_error" => some .bool
  | "char_of_nat" | "string_get" => some .char
  | "char_to_nat" | "string_utf8_size" | "string_prev" | "string_length"
  | "list_length" | "array_size" | "map_size" | "int_to_nat" | "int_nat_abs"
  | "n53_to_nat" | "nat_pow" | "nat_land" | "nat_lor" | "nat_xor"
  | "nat_add" | "nat_sub" | "nat_mul" | "nat_div" | "nat_mod" | "nat_shr"
  | "nat_shl" | "nat_max" | "nat_min" => some .nat
  | "int_add" | "int_sub" | "int_mul" | "int_div" | "int_mod" | "int_neg"
  | "int_of_nat" | "i53_to_int" => some .int
  | "char_val" => some (.uint 32)
  | "string_to_list" => some (.list .char)
  | "string_to_utf8" => some (.array (.uint 8))
  | "string_of_list" | "string_push" | "string_singleton" | "string_append"
  | "nat_repr" | "int_repr" | "string_intercalate" | "string_extract"
  | "string_replace" | "strbuf_str" => some .string
  | "strbuf_of" | "strbuf_push" | "strbuf_append" => some .strBuf
  | "string_split_on" => some (.list .string)
  | "list_range" => some (.list .nat)
  | "string_find" | "string_rev_find" | "string_find_str" => some (.option .nat)
  | "index_zero" | "index_add" => some .index
  | "n53_lit" | "n53_of_nat" | "n53_add" | "n53_sub" | "n53_mul" | "n53_div"
  | "n53_mod" | "n53_min" | "n53_max" | "i53_to_n53" => some (.bounded false)
  | "i53_lit" | "i53_of_int" | "i53_of_nat" | "i53_add" | "i53_sub" | "i53_mul"
  | "i53_div" | "i53_mod" | "i53_min" | "i53_max" | "i53_neg" | "n53_to_i53" =>
    some (.bounded true)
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
