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
