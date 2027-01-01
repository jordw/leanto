import Leanto.Backend.TypeScript.TSPrint
import Leanto.Backend.Module
import Leanto.Backend.Go.GoPrint
import Leanto.Backend.Ruby.RbPrint
import Leanto.Backend.Python.PyPrint
import Leanto.Backend.Java.JavaPrint
import Leanto.Backend.Rust.RustPrint

/-!
# `--emit-schema`: the generated public interface as JSON

What a caller in another language needs to enumerate the exported functions
and types of a generated module, or generate dispatchers from: each exported function's name, its parameters and result; each user
type its signatures mention, as a record, an enum or a union of its variants;
and, for every language generated in the same run, the name that thing has in
that language's code. No function bodies, no core language, no proofs.

Types describe the host interface: a `List` is an array at the boundary, and
a record that is mirrored keeps its host name and fields. The per-language
names are the printers' own transforms (the same functions their declarations
use), and the function names are the lists the printers return from
`moduleText` — the schema never re-derives a name the printer chose alone.
-/
namespace Leanto.Schema
open Lean Meta Leanto.Backend Leanto.Frontend Leanto.Core

/-- One spec about an operation, as `leanto summary` reports it: its Lean
name, its doc comment, and its status ("proved", "tested only", …). -/
structure Guarantee where
  fn : String
  spec : String
  doc : String
  status : String
  testedOnly : Bool := false
  /-- Only a hypothesis of the spec mentions the function: no guarantee of it. -/
  assumes : Bool := false
  deriving Lean.ToJson, Lean.FromJson, Repr

/-- Declaration order: by module (as the environment loaded them), then by source
position, then by name. A declaration without a source position sorts last in its module. -/
def declKey (n : Name) : MetaM (Nat × Nat × Nat × String) := do
  let env ← getEnv
  let mi := ((env.getModuleIdxFor? n).map (·.toNat)).getD 1000000
  let some r ← findDeclarationRanges? n | return (mi, 1000000, 0, n.toString)
  return (mi, r.range.pos.line, r.range.pos.column, n.toString)

/-- Lexicographic `≤` on declaration keys (the components in order). -/
def declLe (a b : Nat × Nat × Nat × String) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 &&
    (a.2.2.1 < b.2.2.1 || (a.2.2.1 == b.2.2.1 && a.2.2.2 ≤ b.2.2.2)))))

/-- Sort by declaration order (see `declKey`). -/
def byDecl (ns : List Name) : MetaM (List Name) := do
  let ks ← ns.mapM fun n => return ((← declKey n), n)
  return (ks.mergeSort (fun a b => declLe a.1 b.1)).map (·.2)

/-- The types in `t` at the host boundary's grammar. -/
partial def schemaTy (t : Expr) : MetaM Json := do
  let t ← whnf t
  -- a type's own parameter (`Trail`'s `α` in a field), spelled by name: the
  -- type entry is per head, so its fields must be able to mention the parameter
  if t.isFVar then
    let nm := (← t.fvarId!.getUserName).eraseMacroScopes
    return Json.mkObj [("param", Json.str nm.toString)]
  let args ← typeArgs t
  let one (k : String) : MetaM Json := return Json.mkObj [(k, ← schemaTy args[0]!)]
  let two (k : String) : MetaM Json :=
    return Json.mkObj [(k, Json.arr #[← schemaTy args[0]!, ← schemaTy args[1]!])]
  match t.getAppFn.constName? with
  | some ``Nat => return "nat"
  | some ``Int => return "int"
  | some ``UInt8 => return "u8"
  | some ``UInt16 => return "u16"
  | some ``UInt32 => return "u32"
  | some ``UInt64 => return "u64"
  | some ``String => return "string"
  | some ``Bool => return "bool"
  | some ``List => one "list"
  | some ``Array => one "array"
  | some ``Option => one "option"
  | some ``Prod => two "pair"
  | some ``Except => two "except"
  | some ``Map => two "map"
  | some ``Set => one "set"
  | some c =>
    let some (.inductInfo _) := (← getEnv).find? c | throwError "{t}: no schema type for it"
    let ref := [("ref", Json.str c.toString)]
    if args.isEmpty then return Json.mkObj ref
    return Json.mkObj (ref ++ [("args", Json.arr (← args.toArray.mapM schemaTy))])
  | none => throwError "{t}: no schema type for it"

/-- The built-in types that are not user types of the schema. -/
def builtin (c : Name) : Bool :=
  [``Nat, ``Int, ``String, ``Bool, ``Char, ``UInt8, ``UInt16, ``UInt32, ``UInt64,
   ``List, ``Array, ``Option, ``Prod, ``Except, ``Map, ``Set, ``Unit, ``PUnit].contains c

/-- A field's name as the printers compute it from the Lean binder (`Translate.regTy`):
`clean`, with `tag` and a name already used in the constructor taken by the next free one. -/
def fieldBase (used : List String) (lean : Name) : String :=
  Leanto.Frontend.free (fun x => x == `tag || used.any (·.toName == x)) (Leanto.Frontend.clean lean)

/-- The `names` of a user type in each generated language: the printers' type transforms. -/
def typeNames (codes : List String) (c : Name) : Json :=
  Json.mkObj (codes.map fun code => (code, Json.str (match code with
    | "ts" => TypeScript.dataTypeName c
    | "rb" => Ruby.typeName c.getString!
    | "py" => Python.typeName c.getString!
    | "java" => Java.typeName c.getString!
    | "go" => Go.exported c.getString!
    | _ => Rust.typeName c.getString!)))

/-- The `names` of a field in each generated language. -/
def fieldNames (codes : List String) (f : String) : Json :=
  Json.mkObj (codes.map fun code => (code, Json.str (match code with
    | "ts" => f
    | "rb" => Ruby.fieldName f
    | "py" => Python.safe f
    | "java" => Java.safe f
    | "go" => Go.exported f
    | _ => Rust.safe f)))

/-- The `names` of a variant in each generated language (`base`: the type's name there). -/
def variantNames (codes : List String) (base : Name) (shapeEnum : Bool) (k : String) : Json :=
  Json.mkObj (codes.map fun code => (code, Json.str (match code with
    | "ts" => k
    | "rb" => if shapeEnum then Ruby.snake k else Ruby.constant k
    | "py" => if shapeEnum then k else Python.typeName base.getString! ++ Ruby.constant k
    | "java" => if shapeEnum then Java.constant k else Java.ctorName (Java.typeName base.getString!) k
    | "go" => Go.exported base.getString! ++ Go.exported k
    | _ => Rust.variantName k)))

/-- One constructor's data fields: Lean name, host type, and the field's names. -/
def ctorFields (codes : List String) (cn : Name) (drop : Nat) : MetaM (List Json) := do
  forallTelescope (← inferType (← mkConstWithFreshMVarLevels cn)) fun ys _ => do
    let ys := ys.toList.drop drop
    let mut out : List Json := []
    let mut used : List String := []
    for y in ← dataOf cn ys do
      let lean := (← y.fvarId!.getUserName).eraseMacroScopes
      let f := fieldBase used lean
      used := used ++ [f]
      out := out ++ [Json.mkObj [("name", lean.toString), ("type", ← schemaTy (← inferType y)),
        ("names", fieldNames codes f)]]
    return out

/-- Close a set of types under the field types of their constructors: every type a
signature or a field mentions, transitively, so every `ref` resolves in the file. -/
partial def closeTypes (acc : Array Name) : MetaM (Array Name) := do
  let found ← acc.toList.mapM fun c => do
    let some (.inductInfo iv) := (← getEnv).find? c | return #[]
    let perCtor ← iv.ctors.mapM fun cn => do
      forallTelescope (← inferType (← mkConstWithFreshMVarLevels cn)) fun ys _ => do
        let mut a : Array Name := #[]
        for y in ys.toList.drop iv.numParams do
          let yt ← inferType y
          unless (← isProp yt) do a ← userTypes yt a
        return a
    return perCtor.foldl (· ++ ·) #[]
  let all := (acc ++ found.foldl (· ++ ·) #[]).toList.eraseDups.toArray.filter (!builtin ·)
  if all.size == acc.size then return acc else closeTypes all

/-- One user type of the schema. `params`: by language, the type parameters that the types there have. -/
def typeJson (codes : List String) (params : List (String × List (String × List String))) (c : Name) : MetaM Json := do
  let some (.inductInfo iv) := (← getEnv).find? c | throwError "{c} is not a type"
  let names := typeNames codes c
  let ps := params.filterMap fun (code, ts) => (ts.lookup c.toString).map fun ns => (code, toJson ns)
  let params := if ps.isEmpty then [] else [("params", Json.mkObj ps)]
  let one (cn : Name) : MetaM (List Json) := ctorFields codes cn iv.numParams
  match iv.ctors with
  | [cn] =>
    return Json.mkObj ([("lean", Json.str c.toString), ("kind", Json.str "record"), ("fields", Json.arr (← one cn).toArray),
      ("names", names)] ++ params)
  | cs =>
    let allFields ← cs.mapM one
    let enum := allFields.all (·.isEmpty)
    let tagged := (cs.zip allFields).map fun (cn, fs) =>
      Json.mkObj [("name", cn.getString!), ("fields", Json.arr fs.toArray),
        ("names", variantNames codes c enum cn.getString!)]
    return Json.mkObj ([("lean", Json.str c.toString), ("kind", Json.str (if enum then "enum" else "union")),
      ("variants", Json.arr tagged.toArray), ("names", names)] ++ params)

/-- The constants reachable from `roots`' bodies (through this model's and
shared helpers' definitions, but not those of another model's public operations:
its own file has them), for the schema's dependencies. `own`: the roots' model. -/
partial def reachConsts (own : Name) (roots : List Name) : MetaM (Array Name) := do
  let env ← getEnv
  let followable (c : Name) : Bool :=
    match env.getModuleIdxFor? c with
    | none => false
    | some i =>
      let m := env.header.moduleNames[i.toNat]!
      !([`Init, `Std, `Lean, `Leanto].contains m.getRoot) &&
        (match env.find? c with | some (.defnInfo _) => true | _ => false)
  let mut seen : Array Name := roots.toArray
  let mut frontier := roots
  while !frontier.isEmpty do
    let mut next : List Name := []
    for f in frontier do
      let some (.defnInfo d) := env.find? f | continue
      for c in d.value.getUsedConstants do
        unless seen.contains c do
          seen := seen.push c
          let others := (Leanto.declModel env c).any (· != own) && Leanto.isPublic env c
          if followable c && !others then next := c :: next
    frontier := next
  return seen

/-- The schema's dependencies: other models this model uses -- its public
operations reached from the roots, and models whose types the roots'
signatures mention -- each with the operations used. -/
def dependenciesJson (mod : Name) (roots : List Name) : MetaM Json := do
  let env ← getEnv
  let own := Leanto.targetModel mod
  let reached ← reachConsts own roots
  let mut opDeps : List (Name × Name) := []
  for c in reached do
    match Leanto.declModel env c with
    | some m =>
      -- a tagged type is not an operation: it is a type the model takes
      let isType := match env.find? c with | some (.inductInfo _) => true | _ => false
      if m != own && Leanto.isPublic env c && !isType then opDeps := (m, c) :: opDeps
    | none => pure ()
  let mut tyModels : List Name := []
  for r in roots do
    let tys ← forallTelescope (← getConstInfo r).type fun xs res => do
      let mut acc : Array Name := #[]
      for x in xs do
        let t ← inferType x
        unless (← isProp t) || t.isSort do acc ← userTypes t acc
      return ← userTypes res acc
    for t in tys do
      match Leanto.declModel env t with
      | some m => if m != own then tyModels := m :: tyModels
      | none => pure ()
  let models := ((opDeps.map (·.1)) ++ tyModels).eraseDups.mergeSort fun a b => a.toString ≤ b.toString
  let deps ← models.mapM fun m => do
    let ops ← byDecl ((opDeps.filter (·.1 == m)).map (·.2)).eraseDups
    return Json.mkObj [("model", m.toString), ("operations", Json.arr (ops.map (fun o => Json.str o.toString)).toArray)]
  return Json.arr deps.toArray

/-- The schema of `mod`: `roots` (its exported functions) in declaration order, the user
types their signatures mention in declaration order, and `pubs` (per generated language,
by Lean name) the public names the printers computed. -/
def schemaJson (mod : Name) (roots : List Name) (pubs : List (String × List Leanto.Backend.PublicFn))
    (guarantees : List Guarantee := []) (params : List (String × List (String × List String)) := []) : MetaM Json := do
  let codes := pubs.map (·.1)
  let roots ← byDecl roots
  let perRoot ← roots.mapM fun r => do forallTelescope (← getConstInfo r).type fun xs res => do
    let mut acc : Array Name := #[]
    for x in xs do
      let t ← inferType x
      unless (← isProp t) || t.isSort do acc ← userTypes t acc
    acc ← userTypes res acc
    return acc
  let types := perRoot.foldl (fun acc a => (acc ++ a).toList.eraseDups.toArray) #[]
  let types ← closeTypes (types.filter (!builtin ·))
  let ordered ← byDecl types.toList
  let fns ← roots.mapM fun r => do
    forallTelescope (← getConstInfo r).type fun xs res => do
      let mut ps : List Json := []
      let mut i := 0
      let mut di : Nat := 0
      -- Rust's passing convention for this function's parameters, as its printer decided it;
      -- the other languages pass by value (see docs/guide.md)
      let rsPs : List String := ((pubs.lookup "rs").bind (·.find? (·.fn == r.toString))).map (·.passes) |>.getD []
      for x in xs do
        let t ← inferType x
        unless (← isProp t) || t.isSort do
          let nm := (← x.fvarId!.getUserName).eraseMacroScopes
          let nm := if nm.toString.startsWith "✝" || nm.toString.isEmpty then s!"a{i}" else nm.toString
          let pass ← codes.mapM fun code => do
            if code != "rs" then return (code, Json.str "value")
            match rsPs[di]? with
            | some p => return (code, Json.str p)
            | none => throwError "{r}: no Rust passing convention for its parameter {di}"
          ps := ps ++ [Json.mkObj [("name", nm), ("type", ← schemaTy t), ("pass", Json.mkObj pass)]]
          di := di + 1
        i := i + 1
      let names ← pubs.mapM fun (code, ps) => do
        let some p := ps.find? (·.fn == r.toString) | throwError "{r}: no public {code} name (the printer did not export it?)"
        return (code, Json.str p.name)
      let guar (tested : Bool) : Json :=
        Json.arr ((guarantees.filter fun g => g.fn == r.toString && !g.assumes && g.testedOnly == tested).map fun g =>
          Json.mkObj [("name", g.spec), ("doc", g.doc), ("status", g.status)]).toArray
      let assumed := guarantees.filter fun g => g.fn == r.toString && g.assumes
      let assumedBy : List (String × Json) := if assumed.isEmpty then [] else [("onlyAssumedBy", Json.arr (assumed.map (Json.str ·.spec)).toArray)]
      return Json.mkObj <| assumedBy ++ [("lean", Json.str r.toString), ("params", Json.arr ps.toArray),
        ("returns", ← schemaTy res), ("guarantees", guar false), ("testedOnly", guar true),
        ("names", Json.mkObj names)]
  let tys ← ordered.mapM (typeJson codes params)
  return Json.mkObj [("schema", toJson 1), ("module", mod.toString),
    ("model", (Leanto.targetModel mod).toString),
    ("targets", Json.arr (codes.map Json.str).toArray),
    ("dependencies", ← dependenciesJson mod roots),
    ("functions", Json.arr fns.toArray),
    ("types", Json.arr tys.toArray)]

/-- The schema as pretty JSON text. -/
def schemaText (mod : Name) (roots : List Name) (pubs : List (String × List Leanto.Backend.PublicFn))
    (guarantees : List Guarantee := []) (params : List (String × List (String × List String)) := []) : MetaM String := do
  return (← schemaJson mod roots pubs guarantees params).pretty ++ "\n"

end Leanto.Schema
