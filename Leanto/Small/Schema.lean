import Leanto.Small.TSPrint
import Leanto.Small.GoPrint
import Leanto.Small.RbPrint
import Leanto.Small.PyPrint
import Leanto.Small.JavaPrint
import Leanto.Small.RustPrint

/-!
# `--emit-schema`: the generated public interface as JSON

What a caller in another language needs to enumerate the exported functions
and types of a generated module, generate dispatchers from, or replay calls
against: each exported function's name, its parameters and result; each user
type its signatures mention, as a record, an enum or a union of its variants;
and, for every language generated in the same run, the name that thing has in
that language's code. No function bodies, no core language, no proofs.

Types describe the host interface: a `List` is an array at the boundary, and
a record that is mirrored keeps its host name and fields. The per-language
names are the printers' own transforms (the same functions their declarations
use), and the function names are the lists the printers return from
`moduleText` — the schema never re-derives a name the printer chose alone.
-/
namespace Leanto.Small.Schema
open Lean Meta

/-- One spec about an operation, as `leanto summary` reports it: its Lean
name, its doc comment, and its status ("proved", "tested only", …). -/
structure Guarantee where
  fn : String
  spec : String
  doc : String
  status : String
  testedOnly : Bool := false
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
    return Json.mkObj [("ref", c.toString)]
  | none => throwError "{t}: no schema type for it"

/-- The built-in types that are not user types of the schema. -/
def builtin (c : Name) : Bool :=
  [``Nat, ``Int, ``String, ``Bool, ``Char, ``UInt8, ``UInt16, ``UInt32, ``UInt64,
   ``List, ``Array, ``Option, ``Prod, ``Except, ``Map, ``Set, ``Unit, ``PUnit].contains c

/-- A field's name as the printers compute it from the Lean binder (`Translate.regTy`):
`clean`, with `tag` and a name already used in the constructor taken by the next free one. -/
def fieldBase (used : List String) (lean : Name) : String :=
  Leanto.Small.free (fun x => x == `tag || used.any (·.toName == x)) (Leanto.Small.clean lean)

/-- The `names` of a user type in each generated language: the printers' type transforms. -/
def typeNames (codes : List String) (c : Name) : Json :=
  Json.mkObj (codes.map fun code => (code, Json.str (match code with
    | "ts" => TS.dataTypeName c
    | "rb" => Rb.typeName c.getString!
    | "py" => Py.typeName c.getString!
    | "java" => Java.typeName c.getString!
    | "go" => Go.exported c.getString!
    | _ => Rust.typeName c.getString!)))

/-- The `names` of a field in each generated language. -/
def fieldNames (codes : List String) (f : String) : Json :=
  Json.mkObj (codes.map fun code => (code, Json.str (match code with
    | "ts" => f
    | "rb" => Rb.fieldName f
    | "py" => Py.safe f
    | "java" => Java.safe f
    | "go" => Go.exported f
    | _ => Rust.safe f)))

/-- The `names` of a variant in each generated language (`base`: the type's name there). -/
def variantNames (codes : List String) (base : Name) (shapeEnum : Bool) (k : String) : Json :=
  Json.mkObj (codes.map fun code => (code, Json.str (match code with
    | "ts" => k
    | "rb" => if shapeEnum then Rb.snake k else Rb.constant k
    | "py" => if shapeEnum then k else Py.typeName base.getString! ++ Rb.constant k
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
          unless (← isProp yt) do a ← TS.userTypes yt a
        return a
    return perCtor.foldl (· ++ ·) #[]
  let all := (acc ++ found.foldl (· ++ ·) #[]).toList.eraseDups.toArray.filter (!builtin ·)
  if all.size == acc.size then return acc else closeTypes all

/-! ## JSON codec names (shared with `Gen.json`, which names the codecs)

The collection below is `Gen`'s: the types with constructors of their own in a
signature, in the order `Gen` derives their codecs. `Gen` names a codec from
its head when the head has one instantiation in the module, and from the head
and its type arguments when it has more (`encodeTrailNat`,
`encodeTrailListNat`); the schema reports the names the printers gave those
codecs, per instantiation where there are several. -/

/-- The types with constructors of their own, with their arguments, in what `t` is made of: those that a
field has come first. -/
partial def jsonTypes (t : Expr) (seen : Array Expr) : MetaM (Array Expr) := do
  let t ← whnf t
  if seen.contains t then return seen
  if t.isForall then return ← forallTelescope t fun xs r => do
    let mut s := seen
    for x in xs do
      unless (← isProp (← inferType x)) || (← inferType x).isSort do s ← jsonTypes (← inferType x) s
    jsonTypes r s
  let .const c us := t.getAppFn | return seen
  let some (.inductInfo iv) := (← getEnv).find? c | return seen
  let mut s := seen
  for a in t.getAppArgs do
    if (← whnf (← inferType a)).isSort then s ← jsonTypes a s
  if iv.isRec || iv.numIndices > 0 || [``Nat, ``Int, ``Bool, ``Char, ``String, ``UInt8, ``UInt16, ``UInt32, ``UInt64,
      ``Array, ``Option, ``Prod, ``Except, ``Leanto.Set, ``Unit, ``PUnit].contains c then return s
  for k in iv.ctors do
    let kt ← instantiateForall (← inferType (.const k us)) (t.getAppArgs.extract 0 iv.numParams)
    s ← forallTelescope kt fun ys _ => do
      let mut s := s
      for y in ys do
        let yt ← inferType y
        unless (← isProp yt) || yt.hasFVar do s ← jsonTypes yt s
      return s
  return s.push t

/-- An identifier fragment for a JSON codec name: alphanumerics only, first
character upper-case, `Value` when nothing is left. -/
def jsonNamePartClean (s : String) : String :=
  let t := String.ofList (s.toList.filter fun c => c.isAlphanum)
  match t.toList with
  | c :: r => String.ofList (c.toUpper :: r)
  | [] => "Value"

/-- The codec-name fragment of a type (argument): `Nat` for `Nat`,
`ListNat` for `List Nat`, `Fin3` for `Fin 3`, and so on, recursively. -/
partial def jsonNamePart (e : Expr) : String :=
  if let some c := e.getAppFn.constName? then
    let short := match c with | .str _ s => s | _ => "Value"
    jsonNamePartClean short ++ String.join (e.getAppArgs.toList.map jsonNamePart)
  else match e with
    | .forallE _ dom cod _ => jsonNamePart dom ++ "To" ++ jsonNamePart cod
    | .lam _ dom cod _ => jsonNamePart dom ++ "To" ++ jsonNamePart cod
    | .lit (.natVal n) => toString n
    | .lit (.strVal s) => jsonNamePartClean s
    | .mdata _ inner => jsonNamePart inner
    | .sort _ => "Sort"
    | _ => "Value"

/-- A type head's name as its codec names spell it (`Trail` in `encodeTrail`). -/
def codecShort (c : Name) : String := match c with | .str _ s => s | _ => "Value"

/-- The base of an instantiation's codec names (`TrailNat`), plain or from its
type arguments, as `Gen` computed it. -/
def codecBaseName (t : Expr) (multi : Bool) : String :=
  codecShort (t.getAppFn.constName!) ++
    if multi then String.join (t.getAppArgs.toList.map jsonNamePart) else ""

/-- The `codec` field of a type that has a generated JSON codec (`encode<Type>` /
`decode<Type>` under `<module>.json`, the names the printers gave those roots):
the single `codec` object when one instantiation of the type has a codec, and a
`codecs` list — one entry per instantiation that has one, ordered by derived
codec name, each naming its Lean type — when several do. Nothing for a type
without a codec. -/
def codecFields (mod : Name) (c : Name) (insts : List Expr)
    (pubs : List (String × List (String × String × List String))) : MetaM (List (String × Json)) := do
  let names (base kind : String) : List (String × Json) :=
    let lean := (mod ++ `json ++ Name.mkSimple (kind ++ base)).toString
    pubs.filterMap fun (code, ps) => (ps.lookup lean).map fun (p, _) => (code, Json.str p)
  let codecOf (base : String) : Option (Json × Json) :=
    let enc := names base "encode"
    let dec := names base "decode"
    if enc.isEmpty || dec.isEmpty then none else some (Json.mkObj enc, Json.mkObj dec)
  let mine := insts.filter (fun t => t.getAppFn.constName? == some c)
  let multi := mine.length > 1
  let mut entries : List (String × String × Json × Json) := []
  for t in mine do
    -- the name `Gen` gave this instantiation; trying both spellings keeps the
    -- schema right even where its own count of the head's instantiations
    -- differs from `Gen`'s (which also folds in workflow signatures)
    let bases := if multi then [codecBaseName t true, codecShort c] else [codecShort c, codecBaseName t true]
    let mut found : Option String := none
    for b in bases do
      if found.isNone && (codecOf b).isSome then found := some b
    match found.bind codecOf with
    | none => pure ()
    | some (enc, dec) =>
      let ty := " ".intercalate (((← ppExpr t).pretty.replace "\n" " ").splitOn " " |>.filter (· != ""))
      entries := entries ++ [(found.get!, ty, enc, dec)]
  let sorted := entries.mergeSort (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 ≤ b.2.1))
  let mut uniq : List (String × String × Json × Json) := []
  for e in sorted do
    unless uniq.any (·.1 == e.1) do uniq := uniq ++ [e]
  match uniq with
  | [] =>
    -- no collected instantiation has a codec (the collector above leaves out
    -- recursive types): fall back to the plain name, as before
    match codecOf (codecShort c) with
    | none => pure []
    | some (enc, dec) => pure [("codec", Json.mkObj [("encode", enc), ("decode", dec)])]
  | [(_, _, enc, dec)] => pure [("codec", Json.mkObj [("encode", enc), ("decode", dec)])]
  | _ => pure [("codecs", Json.arr (uniq.map fun (_, ty, enc, dec) =>
      Json.mkObj [("type", Json.str ty), ("encode", enc), ("decode", dec)]).toArray)]

/-- One user type of the schema. -/
def typeJson (mod : Name) (codes : List String) (c : Name)
    (pubs : List (String × List (String × String × List String))) (insts : List Expr := []) : MetaM Json := do
  let some (.inductInfo iv) := (← getEnv).find? c | throwError "{c} is not a type"
  let names := typeNames codes c
  let codec ← codecFields mod c insts pubs
  let one (cn : Name) : MetaM (List Json) := ctorFields codes cn iv.numParams
  match iv.ctors with
  | [cn] =>
    return Json.mkObj (([("lean", Json.str c.toString), ("kind", Json.str "record"), ("fields", Json.arr (← one cn).toArray),
      ("names", names)] : List (String × Json)) ++ codec)
  | cs =>
    let allFields ← cs.mapM one
    let enum := allFields.all (·.isEmpty)
    let tagged := (cs.zip allFields).map fun (cn, fs) =>
      Json.mkObj [("name", cn.getString!), ("fields", Json.arr fs.toArray),
        ("names", variantNames codes c enum cn.getString!)]
    return Json.mkObj (([("lean", Json.str c.toString), ("kind", Json.str (if enum then "enum" else "union")),
      ("variants", Json.arr tagged.toArray), ("names", names)] : List (String × Json)) ++ codec)

/-- The constants reachable from `roots`' bodies (through this model's and
shared helpers' definitions), for the schema's dependencies. -/
partial def reachConsts (roots : List Name) : MetaM (Array Name) := do
  let env ← getEnv
  let followable (c : Name) : Bool :=
    match env.getModuleIdxFor? c with
    | none => false
    | some i =>
      let m := env.header.moduleNames[i.toNat]!
      ![`Init, `Std, `Lean, `Leanto].contains m.getRoot == false &&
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
          if followable c then next := c :: next
    frontier := next
  return seen

/-- The schema's dependencies: other models this model uses -- its public
operations reached from the roots, and models whose types the roots'
signatures mention -- each with the operations used. -/
def dependenciesJson (mod : Name) (roots : List Name) : MetaM Json := do
  let env ← getEnv
  let own := Leanto.targetModel mod
  let reached ← reachConsts roots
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
        unless (← isProp t) || t.isSort do acc ← TS.userTypes t acc
      return ← TS.userTypes res acc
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
def schemaJson (mod : Name) (roots : List Name) (pubs : List (String × List (String × String × List String)))
    (guarantees : List Guarantee := []) :
    MetaM Json := do
  let codes := pubs.map (·.1)
  let roots ← byDecl roots
  let perRoot ← roots.mapM fun r => do forallTelescope (← getConstInfo r).type fun xs res => do
    let mut acc : Array Name := #[]
    for x in xs do
      let t ← inferType x
      unless (← isProp t) || t.isSort do acc ← TS.userTypes t acc
    acc ← TS.userTypes res acc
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
      let rsPs : List String := ((pubs.lookup "rs").bind (·.lookup r.toString)).map (·.2) |>.getD []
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
        let some (p, _) := ps.lookup r.toString | throwError "{r}: no public {code} name (the printer did not export it?)"
        return (code, Json.str p)
      let guar (tested : Bool) : Json :=
        Json.arr ((guarantees.filter fun g => g.fn == r.toString && g.testedOnly == tested).map fun g =>
          Json.mkObj [("name", g.spec), ("doc", g.doc), ("status", g.status)]).toArray
      return Json.mkObj [("lean", r.toString), ("params", Json.arr ps.toArray),
        ("returns", ← schemaTy res), ("guarantees", guar false), ("testedOnly", guar true),
        ("names", Json.mkObj names)]
  -- every codec-carrying instantiation of the roots' signatures, as `Gen`
  -- collected them, for the types' `codec`/`codecs` fields
  let mut insts : Array Expr := #[]
  for r in roots do insts ← jsonTypes (← getConstInfo r).type insts
  let tys ← ordered.mapM (fun c => typeJson mod codes c pubs insts.toList)
  return Json.mkObj [("schema", toJson 1), ("module", mod.toString),
    ("model", (Leanto.targetModel mod).toString),
    ("targets", Json.arr (codes.map Json.str).toArray),
    ("dependencies", ← dependenciesJson mod roots),
    ("functions", Json.arr fns.toArray),
    ("types", Json.arr tys.toArray)]

/-- The schema as pretty JSON text. -/
def schemaText (mod : Name) (roots : List Name) (pubs : List (String × List (String × String × List String)))
    (guarantees : List Guarantee := []) :
    MetaM String := do
  return (← schemaJson mod roots pubs guarantees).pretty ++ "\n"

end Leanto.Small.Schema
