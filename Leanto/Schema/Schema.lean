import Leanto.Backend.TypeScript.TSPrint
import Leanto.Backend.Go.GoPrint
import Leanto.Backend.Ruby.RbPrint
import Leanto.Backend.Python.PyPrint
import Leanto.Backend.Java.JavaPrint
import Leanto.Backend.Rust.RustPrint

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
          unless (← isProp yt) do a ← TypeScript.userTypes yt a
        return a
    return perCtor.foldl (· ++ ·) #[]
  let all := (acc ++ found.foldl (· ++ ·) #[]).toList.eraseDups.toArray.filter (!builtin ·)
  if all.size == acc.size then return acc else closeTypes all

/-! ## JSON codec names (shared with `Gen`)

`Gen` derives a codec for each type with constructors of their own in a
signature, in the order `codecTypes` collects them. A head with one
instantiation in the module keeps the plain name (`encodeTrail`); a head with
more names each codec from the head and its type arguments, separated by `Of`
(`encodeTrailOfNat`, `encodeTrailOfListNat`), so an ordinary type called
`TrailNat` cannot spell a `Trail Nat` codec. `codecTable` makes every naming
decision once — first type wins, a later type whose name is taken is refused
— and both `Gen` (which emits according to it) and the schema (which reports
only what it assigns) read that one table, so the schema can never attach a
codec to a type it does not encode. -/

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

/-- The base of an instantiation's codec names (`TrailOfNat` in
`encodeTrailOfNat`), plain or from its type arguments. A multi-instantiation
name separates each type argument with `Of`, which the printers keep intact
in every language, where the plain concatenation let an ordinary type
(`TrailNat`) spell an instantiation's name (`Trail Nat`). -/
def codecBaseName (t : Expr) (multi : Bool) : String :=
  codecShort (t.getAppFn.constName!) ++
    if multi then String.join (t.getAppArgs.toList.map fun a => "Of" ++ jsonNamePart a) else ""

/-- One entry of the codec-name table `codecTable` decides: the type, how it is
spelled, the base its codec names take, and — when that name was already taken —
the taken name and what took it (a type's spelling, or a root function's name). -/
structure CodecAssign where
  ty : Expr
  tyStr : String
  base : String
  clash : Option (String × String)

/-- A type as the schema spells it in a `codecs` entry. -/
def ppTypeStr (t : Expr) : MetaM String := do
  return " ".intercalate (((← ppExpr t).pretty.replace "\n" " ").splitOn " " |>.filter (· != ""))

/-- The one codec-name table: for `types` in order (the order `codecTypes`
collects, the order `Gen` derives in), each type's codec base and whether the
name was free. `taken0` holds names already in use that are not codecs (the
roots' own names). The first type to spell a name keeps it; a later type with
the same base — its own or a root's — is refused and records the clash, so
`Gen` can name both types in its log and the schema attaches nothing to it. -/
def codecTable (types : List Expr) (taken0 : List String) : MetaM (List CodecAssign) := do
  let heads := types.filterMap (·.getAppFn.constName?)
  let multi (c : Name) : Bool := (heads.filter (· == c)).length > 1
  let mut taken : List (String × String) := taken0.map fun n => (n, n)
  let mut out : List CodecAssign := []
  for t in types do
    let base := codecBaseName t (multi (t.getAppFn.constName!))
    let tyStr ← ppTypeStr t
    match taken.find? (fun (n, _) => n == "encode" ++ base || n == "decode" ++ base) with
    | some (n, owner) => out := out ++ [⟨t, tyStr, base, some (n, owner)⟩]
    | none =>
      taken := ("encode" ++ base, tyStr) :: ("decode" ++ base, tyStr) :: taken
      out := out ++ [⟨t, tyStr, base, none⟩]
  return out

/-- The types `Gen` derives JSON codecs for, in derivation order: those with
constructors of their own in the roots' and workflows' signatures (a
dependency model's types keep their own codecs, in their own file). The one
collection both `Gen.json` and the schema's codec table start from. -/
def codecTypes (mod : Name) (roots workflows : List Name) : MetaM (List Expr) := do
  let mut s := #[]
  for r in roots do s ← jsonTypes (← getConstInfo r).type s
  for w in workflows do
    for a in (← whnf (← getConstInfo w).type).getAppArgs do s ← jsonTypes a s
  let env ← getEnv
  return s.toList.filter fun t =>
    match t.getAppFn.constName? with
    | some c => match Leanto.declModel env c with
      | some mm => mm == Leanto.targetModel mod
      | none => true
    | none => true

/-- The `codec` field of a type that has a generated JSON codec (`encode<Type>` /
`decode<Type>` under `<module>.json`, the names the printers gave those roots):
the single `codec` object when one instantiation of the type has a codec, and a
`codecs` list — one entry per instantiation that has one, ordered by derived
codec name, each naming its Lean type — when several do. Nothing for a type
without a codec. -/
def codecFields (mod : Name) (c : Name) (table : List CodecAssign)
    (pubs : List (String × List (String × String × List String))) : MetaM (List (String × Json)) := do
  let names (base kind : String) : List (String × Json) :=
    let lean := (mod ++ `json ++ Name.mkSimple (kind ++ base)).toString
    pubs.filterMap fun (code, ps) => (ps.lookup lean).map fun (p, _) => (code, Json.str p)
  let codecOf (base : String) : Option (Json × Json) :=
    let enc := names base "encode"
    let dec := names base "decode"
    if enc.isEmpty || dec.isEmpty then none else some (Json.mkObj enc, Json.mkObj dec)
  -- only what the one table assigns to this head, and only when the printers
  -- actually exported it: a refused (clashing) name, and a name `Gen` never
  -- emitted, attach nothing -- the schema never points at another type's codec
  let mut entries : List (String × String × Json × Json) := []
  for a in table do
    if a.clash.isNone && a.ty.getAppFn.constName? == some c then
      match codecOf a.base with
      | some (enc, dec) => entries := entries ++ [(a.base, a.tyStr, enc, dec)]
      | none => pure ()
  let sorted := entries.mergeSort (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 ≤ b.2.1))
  let mut uniq : List (String × String × Json × Json) := []
  for e in sorted do
    unless uniq.any (·.1 == e.1) do uniq := uniq ++ [e]
  match uniq with
  | [] =>
    -- no collected instantiation has a codec (the collector above leaves out
    -- recursive types): fall back to the plain name, but only when the table
    -- gives that name to no other type
    let plain := codecShort c
    let ownedElsewhere := table.any fun a =>
      a.clash.isNone && a.base == plain && a.ty.getAppFn.constName? != some c
    if ownedElsewhere then pure []
    else match codecOf plain with
    | none => pure []
    | some (enc, dec) => pure [("codec", Json.mkObj [("encode", enc), ("decode", dec)])]
  | [(_, _, enc, dec)] => pure [("codec", Json.mkObj [("encode", enc), ("decode", dec)])]
  | _ => pure [("codecs", Json.arr (uniq.map fun (_, ty, enc, dec) =>
      Json.mkObj [("type", Json.str ty), ("encode", enc), ("decode", dec)]).toArray)]

/-- One user type of the schema. -/
def typeJson (mod : Name) (codes : List String) (c : Name)
    (pubs : List (String × List (String × String × List String))) (table : List CodecAssign := []) : MetaM Json := do
  let some (.inductInfo iv) := (← getEnv).find? c | throwError "{c} is not a type"
  let names := typeNames codes c
  let codec ← codecFields mod c table pubs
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
        unless (← isProp t) || t.isSort do acc ← TypeScript.userTypes t acc
      return ← TypeScript.userTypes res acc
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
    (guarantees : List Guarantee := []) (workflows : List Name := []) :
    MetaM Json := do
  let codes := pubs.map (·.1)
  let roots ← byDecl roots
  let perRoot ← roots.mapM fun r => do forallTelescope (← getConstInfo r).type fun xs res => do
    let mut acc : Array Name := #[]
    for x in xs do
      let t ← inferType x
      unless (← isProp t) || t.isSort do acc ← TypeScript.userTypes t acc
    acc ← TypeScript.userTypes res acc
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
  -- the one codec-name table, over the same collection `Gen` derives from
  -- (roots and workflows), for the types' `codec`/`codecs` fields
  let table ← codecTable (← codecTypes mod roots workflows) (roots.map (·.getString!))
  let tys ← ordered.mapM (fun c => typeJson mod codes c pubs table)
  return Json.mkObj [("schema", toJson 1), ("module", mod.toString),
    ("model", (Leanto.targetModel mod).toString),
    ("targets", Json.arr (codes.map Json.str).toArray),
    ("dependencies", ← dependenciesJson mod roots),
    ("functions", Json.arr fns.toArray),
    ("types", Json.arr tys.toArray)]

/-- The schema as pretty JSON text. -/
def schemaText (mod : Name) (roots : List Name) (pubs : List (String × List (String × String × List String)))
    (guarantees : List Guarantee := []) (workflows : List Name := []) :
    MetaM String := do
  return (← schemaJson mod roots pubs guarantees workflows).pretty ++ "\n"

end Leanto.Schema
