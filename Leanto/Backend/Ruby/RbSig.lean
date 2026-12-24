import Leanto.Backend.Ruby.RbOps
import Leanto.Backend.Ruby.RbPrint
/-!
# The signatures of the Ruby, in RBS

`sig/<path>.rbs` for each module: what `Leanto/Backend/Ruby/RbPrint.lean` writes, as types. Its types are classes (a
structure, a constructor of a union; each with a reader for each field, the constructor and `with`), a
module that its constructors' classes include (a union), and a type alias of symbols (an enum); and its
public functions. What it uses of the runtime is in `sig/rt.rbs` (Leanto/Backend/Ruby/rt.rbs).

The types are the ones the printer checks: an option that is not `nil` or the value itself is `Rt::Some`,
a list is `Rt::Cons` or `nil`, a map `Rt::Node` or `nil`.
-/
namespace Leanto.Backend.Ruby
open Lean Meta Leanto.Frontend Leanto.Verification Leanto.Core
open Leanto.Backend.Go (cap)

/-- The name of a type parameter, which in RBS starts with a capital. -/
def sigVar (n : Name) : String := cap (TypeScript.tyVar n)

/-- `t?`, with brackets where it needs them. -/
def sigOpt (t : String) : String := if t.any (fun c => c == ' ' || c == '|') && !t.startsWith "(" then s!"({t})?" else t ++ "?"

def rtName (n : String) : String := s!"::Leanto::Rt::{n}"

/-- The RBS type of values of the Lean type `t`. `ns`: the Ruby module that the user's types are in, as `::A::B`. -/
partial def sigType (st : St) (ns : String) (t : Expr) (mirrors : List Name := []) : MetaM String := do
  let t ← whnfR (noId t)
  let args := t.getAppArgs
  let sub (e : Expr) := sigType st ns e mirrors
  if t.isForall then
    return ← forallTelescope t fun xs b => do
      return s!"^({", ".intercalate (← xs.toList.mapM fun x => do sub (← inferType x))}) -> {← sub b}"
  match t.getAppFn.constName? with
  | some ``Nat | some ``Int | some ``UInt64 | some ``UInt8 | some ``UInt16 | some ``UInt32 | some ``Char => return "::Integer"
  | some ``String => return "::String"
  | some ``Bool => return "bool"
  | some ``List => return s!"{rtName "Cons"}[{← sub args[0]!}]?"
  | some ``Array => return s!"::Array[{← sub args[0]!}]"
  | some ``Option =>
    if ← nullable args[0]! then return s!"{rtName "Some"}[{← sub args[0]!}]?" else return sigOpt (← sub args[0]!)
  | some ``Prod => return s!"[{← sub args[0]!}, {← sub args[1]!}]"
  | some ``Map => return s!"{rtName "Node"}[{← sub args[0]!}, {← sub args[1]!}]?"
  | some ``Set => return s!"{rtName "Set"}[{← sub args[0]!}]"
  | some c =>
    let targs ← typeArgs t
    let enum := match st.types.find? (·.lean.isAppOf c) with | some ti => (TypeScript.shapeOf ti matches .enum) | none => false
    let n := if enum then ns ++ "::" ++ snake c.getString! else ns ++ "::" ++ typeName c.getString! ++ (if mirrors.contains c then "Core" else "")
    if targs.isEmpty then return n
    return s!"{n}[{", ".intercalate (← targs.mapM sub)}]"
  | none =>
    if t.isFVar then return sigVar (← t.fvarId!.getUserName)
    throwError "no RBS type for{indentExpr t}"

/-- The host (boundary) RBS type: lists are arrays, options are plain
nullable, mirrored records keep their host name. -/
partial def sigHostType (st : St) (ns : String) (t : Expr) (mirrors : List Name) : MetaM String := do
  let t ← whnfR (noId t)
  let args := t.getAppArgs
  let sub (e : Expr) := sigHostType st ns e mirrors
  if t.isForall then
    return ← forallTelescope t fun xs b => do
      return s!"^({", ".intercalate (← xs.toList.mapM fun x => do sub (← inferType x))}) -> {← sub b}"
  match t.getAppFn.constName? with
  | some ``Nat | some ``Int | some ``UInt64 | some ``UInt8 | some ``UInt16 | some ``UInt32 | some ``Char => return "::Integer"
  | some ``String => return "::String"
  | some ``Bool => return "bool"
  | some ``List => return s!"::Array[{← sub args[0]!}]"
  | some ``Array => return s!"::Array[{← sub args[0]!}]"
  | some ``Option =>
    -- an option of an option or a map is a `Some` box, as in the core; a list is an array here
    let a ← whnf args[0]!
    if a.isAppOf ``Option || a.isAppOf ``Map then return s!"{rtName "Some"}[{← sub args[0]!}]?" else return sigOpt (← sub args[0]!)
  | some ``Prod => return s!"[{← sub args[0]!}, {← sub args[1]!}]"
  | some ``Map | some ``Set => sigType st ns t mirrors
  | some c =>
    let targs ← typeArgs t
    let enum := match st.types.find? (·.lean.isAppOf c) with | some ti => (TypeScript.shapeOf ti matches .enum) | none => false
    let n := if enum then ns ++ "::" ++ snake c.getString! else ns ++ "::" ++ typeName c.getString!
    if targs.isEmpty then return n
    return s!"{n}[{", ".intercalate (← targs.mapM sub)}]"
  | none =>
    if t.isFVar then return sigVar (← t.fvarId!.getUserName)
    throwError "no RBS host type for{indentExpr t}"

/-- The type parameters that the expressions mention, each once. -/
def sigParams (es : List Expr) : MetaM (List String) := do
  let mut out : List String := []
  for e in es do
    for v in (collectFVars {} (noId (← instantiateMVars e))).fvarIds do
      if (← whnf (← inferType (.fvar v))).isSort then
        let n := sigVar (← v.getUserName)
        unless out.contains n do out := out ++ [n]
  return out

def comment (ls : List String) : List String := ls.map fun l => if l.isEmpty then "#" else s!"# {l}"
def indent (b : List String) : List String := b.map fun l => if l.isEmpty then l else "  " ++ l

/-- `[A, B]`, or nothing. -/
def brackets (ps : List String) : String := if ps.isEmpty then "" else s!"[{", ".intercalate ps}]"

/-- The declaration of a user's type. -/
def sigDecl (st : St) (ns : String) (c : Name) (mirrors : List Name := []) (host : Bool := false) : MetaM (List String) := do
  let some (.inductInfo iv) := (← getEnv).find? c | throwError "{c}"
  let some ti := st.types.find? (·.lean.isAppOf c) | return []
  let params ← forallBoundedTelescope iv.type iv.numParams fun xs _ => do
    (← xs.toList.filterM fun x => return (← inferType x).isSort).mapM fun x => return sigVar (← x.fvarId!.getUserName)
  let ps := brackets params
  let n := typeName c.getString! ++ (if host then "" else if mirrors.contains c then "Core" else "")
  let me := ns ++ "::" ++ n ++ ps
  let ctors ← iv.ctors.zip ti.ctors |>.mapM fun (cn, (name, fs)) => do
    forallTelescope (← inferType (← mkConstWithFreshMVarLevels cn)) fun ys _ => do
      let ts ← (← _root_.Leanto.Frontend.dataOf cn (ys.toList.drop iv.numParams)).mapM fun y => do if host then sigHostType st ns (← inferType y) mirrors else sigType st ns (← inferType y) mirrors
      return (name, (fs.zip ts).map fun ((f, _), t) => (fieldName f, t))
  let record (cls : String) (copy : Bool) (fs : List (String × String)) (more : List String) : List String :=
    [s!"class {cls}{ps} < {rtName "Record"}"] ++ indent (more ++
      (fs.map fun (f, t) => s!"attr_reader {f}: {t}") ++
      (if fs.isEmpty then [] else
        [s!"def initialize: ({", ".intercalate (fs.map (·.2))}) -> void"] ++
        (if copy then [s!"def with: ({", ".intercalate (fs.map fun (f, t) => s!"?{f}: {t}")}) -> instance"] else []))) ++ ["end"]
  match TypeScript.shapeOf ti with
  | .enum =>
    let cs := ti.ctors.map (snake ·.1)
    return [s!"type {snake c.getString!}{ps} = {" | ".intercalate (cs.map (":" ++ ·))}", "", s!"module {n}", "  VALUES: ::Array[::Symbol]", "end"]
  | .struct => return record n true ctors.head!.2 []
  | _ =>
    let cs := ctors.map fun (k, fs) => record (constant k) false fs [s!"include {me}"]
    return [s!"module {n}{ps}"] ++ indent ([""].intercalate cs) ++ ["end"]

/-- The signature file of a module: its types and the public functions `pub`, as `moduleTexts` gives them. -/
def moduleSig (st : St) (roots : List Name) (modName : String) (pub : List (Fn × String)) : MetaM String := do
  let ns := "::" ++ modName
  let isExpB (f : Fn) : Bool := st.plain.toList.any fun (l, n) => n == f.name && roots.contains l
  let expSigTysB : List Ty := st.fns.toList.filter isExpB |>.flatMap fun f => f.sig.1 ++ [f.sig.2]
  let allTysB := TypeScript.walkTysB st expSigTysB
  -- the same as the Ruby's (RbPrint.moduleText), generic types' bases included
  let mirrorsB0 := TypeScript.mirrorLabelsB st allTysB expSigTysB
  let mirrorsB := mirrorsB0 ++ (TypeScript.mirrorBaseConstsB st allTysB mirrorsB0 (TypeScript.untwinnedSigTys st isExpB)).map (·.toString)
  let mirrorNamesB : List Name := mirrorsB.filterMap fun l =>
    ((TypeScript.tyInfoOfB st l).bind fun ti => ti.lean.getAppFn.constName?) <|>
    ((st.types.find? fun ti => ti.lean.getAppFn.constName?.map (·.toString) == some l).bind fun ti => ti.lean.getAppFn.constName?)
  -- a type with a host twin prints as `<Name>Core`, its twin under its name
  let mirrorNamesB := mirrorNamesB ++ (st.twinTypes ++ st.coreTypes).eraseDups.filter (!mirrorNamesB.contains ·)
  let wrappedB : List String := (st.fns.toList.filter fun f =>
    isExpB f && (f.sig.1 ++ [f.sig.2]).any (TypeScript.needsConvB st allTysB mirrorsB)).map (·.name)
  -- roots whose core is also public in the Ruby (wrapped, or shared with a
  -- checked wrapper): the core layer other models call (models item 7)
  let progB : Prog := st.fns.toList.map fun f => (f.name, f.params, f.code)
  let callsB := ((ToJS.toJS (TypeScript.cfgOf st) progB).getD []).flatMap fun (_, fn) => fn.body.flatMap called
  let sharedB : List String := (st.fns.toList.filter fun f =>
    isExpB f && !wrappedB.contains f.name && callsB.contains f.name).map (·.name)
  let types ← usedTypes st
  let mut decls : List (List String) := []
  for c in types do
    let d ← sigDecl st ns c mirrorNamesB false
    unless d.isEmpty do decls := decls ++ [comment (← TypeScript.docOf c) ++ d]
    if mirrorNamesB.contains c && !st.twinTypes.contains c then
      let md ← sigDecl st ns c mirrorNamesB true
      unless md.isEmpty do decls := decls ++ [md]
  let mut fns : List (List String) := []
  for (f, n) in pub do
    let sig : String ← lambdaTelescope f.lean fun xs b => do
      unless xs.size == f.params.length do throwError "{f.name}: {xs.size} arguments for {f.params.length} parameters"
      let ts ← xs.toList.mapM fun x => do inferType x
      let r ← inferType b
      let vars ← sigParams (r :: ts)
      let ps ← ts.mapM fun t => if wrappedB.contains f.name then sigHostType st ns t mirrorNamesB else sigType st ns t mirrorNamesB
      let rt ← if wrappedB.contains f.name then sigHostType st ns r mirrorNamesB else sigType st ns r mirrorNamesB
      let core : List String ←
        if wrappedB.contains f.name || sharedB.contains f.name then (do
          let psC ← ts.mapM fun t => sigType st ns t mirrorNamesB
          let rtC ← sigType st ns r mirrorNamesB
          pure [s!"def self.unchecked_{n}: {brackets vars}{if vars.isEmpty then "" else " "}({", ".intercalate psC}) -> {rtC}"])
        else pure []
      return "\n".intercalate (s!"def self.{n}: {brackets vars}{if vars.isEmpty then "" else " "}({", ".intercalate ps}) -> {rt}" :: core)
    fns := fns ++ [comment (← TypeScript.fnDoc st roots f) ++ [sig]]
  let body := [["Rt: singleton(::Leanto::Rt)"]] ++ decls ++ [fns.flatten]
  let sep (ls : List (List String)) : List String := [""].intercalate (ls.filter (!·.isEmpty))
  let wrapped := (modName.splitOn "::").foldr (fun m b => s!"module {m}" :: indent b ++ ["end"]) (sep body)
  return "\n".intercalate (["# Generated by leanto. Do not edit.", ""] ++ wrapped ++ [""])

open Elab Command in
/-- `#small_rb "file.rb" f g`: prove `f`, `g` and what they call, Lean to Ruby, and write the Ruby, and its signatures in `sig/` beside it. -/
elab "#small_rb " file:str ids:ident+ : command => liftTermElabM <| (withTheReader Core.Context ({ · with maxHeartbeats := 2000000 * 1000 }) : TermElabM Unit → TermElabM Unit) do
  let roots ← ids.toList.mapM fun i => realizeGlobalConstNoOverloadWithInfo i.raw
  let st ← translateAll roots true
  let path : System.FilePath := file.getString
  let mod := constant (path.fileStem.getD "generated")
  let (text, pub) ← moduleTexts st roots mod
  let sig ← moduleSig st roots mod pub
  let base := roots.head! ++ `rbModule
  proveAll base st false
  let thms ← TypeScript.proveLang ``rbLang ``rbOK `ruby (TypeScript.cfgOf st) base st roots
  if let some d := path.parent then IO.FS.createDirAll d
  IO.FS.writeFile path text
  let sigPath := (path.parent.getD ".") / "sig" / s!"{path.fileStem.getD "generated"}.rbs"
  IO.FS.createDirAll (sigPath.parent.getD ".")
  IO.FS.writeFile sigPath sig
  logInfo m!"proved from Lean to Ruby, {st.fns.size} functions: {thms}"

end Leanto.Backend.Ruby
