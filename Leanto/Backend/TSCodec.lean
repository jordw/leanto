import Lean
import Leanto.Article
import Leanto.IR
import Leanto.Backend.TS
import Leanto.Backend.TSImports
import Leanto.Backend.Common

/-!
# TypeScript JSON codecs

For every generated type `T` of module `M`, `M.codec.ts` (next to `M.ts`)
exports a `TCodec : rt.Codec<T>` (a function `TCodec(cA, …)` of the codecs
of its parameters for a generic type) and, for a type without parameters,
`encodeT(v: T): rt.Json` and `decodeT(j: unknown): T`. The encoding is
docs/design.md §3.5; the codecs of the builtin types are in the runtime
(`rt.natCodec`, `rt.listCodec(…)`, …). A type with a function field (a
type class record such as `BEq`) has no codec, nor has any type that
contains one.

`generate` is the whole TS output: `TS.generate`'s files and the codec
files, import specifiers in the chosen style (`TSImports.ImportStyle`).
-/

namespace Leanto.Backend.TSCodec

open Lean (Name)
open Leanto.IR
open Leanto.Backend.TS (modulePath relImport jsonString)
open Leanto.Backend.Common (declIdent typeVar fieldId codable params fieldTys)

/-- The codec file of a module, relative to the output root. -/
def codecPath (m : Name) : String :=
  "/".intercalate (m.components.map (·.toString)) ++ ".codec.ts"

structure Ctx where
  module : Name
  /-- Every codable type: its module and TS identifier. -/
  types : Std.HashMap Name (Name × String)
  /-- Codec expressions of the type variables in scope. -/
  vars : List (String × String) := []
  /-- The module: the invariants its decoders check. -/
  mod : Module := default

structure St where
  /-- Types imported from each TS module. -/
  typeImports : Std.HashMap Name (Array String) := {}
  /-- Codecs imported from each codec module. -/
  codecImports : Std.HashMap Name (Array String) := {}
  /-- Functions imported from each module (invariants' checks). -/
  fnImports : Std.HashMap Name (Array String) := {}

abbrev CM := ReaderT Ctx (StateM St)

def importType (n : Name) : CM String := do
  let some (m, id) := (← read).types[n]? | return declIdent (← read).module n
  let ids := (← get).typeImports.getD m #[]
  modify fun st => { st with typeImports := st.typeImports.insert m (ids.push id) }
  return id

def codecRef (n : Name) : CM String := do
  let some (m, id) := (← read).types[n]? | return declIdent (← read).module n ++ "Codec"
  let c := id ++ "Codec"
  if m != (← read).module then
    let ids := (← get).codecImports.getD m #[]
    modify fun st => { st with codecImports := st.codecImports.insert m (ids.push c) }
  return c

/-- A check function of the module (an invariant's), imported from its TS module. -/
def importFn (n : Name) : CM String := do
  let m := (← read).module
  let id := declIdent m n
  let ids := (← get).fnImports.getD m #[]
  modify fun st => { st with fnImports := st.fnImports.insert m (ids.push id) }
  return id

/-- The TS expression of the codec of `t`. -/
partial def codecOf : Ty → CM String
  | .nat => return "rt.natCodec"
  | .int => return "rt.intCodec"
  -- the runtime's constants: no `rt.uintCodec(b)` lookup per call (TS audit #17)
  | .uint b => return if [8, 16, 32, 64].contains b then s!"rt.uint{b}Codec" else s!"rt.uintCodec({b})"
  | .sint b => return if [8, 16, 32, 64].contains b then s!"rt.sint{b}Codec" else s!"rt.sintCodec({b})"
  | .bounded false => return "rt.n53Codec"
  | .bounded true => return "rt.i53Codec"
  | .bool => return "rt.boolCodec"
  | .float => return "rt.floatCodec"
  | .string => return "rt.stringCodec"
  | .char => return "rt.charCodec"
  | .unit => return "rt.unitCodec"
  | .list t | .array t => return s!"rt.listCodec({← codecOf t})"
  | .option t => do
    if t.nullable then return s!"rt.boxedOptionCodec({← codecOf t})"
    return s!"rt.optionCodec({← codecOf t})"
  | .except e a => return s!"rt.exceptCodec({← codecOf e}, {← codecOf a})"
  | .prod a b => return s!"rt.prodCodec({← codecOf a}, {← codecOf b})"
  | .map k .unit => return s!"rt.setCodec({← codecOf k})"
  | .map k v => return s!"rt.mapCodec({← codecOf k}, {← codecOf v})"
  | .tmap k .unit => return s!"rt.treeSetCodec({← codecOf k})"
  | .tmap k v => return s!"rt.treeMapCodec({← codecOf k}, {← codecOf v})"
  | .named n [] => codecRef n
  | .named n as => return s!"{← codecRef n}({", ".intercalate (← as.mapM codecOf)})"
  | .var v => return ((← read).vars.lookup v).getD "undefined"
  | .fn .. | .index | .strBuf => return "undefined"

/-- The TS expression of the codec of `t`, checking what `r` refines
(`Fin`'s bound, `Vector`'s size) when it decodes. -/
partial def codecOfR (r : Refine) (t : Ty) : CM String := do
  match r, t with
  | .plain, t => codecOfT t
  | .fin n, _ => return s!"rt.finCodec({n}n)"
  | .vector n e, .array t => return s!"rt.vectorCodec({← codecOfR e t}, {n})"
  | r, t => codecOfT t (match r with | .args rs => rs | _ => [])
where
  /-- `t`'s codec, its type arguments refined by `rs`. -/
  codecOfT (t : Ty) (rs : List Refine := []) : CM String := do
    let sub (i : Nat) (t : Ty) : CM String := codecOfR (rs.getD i .plain) t
    match t with
    | .list t | .array t => return s!"rt.listCodec({← sub 0 t})"
    | .option t =>
      if t.nullable then return s!"rt.boxedOptionCodec({← sub 0 t})"
      return s!"rt.optionCodec({← sub 0 t})"
    | .except e a => return s!"rt.exceptCodec({← sub 0 e}, {← sub 1 a})"
    | .prod a b => return s!"rt.prodCodec({← sub 0 a}, {← sub 1 b})"
    | .map k .unit => return s!"rt.setCodec({← sub 0 k})"
    | .map k v => return s!"rt.mapCodec({← sub 0 k}, {← sub 1 v})"
    | .tmap k .unit => return s!"rt.treeSetCodec({← sub 0 k})"
    | .tmap k v => return s!"rt.treeMapCodec({← sub 0 k}, {← sub 1 v})"
    | .named n as@(_ :: _) =>
      return s!"{← codecRef n}({", ".intercalate (← as.zipIdx.mapM fun (a, i) => sub i a)})"
    | t => codecOf t

/-- A JSON key as a property name of an object literal: quoted unless it is
the property's own identifier; `__proto__` computed (a literal `"__proto__":`
would set the object's prototype). -/
def keyLit (json k : String) : String :=
  if json == k then k else if json == "__proto__" then s!"[{jsonString json}]" else jsonString json

/-- `key: <encoded v.key>`: the JSON key is Lean's (`Field.jsonKey`), the
property the generated identifier. -/
def encField (f : Field) : CM String := do
  let k := fieldId f.name
  let key := keyLit f.jsonKey k
  match f.ty with
  | .string | .bool | .char => return s!"{key}: v.{k}"
  | t => return s!"{key}: {← codecOf t}.encode(v.{k})"

def decField (f : Field) : CM String := do
  let k := fieldId f.name
  return s!"{k}: rt.decodeField(o, path, {jsonString f.jsonKey}, {← codecOfR f.refine f.ty})"

/-- For each invariant of constructor `ctor` of type `n`, a line at `ind`
that throws unless its check holds of the decoded value `v`. -/
def checkLines (n : Name) (ctor : String) (ind : String) : CM (List String) := do
  ((← read).mod.checksOf n ctor).mapM fun (i, f, as) => do
    let fn ← importFn f
    let args := ", ".intercalate (as.map fun a => s!"v.{fieldId a}")
    return s!"{ind}if (!{fn}({args})) throw new rt.DecodeError(path, {jsonString i.message});\n"

/-- Whether a field of type `t` holds no value that can nest: its codec is
called directly in the `Steps` forms (TS audit #9). -/
def leaf : Ty → Bool
  | .nat | .int | .uint _ | .sint _ | .bounded _ | .bool | .float | .string | .char | .unit => true
  | _ => false

/-- `encField` in `encodeSteps`: a nested value goes to the work stack. -/
def encFieldStep (f : Field) : CM String := do
  if leaf f.ty then return ← encField f
  return s!"{keyLit f.jsonKey (fieldId f.name)}: yield* rt.encodeStep({← codecOf f.ty}, v.{fieldId f.name})"

/-- `decField` in `decodeSteps`. -/
def decFieldStep (f : Field) : CM String := do
  if leaf f.ty then return ← decField f
  return s!"{fieldId f.name}: yield* rt.decodeFieldStep(o, path, {jsonString f.jsonKey}, {← codecOfR f.refine f.ty})"

def obj (fs : List String) : String :=
  if fs.isEmpty then "{}" else s!"\{ {", ".intercalate fs} }"

/-- Whether values of `d` can nest (a field that is not a `leaf`): its codec
then guards the outermost call and has `Steps` forms (TS audit #9). -/
def nests : TypeDecl → Bool
  | .struct _ _ fs => !fs.all (leaf ·.ty)
  | .union _ _ cs => !cs.all (·.fields.all (leaf ·.ty))
  | .enum .. => false

/-- `encode` and `decode` of a declaration, as object members at indentation
`ind`; `self` is the codec itself. A codec of a type that `nests` starts with
`rt.inCodec`'s check (the outermost call goes through
`rt.decodeOutermost`/`rt.encodeOutermost`, which fall back to the work stack
on a value nested deeper than the call stack) and has the `Steps` forms:
the same code, each nested value yielded to the work stack. -/
def members (d : TypeDecl) (name : String) (ind : String) (self : String) : CM String := do
  let guardDec := if nests d then s!"{ind}  if (!rt.inCodec) return rt.decodeOutermost({self}, j, path);\n" else ""
  match d with
  | .struct _ _ fs =>
    let enc ← fs.mapM encField
    let dec ← fs.mapM decField
    let decObj := s!"const o = rt.decodeObject(j, path, {jsonString s!"{Leanto.withArticle name} (an object)"});"
    let encBody := if nests d then s!"rt.inCodec ? ({obj enc}) : rt.encodeOutermost({self}, v)" else s!"({obj enc})"
    -- the invariants (`Fin`/`Vector` bounds are in the field codecs) on the built value
    let chk ← checkLines d.name "" (ind ++ "  ")
    let ret (dec : List String) : String := if chk.isEmpty then s!"{ind}  return {obj dec};\n" else
      s!"{ind}  const v = {obj dec};\n" ++ String.join chk ++ s!"{ind}  return v;\n"
    let plain := s!"{ind}encode: (v): rt.Json => {encBody},\n" ++
      s!"{ind}decode: (j, path = \"$\") => \{\n{guardDec}{ind}  {decObj}\n" ++
      ret dec ++ s!"{ind}},\n"
    if !nests d then return plain
    let encS ← fs.mapM encFieldStep
    let decS ← fs.mapM decFieldStep
    return plain ++ s!"{ind}*encodeSteps(v): rt.Steps<rt.Json> \{\n{ind}  return {obj encS};\n{ind}},\n" ++
      s!"{ind}*decodeSteps(j, path) \{\n{ind}  {decObj}\n" ++ ret decS ++ s!"{ind}},\n"
  | .enum _ cs ts =>
    -- the values are Lean's constructor names (`TS.ctorStr`), as in JSON
    return s!"{ind}encode: (v) => v,\n" ++
      s!"{ind}decode: (j, path = \"$\") => rt.decodeEnum(j, path, {jsonString name}, [{", ".intercalate (cs.map (jsonString ∘ enumTag cs ts))}]),\n"
  | .union _ _ cs =>
    let tags := ", ".intercalate (cs.map (jsonString ·.jsonTag))
    let encSwitch (guard : String) (fld : Field → CM String) : CM String := do
      let encs ← cs.mapM fun c => do
        return s!"{ind}    case {jsonString c.jsonTag}: return {obj (s!"tag: {jsonString c.jsonTag}" :: (← c.fields.mapM fld))};\n"
      return s!"\{\n{guard}{ind}  switch (v.tag) \{\n{String.join encs}{ind}  }\n{ind}},\n"
    let decSwitch (guard : String) (fld : Field → CM String) : CM String := do
      let decs ← cs.mapM fun c => do
        let chk ← checkLines d.name c.name (ind ++ "      ")
        if chk.isEmpty then
          return s!"{ind}    case {jsonString c.jsonTag}: return {obj (s!"tag: {jsonString c.jsonTag}" :: (← c.fields.mapM fld))};\n"
        return s!"{ind}    case {jsonString c.jsonTag}: \{\n" ++
          s!"{ind}      const v = {obj (s!"tag: {jsonString c.jsonTag} as const" :: (← c.fields.mapM fld))};\n" ++
          String.join chk ++ s!"{ind}      return v;\n{ind}    }\n"
      return s!"\{\n{guard}{ind}  const o = rt.decodeObject(j, path, {jsonString s!"{Leanto.withArticle name} (an object with a \"tag\")"});\n" ++
        s!"{ind}  switch (rt.decodeTag(o, path, {jsonString name}, [{tags}])) \{\n{String.join decs}{ind}  }\n{ind}},\n"
    let guardEnc := if nests d then s!"{ind}  if (!rt.inCodec) return rt.encodeOutermost({self}, v);\n" else ""
    let plain := s!"{ind}encode: (v): rt.Json => {← encSwitch guardEnc encField}" ++
      s!"{ind}decode: (j, path = \"$\") => {← decSwitch guardDec decField}"
    if !nests d then return plain
    return plain ++ s!"{ind}*encodeSteps(v): rt.Steps<rt.Json> {← encSwitch "" encFieldStep}" ++
      s!"{ind}*decodeSteps(j, path) {← decSwitch "" decFieldStep}"

partial def mentions (v : String) : Ty → Bool
  | .var w => v == w
  | .list t | .array t | .option t => mentions v t
  | .except a b | .prod a b | .map a b | .tmap a b => mentions v a || mentions v b
  | .named _ as => as.any (mentions v)
  | .fn as r => as.any (mentions v) || mentions v r
  | _ => false

def codecDecl (d : TypeDecl) : CM String := do
  let name ← importType d.name
  let c ← codecRef d.name
  let doc := s!"/** JSON codec of `{name}` (Lean `{d.name}`, docs/design.md §3.5). */\n"
  match params d with
  | [] =>
    let ms ← members d name "  " c
    return doc ++ s!"export const {c}: rt.Codec<{name}> = \{\n{ms}};\n\n" ++
      s!"export function encode{name}(v: {name}): rt.Json \{\n  return {c}.encode(v);\n}\n\n" ++
      s!"/** Throws `rt.DecodeError` (with the JSON path) on malformed input. */\n" ++
      s!"export function decode{name}(j: unknown): {name} \{\n  return {c}.decode(j);\n}\n"
  | ps =>
    let vars := ps.map fun p => (p, "c" ++ typeVar p)
    -- the codec is named `self` where its guard refers to it
    let ms ← withReader ({ · with vars }) (members d name "    " "self")
    let tps := ", ".intercalate (ps.map typeVar)
    let args := ", ".intercalate <| ps.map fun p =>
      let used := (fieldTys d).any (mentions p)
      s!"{if used then "" else "_"}c{typeVar p}: rt.Codec<{typeVar p}>"
    let ty := s!"rt.Codec<{name}<{tps}>>"
    if nests d then
      return doc ++ s!"export function {c}<{tps}>({args}): {ty} \{\n  const self: {ty} = \{\n{ms}  };\n  return self;\n}\n"
    return doc ++ s!"export function {c}<{tps}>({args}): {ty} \{\n  return \{\n{ms}  };\n}\n"

/-- The workflows of `m` a trace recorder is generated for: `@[leanto]`
definitions of type `Leanto.Workflow I S R P A` without parameters, whose
types all have codecs. -/
def workflows (m : Module) (types : Std.HashMap Name (Name × String)) : List (FnDecl × List Ty) :=
  m.fns.filterMap fun f =>
    match f.ret with
    | .named `Leanto.Workflow args =>
      if args.length == 5 && f.exported && f.params.isEmpty && f.typeParams.isEmpty && args.all (codable types.contains) &&
        types.contains `Leanto.Step then some (f, args) else none
    | _ => none

/-- `<f>Recorder()`: a `rt.WorkflowRecorder` of workflow `f` (named `fid` in
`M.ts`), which records the traces `leanto replay` reads (docs/workflows.md). -/
def recorderDecl (f : FnDecl) (fid : String) (args : List Ty) : CM String := do
  let [i, s, r, p, a] := args | return ""
  let step ← codecOf (.named `Leanto.Step [s, r, a])
  return s!"/** A recorder of the workflow `{f.name}`: its `start` and `resume`, recording\n" ++
    s!"every step and response as a trace for `leanto replay` (docs/workflows.md). */\n" ++
    s!"export function {fid}Recorder() \{\n" ++
    s!"  return new rt.WorkflowRecorder({jsonString f.name.toString}, {fid}(), \{\n" ++
    s!"    input: {← codecOf i},\n    step: {step},\n    response: {← codecOf p},\n  });\n}\n"

def printCodecModule (m : Module) (decls : List TypeDecl) (types : Std.HashMap Name (Name × String)) : String :=
  -- the TS names of the module's functions, as TS.generate numbers them
  let order := m.fns.filter (·.exported) ++ m.fns.filter (!·.exported)
  let ids := IR.declIdents (declIdent m.name) id (order.map (·.name))
  let wfs := (workflows m types).map fun (f, args) => (f, ids.getD f.name (declIdent m.name f.name), args)
  let (body, st) := ((do
      let cs ← decls.mapM codecDecl
      let rs ← wfs.mapM fun (f, fid, args) => recorderDecl f fid args
      return cs ++ rs).run { module := m.name, types, mod := m }).run {}
  -- the workflows' functions (recorders) and the invariants' check functions, one import per module
  let fnImports := if wfs.isEmpty then st.fnImports else
    st.fnImports.insert m.name ((st.fnImports.getD m.name #[]) ++ (wfs.map (·.2.1)).toArray)
  let sortIds (ids : Array String) := ids.toList.eraseDups.toArray.qsort (· < ·) |>.toList
  let sorted (h : Std.HashMap Name (Array String)) := h.toList.toArray.qsort (fun a b => a.1.lt b.1) |>.toList
  let typeImps := (sorted st.typeImports).map fun (mod, ids) =>
    s!"import type \{ {", ".intercalate (sortIds ids)} } from \"{relImport m.name (modulePath mod)}\";"
  let codecImps := (sorted st.codecImports).map fun (mod, ids) =>
    s!"import \{ {", ".intercalate (sortIds ids)} } from \"{relImport m.name (codecPath mod)}\";"
  let fnImps := (sorted fnImports).map fun (mod, ids) =>
    s!"import \{ {", ".intercalate (sortIds ids)} } from \"{relImport m.name (modulePath mod)}\";"
  let imps := typeImps ++ fnImps ++ codecImps
  s!"// @generated by leanto from `{m.name}`: JSON codecs (docs/design.md §3.5). Do not edit.\n" ++
  s!"import * as rt from \"{relImport m.name "runtime.ts"}\";\n" ++
  "\n".intercalate imps ++ (if imps.isEmpty then "" else "\n") ++
  "\n" ++ "\n".intercalate body

/-- The types that get a codec, with their module and TS identifier. `mods` are
as `TS.generate` sees them (`TS.renameTyVars`). -/
def codecTypes (mods : Array Module) : Std.HashMap Name (Name × String) := Id.run do
  -- the same type identifiers as `TS.generate`'s
  let tids := Common.typeIdents mods
  let all := mods.toList.flatMap fun m => m.types.map (m.name, ·)
  -- drop types with function fields, then whatever contains a dropped type
  let mut ok : Std.HashSet Name := Std.HashSet.ofList (IR.codecCandidates mods)
  let mut changed := true
  while changed do
    changed := false
    for (_, d) in all do
      if ok.contains d.name && !(fieldTys d).all (codable ok.contains) then
        ok := ok.erase d.name
        changed := true
  return Std.HashMap.ofList <|
    all.filter (ok.contains ·.2.name) |>.map fun (m, d) => (d.name, (m, tids.getD d.name (declIdent m d.name)))

/-- The codec files of `mods`: one per module that has a codable type. -/
def codecFiles (mods : Array Module) : Array (String × String) := Id.run do
  let mods := TS.renameTyVars mods
  let types := codecTypes mods
  let mut out := #[]
  for m in mods do
    let decls := m.types.filter (types.contains ·.name)
    unless decls.isEmpty && (workflows m types).isEmpty do
      out := out.push (codecPath m.name, printCodecModule m decls types)
  return out

/-- All TypeScript files: (root-relative path, contents). -/
def generate (mods : Array Module) (style : TSImports.ImportStyle := .ts) (codecs := true) :
    Array (String × String) :=
  let files := TS.generate mods ++ (if codecs then codecFiles mods else #[])
  files.map fun (p, src) => (p, if p.endsWith ".ts" then TSImports.restyleImports style src else src)

end Leanto.Backend.TSCodec
