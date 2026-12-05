import Lean
import Leanto.IR
import Leanto.Backend.TS
import Leanto.Backend.TSImports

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
open Leanto.Backend.TS (declIdent modulePath relImport typeVar fieldId jsonString)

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

/-- Whether values of `t` have a JSON encoding (given the codable types). -/
def codable (ok : Name → Bool) : Ty → Bool := Ty.codable ok

/-- The TS expression of the codec of `t`. -/
partial def codecOf : Ty → CM String
  | .nat => return "rt.natCodec"
  | .int => return "rt.intCodec"
  | .uint b => return s!"rt.uintCodec({b})"
  | .bounded false => return "rt.n53Codec"
  | .bounded true => return "rt.i53Codec"
  | .bool => return "rt.boolCodec"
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
    | .named n as@(_ :: _) =>
      return s!"{← codecRef n}({", ".intercalate (← as.zipIdx.mapM fun (a, i) => sub i a)})"
    | t => codecOf t

/-- `key: <encoded v.key>` -/
def encField (f : Field) : CM String := do
  let k := fieldId f.name
  -- the JSON key, Lean's name (`get?`), where the property is `get_`
  let jk := if f.jsonKey == k then k else jsonString f.jsonKey
  match f.ty with
  | .string | .bool | .char => return s!"{jk}: v.{k}"
  | t => return s!"{jk}: {← codecOf t}.encode(v.{k})"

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

def obj (fs : List String) : String :=
  if fs.isEmpty then "{}" else s!"\{ {", ".intercalate fs} }"

/-- `encode` and `decode` of a declaration, as object members at indentation `ind`. -/
def members (d : TypeDecl) (name : String) (ind : String) : CM String := do
  match d with
  | .struct _ _ fs =>
    let enc ← fs.mapM encField
    let dec ← fs.mapM decField
    let chk ← checkLines d.name "" (ind ++ "  ")
    let ret := if chk.isEmpty then s!"{ind}  return {obj dec};\n" else
      s!"{ind}  const v = {obj dec};\n" ++ String.join chk ++ s!"{ind}  return v;\n"
    return s!"{ind}encode: (v): rt.Json => ({obj enc}),\n" ++
      s!"{ind}decode: (j, path = \"$\") => \{\n{ind}  const o = rt.decodeObject(j, path, {jsonString s!"a {name} (an object)"});\n" ++
      ret ++ s!"{ind}},\n"
  | .enum _ cs ts =>
    return s!"{ind}encode: (v) => v,\n" ++
      s!"{ind}decode: (j, path = \"$\") => rt.decodeEnum(j, path, {jsonString name}, [{", ".intercalate (cs.map (jsonString ∘ enumTag cs ts))}]),\n"
  | .union _ _ cs =>
    let encs ← cs.mapM fun c => do
      return s!"{ind}    case {jsonString c.jsonTag}: return {obj (s!"tag: {jsonString c.jsonTag}" :: (← c.fields.mapM encField))};\n"
    let decs ← cs.mapM fun c => do
      let chk ← checkLines d.name c.name (ind ++ "      ")
      if chk.isEmpty then
        return s!"{ind}    case {jsonString c.jsonTag}: return {obj (s!"tag: {jsonString c.jsonTag}" :: (← c.fields.mapM decField))};\n"
      return s!"{ind}    case {jsonString c.jsonTag}: \{\n" ++
        s!"{ind}      const v = {obj (s!"tag: {jsonString c.jsonTag} as const" :: (← c.fields.mapM decField))};\n" ++
        String.join chk ++ s!"{ind}      return v;\n{ind}    }\n"
    let tags := ", ".intercalate (cs.map (jsonString ·.jsonTag))
    return s!"{ind}encode: (v): rt.Json => \{\n{ind}  switch (v.tag) \{\n{String.join encs}{ind}  }\n{ind}},\n" ++
      s!"{ind}decode: (j, path = \"$\") => \{\n{ind}  const o = rt.decodeObject(j, path, {jsonString s!"a {name} (an object with a \"tag\")"});\n" ++
      s!"{ind}  switch (rt.decodeTag(o, path, {jsonString name}, [{tags}])) \{\n{String.join decs}{ind}  }\n{ind}},\n"

def params : TypeDecl → List String
  | .struct _ ps _ | .union _ ps _ => ps
  | .enum .. => []

def fieldTys : TypeDecl → List Ty
  | .struct _ _ fs => fs.map (·.ty)
  | .union _ _ cs => cs.flatMap (·.fields.map (·.ty))
  | .enum .. => []

partial def mentions (v : String) : Ty → Bool
  | .var w => v == w
  | .list t | .array t | .option t => mentions v t
  | .except a b | .prod a b | .map a b => mentions v a || mentions v b
  | .named _ as => as.any (mentions v)
  | .fn as r => as.any (mentions v) || mentions v r
  | _ => false

def codecDecl (d : TypeDecl) : CM String := do
  let name ← importType d.name
  let c ← codecRef d.name
  let doc := s!"/** JSON codec of `{name}` (Lean `{d.name}`, docs/design.md §3.5). */\n"
  match params d with
  | [] =>
    let ms ← members d name "  "
    return doc ++ s!"export const {c}: rt.Codec<{name}> = \{\n{ms}};\n\n" ++
      s!"export function encode{name}(v: {name}): rt.Json \{\n  return {c}.encode(v);\n}\n\n" ++
      s!"/** Throws `rt.DecodeError` (with the JSON path) on malformed input. */\n" ++
      s!"export function decode{name}(j: unknown): {name} \{\n  return {c}.decode(j);\n}\n"
  | ps =>
    let vars := ps.map fun p => (p, "c" ++ typeVar p)
    let ms ← withReader ({ · with vars }) (members d name "    ")
    let tps := ", ".intercalate (ps.map typeVar)
    let args := ", ".intercalate <| ps.map fun p =>
      let used := (fieldTys d).any (mentions p)
      s!"{if used then "" else "_"}c{typeVar p}: rt.Codec<{typeVar p}>"
    return doc ++ s!"export function {c}<{tps}>({args}): rt.Codec<{name}<{tps}>> \{\n  return \{\n{ms}  };\n}\n"

def printCodecModule (m : Module) (decls : List TypeDecl) (types : Std.HashMap Name (Name × String)) : String :=
  let (body, st) := ((decls.mapM codecDecl).run { module := m.name, types, mod := m }).run {}
  let sortIds (ids : Array String) := ids.toList.eraseDups.toArray.qsort (· < ·) |>.toList
  let sorted (h : Std.HashMap Name (Array String)) := h.toList.toArray.qsort (fun a b => a.1.lt b.1) |>.toList
  let typeImps := (sorted st.typeImports).map fun (mod, ids) =>
    s!"import type \{ {", ".intercalate (sortIds ids)} } from \"{relImport m.name (modulePath mod)}\";"
  let codecImps := (sorted st.codecImports).map fun (mod, ids) =>
    s!"import \{ {", ".intercalate (sortIds ids)} } from \"{relImport m.name (codecPath mod)}\";"
  let fnImps := (sorted st.fnImports).map fun (mod, ids) =>
    s!"import \{ {", ".intercalate (sortIds ids)} } from \"{relImport m.name (modulePath mod)}\";"
  s!"// @generated by leanto from `{m.name}`: JSON codecs (docs/design.md §3.5). Do not edit.\n" ++
  s!"import * as rt from \"{relImport m.name "runtime.ts"}\";\n" ++
  "\n".intercalate (typeImps ++ fnImps ++ codecImps) ++ (if typeImps.isEmpty && codecImps.isEmpty && fnImps.isEmpty then "" else "\n") ++
  "\n" ++ "\n".intercalate body

/-- The codec files of `mods`: one per module that has a codable type. -/
def codecFiles (mods : Array Module) : Array (String × String) := Id.run do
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
  let types : Std.HashMap Name (Name × String) := Std.HashMap.ofList <|
    all.filter (ok.contains ·.2.name) |>.map fun (m, d) => (d.name, (m, declIdent m d.name))
  let mut out := #[]
  for m in mods do
    let decls := m.types.filter (ok.contains ·.name)
    unless decls.isEmpty do
      out := out.push (codecPath m.name, printCodecModule m decls types)
  return out

/-- All TypeScript files: (root-relative path, contents). -/
def generate (mods : Array Module) (style : TSImports.ImportStyle := .ts) (codecs := true) :
    Array (String × String) :=
  let files := TS.generate mods ++ (if codecs then codecFiles mods else #[])
  files.map fun (p, src) => (p, if p.endsWith ".ts" then TSImports.restyleImports style src else src)

end Leanto.Backend.TSCodec
