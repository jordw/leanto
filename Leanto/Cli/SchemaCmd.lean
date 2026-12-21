import Lean
import Leanto.Attr

/-!
# `leanto schema diff` and `leanto api` (models items 5 and 6)

`leanto schema diff <old> <new>`: compare two `--emit-schema` files. Removed
or renamed operations, types, fields or variants, a changed parameter list,
type, passing convention or generated name, an added record field or union
variant (host code builds and matches those), a removed target, and a
guarantee that is no longer proved are incompatible (exit 1); added
operations, types, targets and guarantees are compatible (exit 0). One change per line, incompatible first.

`leanto api <schema.json>`: each operation's inputs, output, guarantees
(doc comments) and targets, as plain text.
-/
namespace Leanto.Cli.SchemaCmd

open Lean

/-- Object lookup in a schema JSON. -/
def objGet (j : Json) (k : String) : Option Json :=
  match j.getObjVal? k with | .ok v => some v | .error _ => none

/-- A JSON field as a string ("" when absent or not a string). -/
def strGet (j : Json) (k : String) : String :=
  match objGet j k with | some (.str s) => s | _ => ""

/-- A JSON string array, as strings. -/
def strArr (j : Json) : List String :=
  match j with
  | .arr xs => xs.toList.filterMap fun x => match x with | .str s => some s | _ => none
  | _ => []

/-- The objects of a JSON array field. -/
def objsOf (j : Json) (k : String) : List Json :=
  match objGet j k with
  | some (.arr xs) => xs.toList
  | _ => []

/-- Whether two schema JSON values are the same (by their compact text). -/
def sameJson (a b : Json) : Bool := a.compress == b.compress

/-- A schema type as plain text: `"nat"` is `Nat`, `{"list": T}` is `List T`,
`{"ref": "X"}` is `X`. -/
partial def tyText : Json → String
  | .str s => match s with
      | "nat" => "Nat" | "int" => "Int" | "string" => "String" | "bool" => "Bool"
      | "u8" => "UInt8" | "u16" => "UInt16" | "u32" => "UInt32" | "u64" => "UInt64"
      | _ => s
  | .obj fields =>
    let m := fields.toList
    let get (k : String) : Json := (m.lookup k).getD (.str "?")
    let one (k : String) : String := tyText (get k)
    -- `head` none: a pair, `(A × B)`; else that type applied, `Map K V`
    let two (k : String) (head : Option String := none) : String :=
      let arg (s : String) : String := if s.contains ' ' && !s.startsWith "(" then s!"({s})" else s
      match get k with
      | .arr xs => match xs.toList with
          | a :: b :: _ => match head with
            | none => s!"({tyText a} × {tyText b})"
            | some h => s!"{h} {arg (tyText a)} {arg (tyText b)}"
          | _ => "?"
      | other => tyText other
    if m.any (·.1 == "ref") then strGet (.obj fields) "ref"
    else if m.any (·.1 == "list") then s!"List {one "list"}"
    else if m.any (·.1 == "array") then s!"Array {one "array"}"
    else if m.any (·.1 == "option") then s!"Option {one "option"}"
    else if m.any (·.1 == "set") then s!"Set {one "set"}"
    else if m.any (·.1 == "pair") then two "pair"
    else if m.any (·.1 == "except") then two "except" (some "Except")
    else if m.any (·.1 == "map") then two "map" (some "Map")
    else if m.any (·.1 == "param") then strGet (.obj fields) "param"
    else "?"
  | _ => "?"

/-- The per-language names of an object (`names` / `pass`), as (lang, value). -/
def langVals (j : Json) (k : String) : List (String × Json) :=
  match objGet j k with
  | some (.obj fields) => fields.toList
  | _ => []

/-- Incompatible changes of generated names (per language) between two schema
objects that both carry `what` (for the message). New languages are additions. -/
def nameDiffs (what : String) (o n : Json) (bad good : List String) : List String × List String := Id.run do
  let mut bad := bad
  let mut good := good
  for (lang, v) in langVals o "names" do
    match (langVals n "names").lookup lang with
    | none => bad := bad ++ [s!"incompatible: {what} has no generated name in {lang} anymore"]
    | some v' => unless sameJson v v' do
        bad := bad ++ [s!"incompatible: generated name of {what} in {lang} changed from {v.compress} to {v'.compress}"]
  for (lang, _) in langVals n "names" do
    unless (langVals o "names").any (·.1 == lang) do
      good := good ++ [s!"compatible: {what} gained a generated name in {lang}"]
  return (bad, good)

/-- Field-by-field comparison shared by records and variants: removed,
changed and added fields are all incompatible. Host code builds these values
(a TypeScript object literal, a Rust struct literal, a Java record's
constructor), so a new field breaks it as surely as a removed one. -/
def fieldDiffs (what : String) (ofs nfs : List Json) (bad good : List String) : List String × List String := Id.run do
  let mut bad := bad
  let mut good := good
  for f in ofs do
    let fname := strGet f "name"
    match nfs.find? (fun g => strGet g "name" == fname) with
    | none => bad := bad ++ [s!"incompatible: removed field {what}.{fname}"]
    | some g =>
      match objGet f "type", objGet g "type" with
      | some t, some t' =>
        unless sameJson t t' do
          bad := bad ++ [s!"incompatible: field {what}.{fname} changed type from {tyText t} to {tyText t'}"]
      | _, _ => pure ()
      let (b, g) := nameDiffs s!"field {what}.{fname}" f g bad good
      bad := b; good := g
  for g in nfs do
    unless ofs.any (fun f => strGet f "name" == strGet g "name") do
      bad := bad ++ [s!"incompatible: added field {what}.{strGet g "name"} (host code that builds {what} must set it)"]
  -- the order of the fields both have: a Java record, a Python dataclass, a Ruby `new`
  -- take them by position, so a swap of two of one type compiles and is wrong
  let oNames := (ofs.map (strGet · "name")).filter fun x => nfs.any (strGet · "name" == x)
  let nNames := (nfs.map (strGet · "name")).filter fun x => ofs.any (strGet · "name" == x)
  if oNames != nNames then
    bad := bad ++ [s!"incompatible: the fields of {what} changed order, from {", ".intercalate oNames} to {", ".intercalate nNames} (host code that builds {what} by position breaks)"]
  return (bad, good)

/-- The diff of two schemas: (incompatible lines, compatible lines). -/
def diffSchemas (o n : Json) : List String × List String := Id.run do
  let mut bad : List String := []
  let mut good : List String := []
  if strGet o "model" != "" && strGet o "model" != strGet n "model" then
    bad := bad ++ [s!"incompatible: model changed from {strGet o "model"} to {strGet n "model"}"]
  let oTargets := strArr (objGet o "targets" |>.getD (.arr #[]))
  let nTargets := strArr (objGet n "targets" |>.getD (.arr #[]))
  for t in oTargets do
    unless nTargets.contains t do
      bad := bad ++ [s!"incompatible: removed target {t}"]
  for t in nTargets do
    unless oTargets.contains t do
      good := good ++ [s!"compatible: added target {t}"]
  -- operations
  let ofs := objsOf o "functions"
  let nfs := objsOf n "functions"
  for f in ofs do
    let lean := strGet f "lean"
    match nfs.find? (fun g => strGet g "lean" == lean) with
    | none => bad := bad ++ [s!"incompatible: removed operation {lean}"]
    | some g =>
      let ops_ := objsOf f "params"
      let nps := objsOf g "params"
      if ops_.length != nps.length then
        bad := bad ++ [s!"incompatible: operation {lean} changed its parameter list ({ops_.length} parameters became {nps.length})"]
      for ((p, q), i) in (ops_.zip nps).zipIdx do
        if strGet p "name" != strGet q "name" then
          bad := bad ++ [s!"incompatible: operation {lean} renamed parameter {i + 1} from {strGet p "name"} to {strGet q "name"}"]
        match objGet p "type", objGet q "type" with
        | some t, some t' =>
          unless sameJson t t' do
            bad := bad ++ [s!"incompatible: operation {lean} parameter {strGet p "name"} changed type from {tyText t} to {tyText t'}"]
        | _, _ => pure ()
        for (lang, v) in langVals p "pass" do
          match (langVals q "pass").lookup lang with
          | none => bad := bad ++ [s!"incompatible: operation {lean} parameter {strGet p "name"} lost its {lang} passing convention"]
          | some v' =>
            unless sameJson v v' do
              bad := bad ++ [s!"incompatible: operation {lean} parameter {strGet p "name"} changed its {lang} passing convention from {v.compress} to {v'.compress}"]
      match objGet f "returns", objGet g "returns" with
      | some t, some t' =>
        unless sameJson t t' do
          bad := bad ++ [s!"incompatible: operation {lean} changed its result type from {tyText t} to {tyText t'}"]
      | _, _ => pure ()
      let (b, gd) := nameDiffs s!"operation {lean}" f g bad good
      bad := b; good := gd
      -- the guarantees are part of the contract: one that is no longer
      -- proved (gone, or now tested only) weakens it
      let proved (j : Json) : List String := (objsOf j "guarantees").map (strGet · "name")
      let tested (j : Json) : List String := (objsOf j "testedOnly").map (strGet · "name")
      for spec in proved f do
        unless (proved g).contains spec do
          if (tested g).contains spec then
            bad := bad ++ [s!"incompatible: operation {lean} guarantee {spec} is no longer proved (tested only)"]
          else
            bad := bad ++ [s!"incompatible: operation {lean} lost guarantee {spec}"]
      for spec in proved g do
        unless (proved f).contains spec do
          good := good ++ [s!"compatible: operation {lean} gained guarantee {spec}"]
  for g in nfs do
    unless ofs.any (fun f => strGet f "lean" == strGet g "lean") do
      good := good ++ [s!"compatible: added operation {strGet g "lean"}"]
  -- types
  let ots := objsOf o "types"
  let nts := objsOf n "types"
  for t in ots do
    let lean := strGet t "lean"
    match nts.find? (fun g => strGet g "lean" == lean) with
    | none => bad := bad ++ [s!"incompatible: removed type {lean}"]
    | some g =>
      if strGet t "kind" != strGet g "kind" then
        bad := bad ++ [s!"incompatible: type {lean} changed kind from {strGet t "kind"} to {strGet g "kind"}"]
      let (b, gd) := fieldDiffs lean (objsOf t "fields") (objsOf g "fields") bad good
      bad := b; good := gd
      let ovs := objsOf t "variants"
      let nvs := objsOf g "variants"
      for v in ovs do
        let vname := strGet v "name"
        match nvs.find? (fun w => strGet w "name" == vname) with
        | none => bad := bad ++ [s!"incompatible: removed variant {lean}.{vname}"]
        | some w =>
          let (b, gd) := fieldDiffs s!"{lean}.{vname}" (objsOf v "fields") (objsOf w "fields") bad good
          bad := b; good := gd
          let (b, gd) := nameDiffs s!"variant {lean}.{vname}" v w bad good
          bad := b; good := gd
      for w in nvs do
        unless ovs.any (fun v => strGet v "name" == strGet w "name") do
          bad := bad ++ [s!"incompatible: added variant {lean}.{strGet w "name"} (host code that matches on {lean} must handle it)"]
      let (b, gd) := nameDiffs s!"type {lean}" t g bad good
      bad := b; good := gd
      -- its JSON codecs, per direction and language: host code calls these by name.
      -- A single-instantiation type carries one `codec` object; a type used at
      -- several instantiations carries a `codecs` list keyed by instantiation.
      let codecEntries (j : Json) : List (String × Json) :=
        (match objGet j "codec" with | some cj => [("", cj)] | none => []) ++
          (objsOf j "codecs").map fun e => (strGet e "type", e)
      let ocs := codecEntries t
      let ncs := codecEntries g
      for (lab, oe) in ocs do
        let labAt := if lab.isEmpty then "" else s!" ({lab})"
        match ncs.find? (·.1 == lab) with
        | none =>
          for dir in ["encode", "decode"] do
            for (lang, v) in langVals oe dir do
              bad := bad ++ [s!"incompatible: type {lean}{labAt} has no JSON {dir} function in {lang} anymore (was {v.compress})"]
        | some (_, ne) =>
          for dir in ["encode", "decode"] do
            for (lang, v) in langVals oe dir do
              match (langVals ne dir).lookup lang with
              | none => bad := bad ++ [s!"incompatible: type {lean}{labAt} has no JSON {dir} function in {lang} anymore (was {v.compress})"]
              | some v' => unless sameJson v v' do
                  bad := bad ++ [s!"incompatible: the JSON {dir} function of {lean}{labAt} in {lang} changed from {v.compress} to {v'.compress}"]
            for (lang, v) in langVals ne dir do
              unless (langVals oe dir).any (·.1 == lang) do
                good := good ++ [s!"compatible: type {lean}{labAt} gained a JSON {dir} function in {lang} ({v.compress})"]
      for (lab, ne) in ncs do
        unless ocs.any (·.1 == lab) do
          let labAt := if lab.isEmpty then "" else s!" ({lab})"
          for dir in ["encode", "decode"] do
            for (lang, v) in langVals ne dir do
              good := good ++ [s!"compatible: type {lean}{labAt} gained a JSON {dir} function in {lang} ({v.compress})"]
  for g in nts do
    unless ots.any (fun t => strGet t "lean" == strGet g "lean") do
      good := good ++ [s!"compatible: added type {strGet g "lean"}"]
  return (bad, good)

/-- Read and parse a schema file. -/
def readSchema (f : String) : IO (Except String Json) := do
  let res : Except String String ← try
    pure (.ok (← IO.FS.readFile f) : Except String String)
  catch e => pure (.error s!"{f}: {e}")
  let text ← match res with
    | .error e => return .error e
    | .ok t => pure t
  match Json.parse text with
  | .error e => return .error s!"{f}: not JSON: {e}"
  | .ok j =>
    if (objsOf j "functions").isEmpty && (objsOf j "types").isEmpty && strGet j "module" == "" then
      return .error s!"{f}: not a leanto schema (no module, functions or types)"
    return .ok j

/-- `leanto schema diff <old> <new>`. -/
def diffCmd : List String → IO UInt32
  | [old, new] => do
    let o ← match ← readSchema old with
      | .error e => IO.eprintln e; return 2
      | .ok j => pure j
    let n ← match ← readSchema new with
      | .error e => IO.eprintln e; return 2
      | .ok j => pure j
    let (bad, good) := diffSchemas o n
    for l in bad ++ good do IO.println l
    return if bad.isEmpty then 0 else 1
  | _ => do
    IO.eprintln "usage: leanto schema diff <old.json> <new.json>"
    return 2

/-- One guarantee line of `api`: `  name (status): doc`. -/
def guarLine (g : Json) : String :=
  let doc := strGet g "doc"
  s!"{strGet g "name"} ({strGet g "status"})" ++ (if doc.isEmpty then "" else s!": {doc}")

/-- `leanto api <schema.json>`: plain text. -/
def apiText (j : Json) : String := Id.run do
  let model := strGet j "model"
  let targets := strArr (objGet j "targets" |>.getD (.arr #[]))
  let mut out := s!"Model: {(if model.isEmpty then strGet j "module" else model)}"
  out := out ++ s!"\nModule: {strGet j "module"}"
  out := out ++ s!"\nTargets: {", ".intercalate targets}"
  for d in objsOf j "dependencies" do
    out := out ++ s!"\nDepends on: {strGet d "model"} ({", ".intercalate (strArr (objGet d "operations" |>.getD (.arr #[])))})"
  out := out ++ "\n"
  for f in objsOf j "functions" do
    let params := objsOf f "params"
    let ins := ", ".intercalate (params.map fun p =>
      s!"{strGet p "name"}: {tyText ((objGet p "type").getD (.str "?"))}")
    let ret := tyText ((objGet f "returns").getD (.str "?"))
    out := out ++ s!"\n{strGet f "lean"}\n  inputs: {if ins.isEmpty then "()" else ins}\n  output: {ret}\n"
    for (label, key) in [("guarantees", "guarantees"), ("tested only", "testedOnly")] do
      let gs := objsOf f key
      if gs.isEmpty then out := out ++ s!"  {label}: none\n"
      else
        out := out ++ s!"  {label}:\n"
        for g in gs do out := out ++ s!"    - {guarLine g}\n"
    let names := (langVals f "names").map fun (l, v) => s!"{l}: {v.compress}"
    out := out ++ s!"  targets: {", ".intercalate targets}\n"
    out := out ++ s!"  names: {", ".intercalate names}\n"
  return out

/-- `leanto api <schema.json>`. -/
def apiCmd : List String → IO UInt32
  | [f] => do
    match ← readSchema f with
    | .error e => IO.eprintln e; return 2
    | .ok j => IO.print (apiText j); return 0
  | _ => do
    IO.eprintln "usage: leanto api <schema.json>"
    return 2

end Leanto.Cli.SchemaCmd
