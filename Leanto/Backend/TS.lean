import Lean
import Leanto.IR
import Leanto.Backend.Common
import Leanto.Backend.TyVars
import Leanto.Backend.TSAst
import Leanto.Backend.TSLower
import Leanto.Backend.TSCheck

/-!
# TypeScript backend

Prints Core IR as TypeScript over native values (docs/design.md §3.3):
structures are `readonly` interfaces built with object literals, enum-like
inductives are string-literal unions, other inductives are unions tagged by
`tag`, `Nat`/`Int` are `bigint`, `List`/`Array` are `readonly T[]`. One `.ts`
file per Lean module, plus `runtime.ts` at the output root.
-/

namespace Leanto.Backend.TS

open Lean (Name)
open Leanto.IR
open Leanto.Backend.Common (sanitize declIdent typeVar fieldId typeIdents)

-- (compiled in here, which lake does not track: a change to the runtime file
-- needs a change to this file to rebuild the backend, as in Java.lean)
def runtimeSource : String := include_str "../../runtime/ts/runtime.ts"

/-- The runtime without its API JSON helpers (the text before the marker
`// @api-json:`, runtime/ts/runtime.ts): what every tree gets, so the
canonical output is unchanged. `--json api` writes `runtimeSource`. -/
def runtimeCanonical : String := (runtimeSource.splitOn "\n// @api-json:").headD runtimeSource

/-- Where each generated declaration lives and how it is called. -/
structure Symbol where
  module : Name
  ident : String
  isType : Bool

structure Ctx where
  /-- Module being printed. -/
  module : Name
  /-- Indentation of the statement being printed (for lambda bodies). -/
  ind : Nat := 0
  symbols : Std.HashMap Name Symbol
  types : Std.HashMap Name TypeDecl
  /-- The module's visibility (`IR.Module.hidden`, `shared`). -/
  mod : Module := default
  /-- Identifiers this module declares: an import of the same name is aliased. -/
  own : Std.HashSet String := {}
  /-- Every function's type parameters, parameter types and result type. -/
  sigs : Std.HashMap Name (List String × List Ty × Ty) := {}
  /-- Print a function body from its syntax tree where the translator takes it
  (`TSLower.lean`); `false` prints every body as it was before the tree. -/
  useAst : Bool := true
  /-- Record each tree-printed function's tree (`St.dumps`), for the round-trip
  test (`tests/target-ts/`). -/
  dump : Bool := false

structure St where
  imports : Std.HashMap Name (Array String) := {}
  usesRt : Bool := false
  /-- Types of the locals of the function being printed (for record updates). -/
  locals : Std.HashMap String Ty := {}
  /-- Locals declared with `let` (assigned in loops). -/
  mutables : Std.HashSet String := {}
  /-- Imported declarations whose identifier is taken here (by a declaration
  of this module, or an import from another one): their local alias. -/
  aliases : Std.HashMap Name String := {}
  /-- Every identifier imported so far, with the module it came from. -/
  imported : Std.HashMap String Name := {}
  /-- Key functions and argument checks written so far (`helper`): their
  code, and each one's identifier by what it is for. -/
  helpers : Array String := #[]
  helperNames : List (String × String) := []
  /-- The trees of the functions printed from one (`Ctx.dump`): name, JSON. -/
  dumps : Array (String × Lean.Json) := #[]
  /-- What became of each function's tree (`fnDecl`): `tree` (the checker accepted it and its
  text is the old printer's), `untranslated`, `rejected` (by `Check.chkFn`) or `text differs`. -/
  treeLog : Array (Name × String × FnDecl × Option Ast.TFn) := #[]

abbrev PM := ReaderT Ctx (StateM St)

/-! ## Names -/

/-- The string an enum value or a union's `tag` is in TypeScript (the translator's). -/
def ctorStr (d : TypeDecl) (c : String) : String := Lower.ctorStr d c

/-- The TS file of a Lean module, relative to the output root. -/
def modulePath (m : Name) : String :=
  "/".intercalate (m.components.map (·.toString)) ++ ".ts"

/-- Relative import path from module `fromM` to the file `toPath` (root-relative). -/
def relImport (fromM : Name) (toPath : String) : String :=
  let depth := fromM.components.length - 1
  let up := if depth == 0 then "./" else String.join (List.replicate depth "../")
  up ++ toPath

def useSymbol (n : Name) : PM String := do
  let ctx ← read
  match ctx.symbols[n]? with
  | some s =>
    if s.module != ctx.module then
      if let some a := (← get).aliases[n]? then return a
      -- a child module's `labelOf` beside its parent's (audit/py F3): the
      -- import gets an alias, `labelOf as Pkg_labelOf`
      let clash := ctx.own.contains s.ident ||
        ((← get).imported[s.ident]?.any (· != s.module))
      let mut alias := s.ident
      if clash then
        let base := s!"{(s.module.components.getLast?.map (sanitize ·.toString)).getD "m"}_{s.ident}"
        alias := base
        let mut k := 2
        while ctx.own.contains alias || (← get).imported.contains alias do
          alias := s!"{base}{k}"
          k := k + 1
        modify fun st => { st with aliases := st.aliases.insert n alias }
      let name := if alias == s.ident then s.ident else s!"{s.ident} as {alias}"
      let entry := if s.isType then "type " ++ name else name
      let ids := (← get).imports.getD s.module #[]
      modify fun st => { st with imports := st.imports.insert s.module (ids.push entry),
                                 imported := st.imported.insert alias s.module }
      return alias
    return s.ident
  | none => return declIdent ctx.module n

def addLocal (n : String) (t : Ty) : PM Unit :=
  modify fun st => { st with locals := st.locals.insert n t }

def rt (f : String) : PM String := do
  modify fun st => { st with usesRt := true }
  return s!"rt.{f}"

/-! ## Types -/

partial def atomic (t : String) : Bool := !(t.any fun c => c == ' ')

partial def ty : Ty → PM String
  | .nat | .int | .uint _ | .sint _ => return "bigint"
  | .bounded _ => return "number"
  | .float => return "number"
  | .bool => return "boolean"
  | .string | .char | .strBuf => return "string"
  | .unit => return "undefined"
  | .index => return "number"
  | .list t | .array t => do
    let s ← ty t
    return if atomic s then s!"readonly {s}[]" else s!"ReadonlyArray<{s}>"
  | .option t => do
    -- an `Option` of a nullable type boxes its value (IR.lean, "Nested `Option`")
    if t.nullable then return s!"{← rt "Some"}<{← ty t}> | null"
    return s!"{← ty t} | null"
  | .except e a => return s!"{← rt "Except"}<{← ty e}, {← ty a}>"
  | .prod a b => return s!"readonly [{← ty a}, {← ty b}]"
  | .map k v => return s!"{← rt "HashMap"}<{← ty k}, {← ty v}>"
  | .tmap k v => return s!"{← rt "TreeMap"}<{← ty k}, {← ty v}>"
  | .fn as r => do
    let ps ← as.mapIdxM fun i a => return s!"a{i}: {← ty a}"
    return s!"(({", ".intercalate ps}) => {← ty r})"
  | .named n [] => useSymbol n
  | .named n as => return s!"{← useSymbol n}<{", ".intercalate (← as.mapM ty)}>"
  | .var n => return typeVar n

/-! ## Expressions -/

def jsonString (s : String) : String := (Lean.Json.str s).compress

/-! ## Key functions and argument checks

Functions a module writes once per type it needs them for, after its
declarations: a key's canonical string (`$key…`, passed to the map
operations, TS audit #3) and an argument check (`$chk…`, called on entry to
a `@[leanto]` function, TS audit #15). -/

partial def substTy (s : List (String × Ty)) : Ty → Ty
  | .var n => (s.lookup n).getD (.var n)
  | .list t => .list (substTy s t)
  | .array t => .array (substTy s t)
  | .option t => .option (substTy s t)
  | .except e a => .except (substTy s e) (substTy s a)
  | .prod a b => .prod (substTy s a) (substTy s b)
  | .map k v => .map (substTy s k) (substTy s v)
  | .tmap k v => .tmap (substTy s k) (substTy s v)
  | .fn as r => .fn (as.map (substTy s)) (substTy s r)
  | .named n as => .named n (as.map (substTy s))
  | t => t

partial def unifyTy (s : List (String × Ty)) : Ty → Ty → List (String × Ty)
  | .var n, t => if (s.lookup n).isSome then s else (n, t) :: s
  | .list a, .list b | .array a, .array b | .option a, .option b => unifyTy s a b
  | .except a b, .except c d | .prod a b, .prod c d | .map a b, .map c d | .tmap a b, .tmap c d =>
    unifyTy (unifyTy s a c) b d
  | .fn as r, .fn bs r2 => (as.zip bs).foldl (fun s (a, b) => unifyTy s a b) (unifyTy s r r2)
  | .named n as, .named m bs => if n == m then (as.zip bs).foldl (fun s (a, b) => unifyTy s a b) s else s
  | _, _ => s

partial def hasTyVar : Ty → Bool
  | .var _ => true
  | .list t | .array t | .option t => hasTyVar t
  | .except a b | .prod a b | .map a b | .tmap a b => hasTyVar a || hasTyVar b
  | .fn as r => as.any hasTyVar || hasTyVar r
  | .named _ as => as.any hasTyVar
  | _ => false

/-- The fields of a structure, or of each constructor of a union, at type
arguments `args`. -/
def declFields (d : TypeDecl) (args : List Ty) : List (String × List Field) :=
  let inst (ps : List String) (fs : List Field) := fs.map fun f => { f with ty := substTy (ps.zip args) f.ty }
  match d with
  | .struct _ ps fs => [("", inst ps fs)]
  | .union _ ps cs => cs.map fun c => (c.jsonTag, inst ps c.fields)
  | .enum .. => []

/-- Whether a value of type `t` can hold a value of the named type `target`
(so checking it from `target`'s check would recurse). -/
partial def reaches (types : Std.HashMap Name TypeDecl) (target : Name) (t : Ty) : Bool :=
  go [] t
where
  go (seen : List Name) : Ty → Bool
    | .list a | .array a | .option a => go seen a
    | .except a b | .prod a b | .map a b | .tmap a b => go seen a || go seen b
    | .fn .. => false
    | .named n as =>
      n == target || as.any (go seen) ||
        (!seen.contains n && match types[n]? with
          | some d => (declFields d as).any fun (_, fs) => fs.any (go (n :: seen) ·.ty)
          | none => false)
    | _ => false

/-- The identifier of the helper `key` names, writing it with `mk` (given
the identifier) the first time. -/
def helper (key base : String) (mk : String → PM String) : PM String := do
  if let some n := (← get).helperNames.lookup key then return n
  let taken := (← get).helperNames.map (·.2)
  let n := if taken.contains base then s!"{base}{taken.length}" else base
  modify fun st => { st with helperNames := (key, n) :: st.helperNames }
  let code ← mk n
  modify fun st => { st with helpers := st.helpers.push code }
  return n

def helperBase (kind : String) : Ty → PM String
  | .named n [] => do
    let ctx ← read
    let id := match ctx.symbols[n]? with
      | some s => s.ident
      | none => declIdent ctx.module n
    return s!"${kind}_{id}"
  | _ => return s!"${kind}"

/-- Whether keys of type `t` need a `KeyFn`: values that are objects or
arrays (`Map` compares those by identity), at a type leanto knows. -/
partial def needsKeyFn (types : Std.HashMap Name TypeDecl) : Ty → Bool
  | .prod .. | .list _ | .array _ => true
  | .option t => needsKeyFn types t
  | .named n _ => match types[n]? with
    | some (.enum ..) => false
    | _ => true
  | _ => false

mutual
/-- A hash of `v : t` (a variable or a path of fields) that equal values
share: of the declared fields only. -/
partial def hashExpr (t : Ty) (v : String) : PM String := do
  match t with
  | .nat | .int | .uint _ | .sint _ => return s!"{← rt "hashBig"}({v})"
  | .bounded _ | .index => return s!"({v} | 0)"
  | .bool => return s!"({v} ? 1 : 0)"
  | .string | .char | .strBuf => return s!"{← rt "hashStr"}({v})"
  | .unit => return "0"
  | .option a =>
    let inner ← if a.nullable then hashExpr a s!"{v}.some" else hashExpr a v
    return s!"({v} === null ? 0 : ({inner} + 1) | 0)"
  | .prod a b => return s!"{← rt "hashMix"}({← hashExpr a s!"{v}[0]"}, {← hashExpr b s!"{v}[1]"})"
  | .named n _ =>
    match (← read).types[n]? with
    | some (.enum ..) => return s!"{← rt "hashStr"}({v})"
    | some _ => return s!"{← keyHelper t}.hash({v})"
    | none => return s!"{← rt "hashStr"}({← rt "keyOf"}({v}))"
  | .list _ | .array _ => return s!"{← keyHelper t}.hash({v})"
  | _ => return s!"{← rt "hashStr"}({← rt "keyOf"}({v}))"

/-- Lean's `==` on `a b : t` (paths), as the derived `BEq` compares: the
declared fields only. -/
partial def eqExpr (t : Ty) (a b : String) : PM String := do
  match t with
  | .nat | .int | .uint _ | .sint _ | .bounded _ | .index | .bool | .string | .char | .strBuf | .unit =>
    return s!"{a} === {b}"
  | .option x =>
    let inner ← if x.nullable then eqExpr x s!"{a}.some" s!"{b}.some" else eqExpr x a b
    return s!"({a} === null ? {b} === null : {b} !== null && {inner})"
  | .prod x y => return s!"({← eqExpr x s!"{a}[0]" s!"{b}[0]"} && {← eqExpr y s!"{a}[1]" s!"{b}[1]"})"
  | .named n _ =>
    match (← read).types[n]? with
    | some (.enum ..) => return s!"{a} === {b}"
    | some _ => return s!"{← keyHelper t}.eq({a}, {b})"
    | none => return s!"{← rt "keyOf"}({a}) === {← rt "keyOf"}({b})"
  | .list _ | .array _ => return s!"{← keyHelper t}.eq({a}, {b})"
  | _ => return s!"{← rt "keyOf"}({a}) === {← rt "keyOf"}({b})"

/-- A `KeyFn` (`{ hash, eq }`) for keys of type `t`: its identifier. -/
partial def keyHelper (t : Ty) : PM String := do
  helper s!"key {repr t}" (← helperBase "key" t) fun name => do
    let head := s!"const {name}: {← rt "KeyFn"}<{← ty t}> = \{\n"
    let types := (← read).types
    let mixAll (hs : List String) : PM String := do
      let mut h := "1"
      for x in hs do h := s!"{← rt "hashMix"}({h}, {x})"
      return h
    match t with
    | .named n args =>
      match types[n]? with
      | some d@(.struct ..) =>
        let fs := ((declFields d args).head?.map (·.2)).getD []
        let hs ← fs.mapM fun f => hashExpr f.ty s!"v.{fieldId f.name}"
        let es ← fs.mapM fun f => eqExpr f.ty s!"a.{fieldId f.name}" s!"b.{fieldId f.name}"
        let eq := if es.isEmpty then "true" else " && ".intercalate es
        return s!"{head}  hash: (v) => {← mixAll hs},\n  eq: (a, b) => {eq},\n};\n"
      | some d@(.union ..) =>
        let tyName := jsonString n.toString
        let mut hcases := ""
        let mut ecases := ""
        for (tg, fs) in declFields d args do
          let hs ← fs.mapM fun f => hashExpr f.ty s!"v.{fieldId f.name}"
          let es ← fs.mapM fun f => eqExpr f.ty s!"a.{fieldId f.name}" s!"(b as typeof a).{fieldId f.name}"
          hcases := hcases ++ s!"      case {jsonString tg}: return {← mixAll (s!"{← rt "hashStr"}(v.tag)" :: hs)};\n"
          ecases := ecases ++ s!"      case {jsonString tg}: return {if es.isEmpty then "true" else " && ".intercalate es};\n"
        let dflt (x : String) : PM String := return s!"      default: return {← rt "badTag"}({tyName}, {x});\n"
        return s!"{head}  hash: (v) => \{\n    switch (v.tag) \{\n{hcases}{← dflt "v"}    }\n  },\n" ++
          s!"  eq: (a, b) => \{\n    if (a.tag !== b.tag) return false;\n    switch (a.tag) \{\n{ecases}{← dflt "a"}    }\n  },\n};\n"
      | _ =>
        return s!"{head}  hash: (v) => {← hashExpr t "v"},\n  eq: (a, b) => {← eqExpr t "a" "b"},\n};\n"
    | .list x | .array x =>
      let h ← hashExpr x "x"
      let e ← eqExpr x "x" "(b[i] as typeof x)"
      return s!"{head}  hash: (v) => v.reduce((h: number, x) => {← rt "hashMix"}(h, {h}), 1),\n" ++
        s!"  eq: (a, b) => a.length === b.length && a.every((x, i) => {e}),\n};\n"
    | _ =>
      return s!"{head}  hash: (v) => {← hashExpr t "v"},\n  eq: (a, b) => {← eqExpr t "a" "b"},\n};\n"
end

/-- The `KeyFn` to pass to the map operations for keys of type `t`, if they
need one and `t` is known. -/
def keyFn? (t : Ty) : PM (Option String) := do
  if hasTyVar t || !needsKeyFn (← read).types t then return none
  return some (← keyHelper t)

mutual
/-- A statement checking `v : unknown` (an expression without effects) is a
value of type `t`, naming it `p + f` (TS string expressions, joined only
when it throws) if not. -/
partial def checkStmt (t : Ty) (v p f : String) : PM (Option String) := do
  let pf := if f == "\"\"" then p else s!"{p}, {f}"
  match t with
  | .nat => return some s!"{← rt "ckNat"}({v}, {pf});"
  | .int => return some s!"{← rt "ckInt"}({v}, {pf});"
  | .uint b => return some s!"{← rt "ckUint"}({b}, {v}, {pf});"
  | .sint b => return some s!"{← rt "ckSint"}({b}, {v}, {pf});"
  | .bounded s => return some s!"{← rt "ckN53"}({v}, {s}, {pf});"
  | .bool => return some s!"{← rt "ckBool"}({v}, {pf});"
  | .float => return some s!"{← rt "ckFloat"}({v}, {pf});"
  | .string | .strBuf => return some s!"{← rt "ckStr"}({v}, {pf});"
  | .char => return some s!"{← rt "ckChar"}({v}, {pf});"
  | .unit => return some s!"{← rt "ckUnit"}({v}, {pf});"
  | .fn .. => return some s!"{← rt "ckFn"}({v}, {pf});"
  | .var _ | .index => return none
  -- `T | null` for a `T` with nothing to check (a type parameter)
  | .option a => do
    if (← checkStmt a "x" "p" "f").isNone then return none
    return some s!"{← checkHelper t}({v}, {p}, {f});"
  | _ => return some s!"{← checkHelper t}({v}, {p}, {f});"

/-- A function `(v: unknown, p: string, f: string) => void` running
`checkStmt t`. -/
partial def checkHelper (t : Ty) : PM String := do
  helper s!"chk {repr t}" (← helperBase "chk" t) fun name => do
    let body ← checkBody t
    return s!"function {name}(v: unknown, p: string, f: string): void \{\n{body}}\n"

/-- The body of `checkHelper t`. Its parts' paths are `q` (`p + f`, built
once where a part has its own check function) and a suffix. -/
partial def checkBody (t : Ty) : PM String := do
  let deep ← rt "deepChecks"
  -- `const q = p + f;` if `stmts` use `q`
  let withQ (stmts : List String) : String :=
    if stmts.any (fun c => (c.splitOn "q, ").length > 1 || (c.splitOn "(q)").length > 1) then "  const q = p + f;\n" else ""
  match t with
  | .option a =>
    let inner ← if a.nullable then checkStmt a s!"{← rt "ckObj"}(v, p, f)[\"some\"]" "p" "f + \".some\"" else checkStmt a "v" "p" "f"
    return match inner with
      | some s => s!"  if (v !== null) {s}\n"
      | none => ""
  | .prod a b =>
    let ca ← checkStmt a "x[0]" "q" "\"[0]\""
    let cb ← checkStmt b "x[1]" "q" "\"[1]\""
    let cs := [ca, cb].filterMap id
    if cs.isEmpty then return s!"  {← rt "ckPair"}(v, p, f);\n"
    return s!"  const x = {← rt "ckPair"}(v, p, f);\n{withQ cs}" ++ String.join (cs.map (s!"  {·}\n"))
  | .list a | .array a =>
    match ← checkStmt a "x[i]" "q" "`[${i}]`" with
    | some c => return s!"  const x = {← rt "ckArr"}(v, p, f);\n  if ({deep}) \{\n    const q = p + f;\n    for (let i = 0; i < x.length; i++) {c}\n  }\n"
    | none => return s!"  {← rt "ckArr"}(v, p, f);\n"
  | .tmap k a =>
    let ck ← checkStmt k "k" "q" "\" (a key)\""
    let ca ← checkStmt a "x" "q" "\" (a value)\""
    if ck.isNone && ca.isNone then return s!"  {← rt "ckTreeMap"}(v, p, f);\n"
    let body := String.join ([ck, ca].filterMap id |>.map (s!" {·}"))
    let (kb, xb) := (if ck.isSome then "k" else "_k", if ca.isSome then "x" else "_x")
    return s!"  const m = {← rt "ckTreeMap"}(v, p, f);\n  if ({deep}) \{\n    const q = p + f;\n    for (const [{kb}, {xb}] of m) \{{body} }\n  }\n"
  | .map k a =>
    let ck ← checkStmt k "k" "q" "\" (a key)\""
    let ca ← checkStmt a "x" "q" "\" (a value)\""
    if ck.isNone && ca.isNone then return s!"  {← rt "ckMap"}(v, p, f);\n"
    let body := String.join ([ck, ca].filterMap id |>.map (s!" {·}"))
    let (kb, xb) := (if ck.isSome then "k" else "_k", if ca.isSome then "x" else "_x")
    return s!"  const m = {← rt "ckMap"}(v, p, f);\n  if ({deep}) \{\n    const q = p + f;\n    for (const [{kb}, {xb}] of m) \{{body} }\n  }\n"
  | .except e a =>
    let ca ← checkStmt a "(v as { readonly ok: unknown }).ok" "p" "f + \".ok\""
    let ce ← checkStmt e "(v as { readonly error: unknown }).error" "p" "f + \".error\""
    return s!"  if ({← rt "ckExcept"}(v, p, f)) \{ {ca.getD ""} } else \{ {ce.getD ""} }\n"
  | .named n args =>
    let types := (← read).types
    let some d := types[n]? | return ""
    let tyName := jsonString n.toString
    let fieldChecks (fs : List Field) (ind : String) : PM (List String) := do
      let mut out := []
      for fd in fs do
        let k := fieldId fd.name
        let c ← match fd.refine, fd.ty with
          | .fin b, .nat => pure (some s!"{← rt "ckFin"}(o[{jsonString k}], {b}n, q, {jsonString ("." ++ k)});")
          | _, _ => checkStmt fd.ty s!"o[{jsonString k}]" "q" (jsonString ("." ++ k))
        if let some c := c then
          -- the recursive part of a recursive type: only in a deep check
          out := out ++ [if reaches types n fd.ty then s!"{ind}if ({deep}) {c}\n" else s!"{ind}{c}\n"]
      return out
    match d with
    | .enum _ cs ts =>
      let cases := String.join (cs.map fun c => s!"    case {jsonString (enumTag cs ts c)}:\n")
      return s!"  switch (v) \{\n{cases}      return;\n    default: {← rt "badTag"}({tyName}, v, p + f);\n  }\n"
    | .struct .. =>
      let fs := ((declFields d args).head?.map (·.2)).getD []
      let body ← fieldChecks fs "  "
      if body.isEmpty then return s!"  {← rt "ckObj"}(v, p, f);\n"
      return s!"  const o = {← rt "ckObj"}(v, p, f);\n{withQ body}{String.join body}"
    | .union .. =>
      let mut arms := ""
      let mut all := []
      for (tg, fs) in declFields d args do
        let body ← fieldChecks fs "      "
        all := all ++ body
        arms := arms ++ s!"    case {jsonString tg}:\n{String.join body}      return;\n"
      return s!"  const o = {← rt "ckObj"}(v, p, f);\n{withQ all}  switch (o[\"tag\"]) \{\n{arms}    default: {← rt "badTag"}({tyName}, v, p + f);\n  }\n"
  | .float => return s!"  {← rt "ckFloat"}(v, p, f);\n"
  | _ => return ""
end

/-- The type of `e`, where it is a local, a field of one, a call or a map
operation (enough to find the key type of a map operation). -/
partial def typeOf (e : IR.Expr) : PM (Option Ty) := do
  match e with
  | .var n => return (← get).locals[n]?
  | .lit (.nat _) => return some .nat
  | .lit (.str _) => return some .string
  | .lit (.char _) => return some .char
  | .lit (.bool _) => return some .bool
  | .lit .unit => return some .unit
  | .lit (.float _) => return some .float
  | .field b f =>
    match ← typeOf b with
    | some (.named n args) =>
      match (← read).types[n]? with
      | some d@(.struct ..) =>
        return (((declFields d args).head?.map (·.2)).getD [] |>.find? (·.name == f)).map (·.ty)
      | _ => return none
    | _ => return none
  | .call f as =>
    let some (_, ps, r) := (← read).sigs[f]? | return none
    if !hasTyVar r then return some r
    let ats ← as.mapM typeOf
    let s := (ps.zip ats).foldl (fun s (p, a) => match a with
      | some a => unifyTy s p a
      | none => s) []
    let r := substTy s r
    return if hasTyVar r then none else some r
  | .construct t _ _ => return some (.named t [])
  | .apply f _ => match ← typeOf f with
    | some (.fn _ r) => return some r
    | _ => return none
  | .prim op as =>
    match op, as with
    | .map_insert, m :: _ | .map_insert_if_new, m :: _ | .map_erase, m :: _ | .map_alter, m :: _
    | .map_modify, m :: _ | .map_union, m :: _ | .map_inter, m :: _ | .map_diff, m :: _
    | .map_insert_many, m :: _ | .map_alter_boxed, m :: _ | .array_own, m :: _ => typeOf m
    | .map_filter, [_, m] | .set_filter, [_, m] | (IR.Prim.tmap .filter), [_, m] | (IR.Prim.tmap .set_filter), [_, m] => typeOf m
    | (IR.Prim.tmap .insert), m :: _ | (IR.Prim.tmap .erase), m :: _ => typeOf m
    | .prod_fst, [p] => return match ← typeOf p with | some (.prod a _) => some a | _ => none
    | .prod_snd, [p] => return match ← typeOf p with | some (.prod _ b) => some b | _ => none
    | _, _ => return none
  | _ => return none

/-- The `KeyFn` argument (`, $key_T`) for a map operation on `m` with key
`k`, or nothing. -/
def keyArg (m : IR.Expr) (k : Option IR.Expr := none) : PM String := do
  let kt ← match ← typeOf m with
    | some (.map kt _) => pure (some kt)
    | _ => match k with
      | some k => typeOf k
      | none => pure none
  match kt with
  | some kt => return match ← keyFn? kt with
    | some f => s!", {f}"
    | none => ""
  | none => return ""


/-- Binary operators: (TS operator, precedence). -/
def binOps : List (IR.Prim × String × Nat) := [
  (.nat_add, "+", 11), (.nat_mul, "*", 12), (.string_append, "+", 11),
  (.nat_eq, "===", 8), (.string_eq, "===", 8), (.bool_eq, "===", 8), (.enum_eq, "===", 8),
  (.n53_eq, "===", 8), (.n53_lt, "<", 9), (.n53_le, "<=", 9),
  (.i53_eq, "===", 8), (.i53_lt, "<", 9), (.i53_le, "<=", 9),
  (.nat_lt, "<", 9), (.nat_le, "<=", 9),
  (.int_add, "+", 11), (.int_sub, "-", 11), (.int_mul, "*", 12),
  (.int_eq, "===", 8), (.int_lt, "<", 9), (.int_le, "<=", 9),
  ((IR.Prim.float .eq), "===", 8), ((IR.Prim.float .lt), "<", 9), ((IR.Prim.float .le), "<=", 9),
  (.bool_and, "&&", 4), (.bool_or, "||", 3)]

def paren (p : Nat) (min : Nat) (s : String) : String := if p < min then s!"({s})" else s

/-- `float_to_uint64` → `Uint64`: the width part of a to/from-float
conversion primitive, capitalized (the TS runtime's `floatToUint64`, …). -/
def simp (op : IR.Prim) : String :=
  match op.name.splitOn "_" with
  | _ :: "to" :: rest | _ :: "from" :: rest => String.join (rest.map String.capitalize)
  | _ => op.name

mutual
/-- Print `e`; the result binds at least as tightly as `prec` (20 = atom). -/
partial def expr (e : IR.Expr) (prec : Nat := 0) : PM String := do
  let (s, p) ← exprP e
  return paren p prec s

partial def args (as : List IR.Expr) : PM String := do
  return ", ".intercalate (← as.mapM (expr · 1))

/-- Print `e` with its precedence. -/
partial def exprP : IR.Expr → PM (String × Nat)
  | .var n => return (n, 20)
  | .lit (.nat n) => return (s!"{n}n", 20)
  | .lit (.str s) => return (jsonString s, 20)
  | .lit (.char c) => return (jsonString (String.singleton c), 20)
  | .lit (.bool b) => return (toString b, 20)
  | .lit .unit => return ("undefined", 20)
  | .lit (.float b) => return (s!"{← rt "floatFromBits"}({b.toNat}n)", 20)
  | .lit (.sint _ n) => return (s!"{n}n", 20)
  | .call f as => return (s!"{← useSymbol f}({← args as})", 19)
  | .apply f as => return (s!"{← expr f 19}({← args as})", 19)
  | .field e f => return (s!"{← expr e 19}.{fieldId f}", 19)
  | .construct t c fs => do
    match (← read).types[t]? with
    | some d@(.enum ..) => return (jsonString (ctorStr d c), 20)
    | some d@(.union ..) =>
      let fs ← fs.mapM fun (n, e) => field n e
      return (s!"\{ {", ".intercalate (s!"tag: {jsonString (ctorStr d c)}" :: fs)} }", 20)
    | _ =>
      -- `{ x with f := v }` copies most fields of `x`: print `{ ...x, f: v }`
      let copied (x : String) : List String := fs.filterMap fun (n, e) =>
        match e with | .field (.var y) f => if y == x && f == n then some n else none | _ => none
      -- only a local of this very structure type: spreading a wider one would
      -- copy its extra properties
      let locals := (← get).locals
      let bases := fs.filterMap fun (_, e) => match e with
        | .field (.var y) _ => match locals[y]? with
          | some (.named n _) => if n == t then some y else none
          | _ => none
        | _ => none
      let best := bases.eraseDups.foldl (init := none) fun best x =>
        let k := (copied x).length
        match best with
        | some (_, kb) => if k > kb then some (x, k) else best
        | none => some (x, k)
      match best with
      | some (x, k) =>
        if k >= 2 && 2 * k >= fs.length then
          let rest := fs.filter fun (n, e) => !(match e with
            | .field (.var y) f => y == x && f == n | _ => false)
          let rest ← rest.mapM fun (n, e) => field n e
          return (s!"\{ {", ".intercalate (s!"...{x}" :: rest)} }", 20)
        else
          let fs ← fs.mapM fun (n, e) => field n e
          return (s!"\{ {", ".intercalate fs} }", 20)
      | none =>
        let fs ← fs.mapM fun (n, e) => field n e
        return (if fs.isEmpty then "{}" else s!"\{ {", ".intercalate fs} }", 20)
  | .lambda ps r body => do
    for (n, t) in ps do addLocal n t
    let used := countBlock none {} body
    let ps ← ps.mapM fun (n, t) => return s!"{if used.contains n then n else "_" ++ n}: {← ty t}"
    let head := s!"({", ".intercalate ps}): {← ty r} =>"
    match body with
    | [.return_ e] =>
      let b ← expr e 2
      let b := if b.startsWith "{" then s!"({b})" else b
      return (s!"{head} {b}", 2)
    | _ =>
      let ind := (← read).ind
      let lines ← block body (ind + 1)
      return (s!"{head} \{\n{lines}{String.join (List.replicate ind "  ")}}", 2)
  | .prim op as => prim op as

/-- An object literal field, shortened to `n` when the value is `n`. -/
partial def field (n : String) (e : IR.Expr) : PM String := do
  let v ← expr e 1
  let n := fieldId n
  return if v == n then n else s!"{n}: {v}"

/-- A shift amount modulo the width (folded for literals). -/
partial def shiftBy (b : IR.Expr) (bits : Nat) : PM String := do
  match b with
  | .lit (.nat k) => return s!"{k % bits}n"
  | _ => return s!"({← expr b 12} % {bits}n)"

/-- `uint<bits>_<op>`: `bigint` arithmetic wrapped with `BigInt.asUintN`. -/
partial def uintPrim (op : IR.Prim) (as : List IR.Expr) : PM (Option (String × Nat)) := do
  let rest := (op.name.drop 4).toString
  let some (bitsStr, name) := (match rest.splitOn "_" with
    | b :: n => some (b, "_".intercalate n)
    | _ => none) | return none
  let some bits := bitsStr.toNat? | return none
  let wrap (e : String) := s!"BigInt.asUintN({bits}, {e})"
  let bin (o : String) (p : Nat) : PM String := match as with
    | [a, b] => return s!"{← expr a p} {o} {← expr b (p + 1)}"
    | _ => return "?"
  match name, as with
  | "add", _ => return some (wrap (← bin "+" 11), 19)
  | "sub", _ => return some (wrap (← bin "-" 11), 19)
  | "mul", _ => return some (wrap (← bin "*" 12), 19)
  | "div", [a, b] => return some (s!"{← rt "natDiv"}({← args [a, b]})", 19)
  | "mod", [a, b] => return some (s!"{← rt "natMod"}({← args [a, b]})", 19)
  | "and", _ => return some (← bin "&" 7, 7)
  | "or", _ => return some (← bin "|" 5, 5)
  | "xor", _ => return some (← bin "^" 6, 6)
  -- Lean shifts by the amount modulo the width
  | "shl", [a, b] => return some (wrap s!"{← expr a 10} << {← shiftBy b bits}", 19)
  | "shr", [a, b] => return some (s!"{← expr a 10} >> {← shiftBy b bits}", 10)
  | "not", [a] => return some (wrap s!"~{← expr a 15}", 19)
  | "eq", _ => return some (← bin "===" 8, 8)
  | "lt", _ => return some (← bin "<" 9, 9)
  | "le", _ => return some (← bin "<=" 9, 9)
  | "to_nat", [a] => return some (← exprP a)
  | "of_nat", [a] => return some (wrap (← expr a 1), 19)
  | _, _ => return none

/-- `sint<bits>_<op>` and the inter-width / uint-to-sint conversions: `bigint`
arithmetic wrapped with `BigInt.asIntN` (JS bigint is arbitrary precision, so
wraparound and the `min / -1` division overflow are explicit; JS bigint `/`
truncates and `%` keeps the dividend's sign). `/` `%` by 0 need the
`rt.sintDiv`/`sintMod` guards; shifts move by the amount modulo the width;
`to_nat` clamps negatives to 0; `of_nat`/`of_int` take the value modulo the
width. `uint<bits>_to_sint<bits>` (`of_uint`) reinterprets the unsigned bits. -/
partial def sintPrim (op : IR.Prim) (as : List IR.Expr) : PM (Option (String × Nat)) := do
  let some (bits, name) := Common.sintOpAny? op | return none
  let wrap (e : String) := s!"BigInt.asIntN({bits}, {e})"
  let bin (o : String) (_p : Nat) : PM String := match as with
    | [a, b] => return s!"{← expr a 11} {o} {← expr b 12}"
    | _ => return "?"
  let shiftBy (b : IR.Expr) : PM String := match b with
    | .lit (.sint _ k) => return s!"{k % (bits : Int)}n"
    | _ => return s!"{← rt "sintShift"}({← expr b 1}, {bits})"
  match name, as with
  | "add", _ => return some (wrap (← bin "+" 11), 19)
  | "sub", _ => return some (wrap (← bin "-" 11), 19)
  | "mul", _ => return some (wrap (← bin "*" 12), 19)
  | "div", [a, b] => return some (wrap s!"{← rt "sintDiv"}({← args [a, b]})", 19)
  | "mod", [a, b] => return some (wrap s!"{← rt "sintMod"}({← args [a, b]})", 19)
  | "and", _ => return some (wrap (← bin "&" 7), 7)
  | "or", _ => return some (wrap (← bin "|" 5), 5)
  | "xor", _ => return some (wrap (← bin "^" 6), 6)
  | "shl", [a, b] => return some (wrap s!"{← expr a 10} << {← shiftBy b}", 19)
  | "shr", [a, b] => return some (wrap s!"{← expr a 10} >> {← shiftBy b}", 19)
  | "not", [a] => return some (wrap s!"~{← expr a 15}", 19)
  | "neg", [a] => return some (wrap s!"-{negOpnd (← expr a 15)}", 19)
  | "abs", [a] => return some (wrap s!"{← rt "sintAbs"}({← args [a]})", 19)
  | "pow", [a, b] => return some (s!"{← rt "sintPow"}({bits}, {← args [a, b]})", 19)
  | "eq", _ => return some (← bin "===" 8, 8)
  | "lt", _ => return some (← bin "<" 9, 9)
  | "le", _ => return some (← bin "<=" 9, 9)
  | "to_nat", [a] => return some (s!"{← rt "sintToNat"}({← expr a 1})", 19)
  | "to_int", [a] => return some (← exprP a)
  | "to_uint", [a] => return some (s!"BigInt.asUintN({bits}, {← expr a 1})", 19)
  | "of_nat", [a] | "of_uint", [a] => return some (wrap (← expr a 1), 19)
  | "of_int", [a] => return some (wrap (← expr a 1), 19)
  | "of_bool", [a] => return some (s!"{← expr a 15} ? 1n : 0n", 19)
  | name', [a] =>
    if name'.startsWith "to_sint" then
      -- `sint<s>_to_sint<t>`: truncate to the target width `t` (in the name)
      return some (s!"BigInt.asIntN({(name'.drop 7).toNat!}, {← expr a 1})", 19)
    else return none
  | _, _ => return none

/-- The operand of a unary minus: `-(-a)`, never `--a` (in JS a
pre-decrement). -/
partial def negOpnd (s : String) : String := if s.startsWith "-" then s!"({s})" else s

/-- A `Char` literal below the surrogates, which compares the same as UTF-16. -/
partial def bmpLit : IR.Expr → Bool
  | .lit (.char c) => c.toNat < 0xD800
  | _ => false

/-- An index literal (`number`, not `bigint`). -/
partial def primIndex : IR.Expr → PM String
  | .lit (.nat k) => return toString k
  | e => return s!"Number({← expr e 1})"

partial def prim (op : IR.Prim) (as : List IR.Expr) : PM (String × Nat) := do
  if let some (_, o, p) := binOps.find? (·.1 == op) then
    if let [a, b] := as then
      -- left-associative: the right operand needs strictly higher precedence
      return (s!"{← expr a p} {o} {← expr b (p + 1)}", p)
  -- fixed width: `uint<bits>_<op>`
  if op.name.startsWith "uint" then
    if let some r ← uintPrim op as then return r
  -- the signed fixed-width primitives
  if let some r ← sintPrim op as then return r
  match op, as with
  | .bool_not, [.prim .enum_eq [a, b]] => return (s!"{← expr a 9} !== {← expr b 9}", 8)
  | .bool_not, [a] => return (s!"!{← expr a 15}", 15)
  | (IR.Prim.float .add), [a, b] => return (s!"{← rt "floatAdd"}({← args [a, b]})", 19)
  | (IR.Prim.float .sub), [a, b] => return (s!"{← rt "floatSub"}({← args [a, b]})", 19)
  | (IR.Prim.float .mul), [a, b] => return (s!"{← rt "floatMul"}({← args [a, b]})", 19)
  | (IR.Prim.float .div), [a, b] => return (s!"{← rt "floatDiv"}({← args [a, b]})", 19)
  | (IR.Prim.float .neg), [a] => return (s!"{← rt "floatNeg"}({← expr a 1})", 19)
  -- each NaN result is Lean's one canonical NaN: the hosts' native `Math.*`
  -- would keep a NaN operand's payload (Lean's ops all give 0x7ff8…)
  | (IR.Prim.float .floor), [a] => return (s!"{← rt "floatFloor"}({← expr a 1})", 19)
  | (IR.Prim.float .ceil), [a] => return (s!"{← rt "floatCeil"}({← expr a 1})", 19)
  | (IR.Prim.float .abs), [a] => return (s!"{← rt "floatAbs"}({← expr a 1})", 19)
  | (IR.Prim.float .sqrt), [a] => return (s!"{← rt "floatSqrt"}({← expr a 1})", 19)
  | (IR.Prim.float .min), [a, b] => return (s!"{← rt "floatMin"}({← expr a 1}, {← expr b 1})", 19)
  | (IR.Prim.float .max), [a, b] => return (s!"{← rt "floatMax"}({← expr a 1}, {← expr b 1})", 19)
  | (IR.Prim.float .round), [a] => return (s!"{← rt "floatRound"}({← expr a 1})", 19)
  | (IR.Prim.float .pow), [a, b] => return (s!"{← rt "floatPow"}({← args [a, b]})", 19)
  | (IR.Prim.float .to_string), [a] => return (s!"{← rt "floatToString"}({← expr a 1})", 19)
  | (IR.Prim.float .is_nan), [a] => return (s!"Number.isNaN({← expr a 1})", 19)
  | (IR.Prim.float .is_inf), [a] => return (s!"{← expr a 1} === Infinity || {← expr a 1} === -Infinity", 8)
  | (IR.Prim.float .is_finite), [a] => return (s!"Number.isFinite({← expr a 1})", 19)
  | (IR.Prim.float .of_nat), [n] | (IR.Prim.float .from_uint64), [n] | (IR.Prim.float .from_int64), [n] | (IR.Prim.float .of_int), [n] =>
    return (s!"{← rt (if op == (IR.Prim.float .of_int) then "floatOfInt" else "floatOfNat")}({← expr n 1})", 19)
  | (IR.Prim.float .from_uint32), [n] | (IR.Prim.float .from_int32), [n] | (IR.Prim.float .from_uint16), [n] | (IR.Prim.float .from_int16), [n]
  | (IR.Prim.float .from_uint8), [n] | (IR.Prim.float .from_int8), [n] =>
    return (s!"{← rt s!"floatFrom{simp op}"}({← expr n 1})", 19)
  | (IR.Prim.float .to_uint64), [x] | (IR.Prim.float .to_uint32), [x] | (IR.Prim.float .to_uint16), [x] | (IR.Prim.float .to_uint8), [x] =>
    return (s!"{← rt s!"floatTo{simp op}"}({← expr x 1})", 19)
  | (IR.Prim.float .to_int64), [x] | (IR.Prim.float .to_int32), [x] | (IR.Prim.float .to_int16), [x] | (IR.Prim.float .to_int8), [x] =>
    return (s!"{← rt s!"floatTo{simp op}"}({← expr x 1})", 19)
  | (IR.Prim.float .of_bits), [x] => return (s!"{← rt "floatFromBits"}({← expr x 1})", 19)
  | (IR.Prim.float .to_bits), [x] => return (s!"{← rt "floatToBits"}({← expr x 1})", 19)
  | (IR.Prim.float .of_scientific), [m, s, e] => return (s!"{← rt "floatOfScientific"}({← args [m, s, e]})", 19)
  | .int_neg, [a] => return (s!"-{negOpnd (← expr a 15)}", 15)
  | .int_div, [a, b] => return (s!"{← rt "intDiv"}({← args [a, b]})", 19)
  | .int_mod, [a, b] => return (s!"{← rt "intMod"}({← args [a, b]})", 19)
  | .int_of_nat, [a] => exprP a
  | .int_to_nat, [a] => return (s!"{← rt "intToNat"}({← expr a 1})", 19)
  | .int_nat_abs, [a] => return (s!"{← rt "intNatAbs"}({← expr a 1})", 19)
  | .nat_sub, [a, b] => return (s!"{← rt "natSub"}({← args [a, b]})", 19)
  | .nat_div, [a, b] => return (s!"{← rt "natDiv"}({← args [a, b]})", 19)
  | .nat_mod, [a, b] => return (s!"{← rt "natMod"}({← args [a, b]})", 19)
  | .string_length, [s] => return (s!"{← rt "strLength"}({← expr s 1})", 19)
  -- a `Char` is a string of one code point
  | .char_eq, [a, b] => return (s!"{← expr a 8} === {← expr b 9}", 8)
  | .string_lt, [a, b] => return (s!"{← rt "stringLt"}({← args [a, b]})", 19)
  | .char_lt, [a, b] | .char_le, [a, b] =>
    -- strings compare by UTF-16 units: the same order as code points only
    -- when one side is below the surrogates (e.g. a literal `'a'`)
    if bmpLit a || bmpLit b then
      return (s!"{← expr a 9} {if op == .char_lt then "<" else "<="} {← expr b 10}", 9)
    else return (s!"{← rt (if op == .char_lt then "charLt" else "charLe")}({← args [a, b]})", 19)
  | .char_of_nat, [n] => return (s!"{← rt "charOfNat"}({← expr n 1})", 19)
  | .char_to_nat, [c] => return (s!"BigInt({← expr c 19}.codePointAt(0)!)", 19)
  | .char_val, [c] => return (s!"BigInt({← expr c 19}.codePointAt(0)!)", 19)
  | .string_to_list, [s] => return (s!"[...{← expr s 19}]", 20)
  | .string_to_utf8, [s] => return (s!"{← rt "utf8"}({← expr s 1})", 19)
  | .string_of_list, [cs] => return (s!"{← expr cs 19}.join(\"\")", 19)
  | .string_push, [s, c] => return (s!"{← expr s 11} + {← expr c 12}", 11)
  | .string_singleton, [c] => exprP c
  | .panic_unless, [c, m, v] => return (s!"{← rt "panicUnless"}({← args [c, m, v]})", 19)
  | .string_split_on, [s, sep] => return (s!"{← rt "splitOn"}({← args [s, sep]})", 19)
  | .string_contains, [s, p] => return (s!"{← rt "strContains"}({← args [s, p]})", 19)
  | .string_utf8_size, [s] => return (s!"{← rt "strUtf8Size"}({← args [s]})", 19)
  | .string_get, [s, p] => return (s!"{← rt "strGet"}({← args [s, p]})", 19)
  | .string_is_valid, [s, p] => return (s!"{← rt "strIsValid"}({← args [s, p]})", 19)
  | .string_prev, [s, p] => return (s!"{← rt "strPrev"}({← args [s, p]})", 19)
  | .string_extract, [s, b, e] => return (s!"{← rt "strExtract"}({← args [s, b, e]})", 19)
  | .string_find, [s, p, q] => return (s!"{← rt "strFind"}({← args [s, p, q]})", 19)
  | .string_rev_find, [s, p, q] => return (s!"{← rt "strRevFind"}({← args [s, p, q]})", 19)
  | .string_find_str, [s, p, q] => return (s!"{← rt "strFindStr"}({← args [s, p, q]})", 19)
  | .string_replace, [s, p, r] => return (s!"{← rt "strReplace"}({← args [s, p, r]})", 19)
  | .list_foldl, [f, init, xs] => return (s!"{← expr xs 19}.reduce({← args [f, init]})", 19)
  | .list_map, [f, xs] => return (s!"{← expr xs 19}.map({← expr f 1})", 19)
  | .list_length, [xs] | .array_size, [xs] => return (s!"BigInt({← expr xs 19}.length)", 19)
  | .list_reverse, [xs] => return (s!"[...{← expr xs 19}].reverse()", 19)
  | .list_append, [a, b] =>
    -- a cons chain contributes its elements in place (`[...xs, y]`, not
    -- `[...xs, ...[y]]`), which keeps them contextually typed, as for
    -- `list_cons` below; anything else is spread
    let rec parts : IR.Expr → List IR.Expr × Option IR.Expr
      | .prim .list_nil [] => ([], none)
      | .prim .list_cons [x, xs] => let (ys, t) := parts xs; (x :: ys, t)
      | e => ([], some e)
    let items (e : IR.Expr) : PM (List String) := do
      let (xs, t) := parts e
      let xs ← xs.mapM (expr · 1)
      match t with
      | some t => return xs ++ [s!"...{← expr t 19}"]
      | none => return xs
    return (s!"[{", ".intercalate ((← items a) ++ (← items b))}]", 20)
  | .list_nil, [] => return ("[]", 20)
  | .list_cons, [h, t] =>
    -- `[a, ...[b, ...[]]]` as `[a, b]`, which also keeps the elements
    -- contextually typed (enum literals stay literals)
    -- (and `[a, ...[b, ...t]]` as `[a, b, ...t]`)
    let rec consParts : IR.Expr → List IR.Expr × Option IR.Expr
      | .prim .list_nil [] => ([], none)
      | .prim .list_cons [x, xs] => let (ys, t) := consParts xs; (x :: ys, t)
      | e => ([], some e)
    let (xs, rest) := consParts t
    match rest with
    | none => return (s!"[{← args (h :: xs)}]", 20)
    | some t => return (s!"[{← args (h :: xs)}, ...{← expr t 19}]", 20)
  | .array_push, [a, x] =>
    -- `#[a, b]` (pushes onto `#[]`) as `[a, b]`, as for lists above
    let rec pushes : IR.Expr → Option (List IR.Expr)
      | .prim .array_empty _ => some []
      | .prim .array_push [ys, y] => (pushes ys).map (· ++ [y])
      | _ => none
    match pushes a with
    | some xs => return (s!"[{← args (xs ++ [x])}]", 20)
    | none => return (s!"[...{← expr a 19}, {← expr x 1}]", 20)
  | .n53_add, [x, y] => return (s!"{← rt "addN53"}({← expr x 1}, {← expr y 1})", 20)
  | .n53_sub, [x, y] => return (s!"{← rt "subN53"}({← expr x 1}, {← expr y 1})", 20)
  | .n53_mul, [x, y] => return (s!"{← rt "mulN53"}({← expr x 1}, {← expr y 1})", 20)
  | .n53_div, [x, y] => return (s!"{← rt "divN53"}({← expr x 1}, {← expr y 1})", 20)
  | .n53_mod, [x, y] => return (s!"{← rt "modN53"}({← expr x 1}, {← expr y 1})", 20)
  | .i53_add, [x, y] => return (s!"{← rt "addI53"}({← expr x 1}, {← expr y 1})", 20)
  | .i53_sub, [x, y] => return (s!"{← rt "subI53"}({← expr x 1}, {← expr y 1})", 20)
  | .i53_mul, [x, y] => return (s!"{← rt "mulI53"}({← expr x 1}, {← expr y 1})", 20)
  | .i53_div, [x, y] => return (s!"{← rt "divI53"}({← expr x 1}, {← expr y 1})", 20)
  | .i53_mod, [x, y] => return (s!"{← rt "modI53"}({← expr x 1}, {← expr y 1})", 20)
  | .n53_lit, [.lit (.nat k)] | .i53_lit, [.lit (.nat k)] => return (toString k, 20)
  | .n53_of_nat, [x] => return (s!"{← rt "n53"}({← expr x 1})", 20)
  | .i53_of_int, [x] | .i53_of_nat, [x] => return (s!"{← rt "i53"}({← expr x 1})", 20)
  | .n53_to_nat, [x] | .i53_to_int, [x] => return (s!"BigInt({← expr x 1})", 20)
  | .n53_to_i53, [x] => return (← expr x 19, 19)
  | .i53_to_n53, [x] => return (s!"Math.max({← expr x 1}, 0)", 20)
  | .n53_min, [x, y] | .i53_min, [x, y] => return (s!"Math.min({← expr x 1}, {← expr y 1})", 20)
  | .n53_max, [x, y] | .i53_max, [x, y] => return (s!"Math.max({← expr x 1}, {← expr y 1})", 20)
  | .i53_neg, [x] => return (s!"{← rt "negI53"}({← expr x 1})", 20)
  | .stack_new, [] => return (s!"{← rt "stackNew"}()", 20)
  | .stack_push, [st, x] => return (s!"{← rt "stackPush"}({← expr st 1}, {← expr x 1})", 20)
  | .stack_top, [st] => return (s!"{← rt "stackTop"}({← expr st 1})", 20)
  | .stack_pop, [st] => return (s!"{← rt "stackPop"}({← expr st 1})", 20)
  | .index_zero, [] => return ("0", 20)
  | .index_add, [i, k] => return (s!"{← expr i 11} + {← primIndex k}", 11)
  | .index_lt, [i, k] => return (s!"{← expr i 10} < {← primIndex k}", 9)
  | .list_done, [xs, i] => return (s!"{← expr i 10} >= {← expr xs 19}.length", 9)
  | .list_at, [xs, i] => return (s!"{← expr xs 19}[{← expr i 0}]!", 19)
  | .list_drop, [xs, i] => return (s!"{← expr xs 19}.slice({← expr i 1})", 19)
  -- `**` is right-associative, and a unary operand on its left is a syntax error
  | .nat_pow, [a, b] => return (s!"{← expr a 16} ** {← expr b 14}", 14)
  | .nat_land, [a, b] => return (s!"{← expr a 7} & {← expr b 8}", 7)
  | .nat_xor, [a, b] => return (s!"{← expr a 6} ^ {← expr b 7}", 6)
  | .nat_lor, [a, b] => return (s!"{← expr a 5} | {← expr b 6}", 5)
  | .nat_shr, [a, b] => return (s!"{← expr a 10} >> {← expr b 11}", 10)
  | .nat_shl, [a, b] => return (s!"{← expr a 10} << {← expr b 11}", 10)
  | .nat_max, [a, b] => return (s!"{← rt "max"}({← args [a, b]})", 19)
  | .nat_min, [a, b] => return (s!"{← rt "min"}({← args [a, b]})", 19)
  | .list_filter_map, [f, xs] => return (s!"{← rt "filterMap"}({← args [f, xs]})", 19)
  | .list_erase_idx, [xs, i] => return (s!"{← rt "eraseIdx"}({← args [xs, i]})", 19)
  | .list_range, [n] => return (s!"{← rt "range"}({← expr n 1})", 19)
  | .list_head_d, [xs, d] => return (s!"{← rt "headD"}({← args [xs, d]})", 19)
  | .list_get_bang, [inst, xs, i] => return (s!"{← rt "getBang"}({← args [inst, xs, i]})", 19)
  | .array_set, [xs, i, v] => return (s!"{← rt "arraySet"}({← args [xs, i, v]})", 19)
  -- in-place updates of an array nothing else holds (Leanto/InPlace.lean)
  | .array_own, [e@(.prim .array_empty _)] | .array_own, [e@(.prim .list_nil [])] => exprP e
  -- a literal (`#[a, b]`, `[a, b]`) is a fresh array already (Leanto/Own.lean)
  | .array_own, [e] =>
    let rec freshLit : IR.Expr → Bool
      | .prim .array_empty _ | .prim .list_nil [] => true
      | .prim .array_push [ys, _] | .prim .list_cons [_, ys] => freshLit ys
      | _ => false
    if freshLit e then exprP e else return (s!"[...{← expr e 19}]", 20)
  -- a consuming entry point's arguments and result (Leanto/Own.lean,
  -- `hostConsume`): checked in a development build (`LEANTO_DEV=1`)
  | .consume_arg, [a, .lit (.str n)] => return (s!"{← rt "consumeArg"}({← expr a 1}, {jsonString n})", 19)
  | .consume_ret, es => return (s!"{← rt "consumeRet"}({← args es})", 19)
  | .array_push_owned, [a, x] => return (s!"{← rt "pushOwned"}({← args [a, x]})", 19)
  | .list_append_owned, [a, b] => return (s!"{← rt "appendOwned"}({← args [a, b]})", 19)
  | .array_set_owned, [xs, i, v] => return (s!"{← rt "setOwned"}({← args [xs, i, v]})", 19)
  -- a list built by `::` in reverse (Leanto/InPlace.lean)
  | .list_rev_own, [xs] | .list_unrev, [xs] => return (s!"[...{← expr xs 19}].reverse()", 19)
  | .array_freeze, [xs] => exprP xs
  | .list_sum, [xs] => return (s!"{← expr xs 19}.reduce((a, b) => a + b, 0n)", 19)
  | .list_contains, [xs, x] => return (s!"{← expr xs 19}.includes({← expr x 1})", 19)
  | .list_elem, [x, xs] => return (s!"{← expr xs 19}.includes({← expr x 1})", 19)
  | .list_filter, [p, xs] => return (s!"{← expr xs 19}.filter({← expr p 1})", 19)
  | .list_any, [xs, p] => return (s!"{← expr xs 19}.some({← expr p 1})", 19)
  | .list_all, [xs, p] => return (s!"{← expr xs 19}.every({← expr p 1})", 19)
  | .list_find, [p, xs] => return (s!"{← expr xs 19}.find({← expr p 1}) ?? null", 2)
  | .list_is_empty, [xs] => return (s!"{← expr xs 19}.length === 0", 8)
  | .list_head, [xs] => return (s!"{← expr xs 19}[0] ?? null", 2)
  | .list_last, [xs] => return (s!"{← expr xs 19}.at(-1) ?? null", 2)
  | .list_zip_with, [f, xs, ys] => return (s!"{← rt "zipWith"}({← args [f, xs, ys]})", 19)
  | .list_foldr, [f, init, xs] => return (s!"{← rt "foldr"}({← args [f, init, xs]})", 19)
  | .list_map_idx, [f, xs] => return (s!"{← rt "mapIdx"}({← args [f, xs]})", 19)
  | .list_zip_idx, [xs, k] => return (s!"{← rt "zipIdx"}({← args [xs, k]})", 19)
  | .list_partition, [p, xs] => return (s!"{← rt "partition"}({← args [p, xs]})", 19)
  | .list_take, [n, xs] => return (s!"{← expr xs 19}.slice(0, Number({← expr n 1}))", 19)
  | .list_dropn, [n, xs] => return (s!"{← expr xs 19}.slice(Number({← expr n 1}))", 19)
  | .list_zip, [xs, ys] => return (s!"{← rt "zip"}({← args [xs, ys]})", 19)
  | .list_replicate, [n, a] => return (s!"{← rt "replicate"}({← args [n, a]})", 19)
  | .option_map, [f, o] => return (s!"{← rt "optionMap"}({← args [f, o]})", 19)
  -- `??` binds like `||` but cannot be mixed with `||` or `&&` unparenthesized
  -- (a SyntaxError): precedence 2 makes them parenthesize it
  | .option_get_d, [o, d] => return (s!"{← expr o 5} ?? {← expr d 5}", 2)
  | .option_is_some, [o] => return (s!"{← expr o 9} !== null", 8)
  | .option_is_none, [o] => return (s!"{← expr o 9} === null", 8)
  | .array_empty, _ => return ("[]", 20)
  | .array_to_list, [xs] => exprP xs
  | .array_to_list_aux, [xs, acc] => return (s!"[...{← expr acc 19}, ...{← expr xs 19}]", 20)
  | .array_get, [xs, i] => return (s!"{← expr xs 19}[Number({← expr i 1})]!", 19)
  | .nat_repr, [n] | .int_repr, [n] => return (s!"String({← expr n 1})", 19)
  | .string_intercalate, [sep, xs] => return (s!"{← expr xs 19}.join({← expr sep 1})", 19)
  | .array_all, [xs, f, a, b] => ranged "every" "arrayAll" [xs, f] xs a b
  | .array_any, [xs, f, a, b] => ranged "some" "arrayAny" [xs, f] xs a b
  | .array_filter, [f, xs, a, b] => ranged "filter" "arrayFilter" [f, xs] xs a b
  | .array_foldl, [f, init, xs, a, b] =>
    if fullRange xs a b then return (s!"{← expr xs 19}.reduce({← args [f, init]})", 19)
    else return (s!"{← rt "arrayFoldl"}({← args [f, init, xs, a, b]})", 19)
  | .array_extract, [xs, a, b] =>
    if fullRange xs a b then exprP xs
    else match a with
      | .lit (.nat 0) => return (s!"{← expr xs 19}.slice(0, Number({← expr b 1}))", 19)
      | _ => return (s!"{← expr xs 19}.slice(Number({← expr a 1}), Number({← expr b 1}))", 19)
  | .array_erase_idx_bang, [xs, i] => return (s!"{← rt "eraseIdxBang"}({← args [xs, i]})", 19)
  | .array_modify, [xs, i, f] => return (s!"{← rt "arrayModify"}({← args [xs, i, f]})", 19)
  | .array_get_d, [xs, i, d] => return (s!"{← rt "arrayGetD"}({← args [xs, i, d]})", 19)
  | .list_merge_sort, [xs, le] => return (s!"{← rt "mergeSort"}({← args [xs, le]})", 19)
  | .map_empty, [] => return (s!"{← rt "mapEmpty"}()", 19)
  -- ordered maps (`Std.TreeMap`, `Std.TreeSet`): a persistent tree; the comparator is its own
  | (IR.Prim.tmap .empty), [_] => return (s!"{← rt "treeMapEmpty"}()", 19)
  | (IR.Prim.tmap .insert), [m, k, v] => return (s!"{← rt "treeMapInsert"}({← args [m, k, v]})", 19)
  | (IR.Prim.tmap .erase), [m, k] => return (s!"{← rt "treeMapErase"}({← args [m, k]})", 19)
  | (IR.Prim.tmap .get), [m, k] => return (s!"{← rt "treeMapGet"}({← args [m, k]})", 19)
  | (IR.Prim.tmap .get_d), [m, k, d] => return (s!"{← rt "treeMapGetD"}({← args [m, k, d]})", 19)
  | (IR.Prim.tmap .contains), [m, k] => return (s!"{← rt "treeMapHas"}({← args [m, k]})", 19)
  | (IR.Prim.tmap .size), [m] => return (s!"BigInt({← expr m 19}.size)", 19)
  | (IR.Prim.tmap .is_empty), [m] => return (s!"{← expr m 19}.size === 0", 8)
  | (IR.Prim.tmap .to_list), [m] => return (s!"{← rt "treeMapToList"}({← expr m 1})", 19)
  | (IR.Prim.tmap .keys), [m] => return (s!"{← rt "treeMapKeys"}({← expr m 1})", 19)
  | (IR.Prim.tmap .values), [m] => return (s!"{← rt "treeMapValues"}({← expr m 1})", 19)
  | (IR.Prim.tmap .foldl), [f, init, m] => return (s!"{← rt "treeMapFoldl"}({← args [f, init, m]})", 19)
  | (IR.Prim.tmap .set_foldl), [f, init, m] => return (s!"{← rt "treeSetFoldl"}({← args [f, init, m]})", 19)
  | (IR.Prim.tmap .filter), [f, m] => return (s!"{← rt "treeMapFilter"}({← args [f, m]})", 19)
  | (IR.Prim.tmap .set_filter), [f, m] => return (s!"{← rt "treeSetFilter"}({← args [f, m]})", 19)
  | (IR.Prim.tmap .all), [m, f] => return (s!"{← rt "treeMapAll"}({← args [m, f]})", 19)
  | (IR.Prim.tmap .any), [m, f] => return (s!"{← rt "treeMapAny"}({← args [m, f]})", 19)
  | (IR.Prim.tmap .set_all), [m, f] => return (s!"{← rt "treeSetAll"}({← args [m, f]})", 19)
  | (IR.Prim.tmap .set_any), [m, f] => return (s!"{← rt "treeSetAny"}({← args [m, f]})", 19)
  | (IR.Prim.tmap .of_list), [_, xs] => return (s!"{← rt "treeMapOf"}({← expr xs 1})", 19)
  | (IR.Prim.tmap .set_of_list), [_, xs] => return (s!"{← rt "treeSetOf"}({← expr xs 1})", 19)
  | (IR.Prim.tmap .min_key), [m] => return (s!"{← rt "treeMapMinKey"}({← expr m 1})", 19)
  | (IR.Prim.tmap .max_key), [m] => return (s!"{← rt "treeMapMaxKey"}({← expr m 1})", 19)
  -- operations on keys pass the key type's `KeyFn` (`keyArg`) when the
  -- keys are objects: `rt.keyOf` would read their every property (TS audit #3)
  | .map_insert, [m, k, v] => return (s!"{← rt "mapInsert"}({← args [m, k, v]}{← keyArg m k})", 19)
  | .map_insert_if_new, [m, k, v] => return (s!"{← rt "mapInsertIfNew"}({← args [m, k, v]}{← keyArg m k})", 19)
  | .map_get, [m, k] => return (s!"{← rt "mapGet"}({← expr m 1}, {← expr k 1}{← keyArg m k})", 19)
  | .map_get_present, [m, k] =>
    let ka ← keyArg m k
    if ka.isEmpty then return (s!"{← expr m 19}.get({← expr k 1})!", 19)
    return (s!"{← rt "mapGetIn"}({← args [m, k]}{ka})", 19)
  | .map_get_d, [m, k, d] => return (s!"{← rt "mapGetD"}({← args [m, k, d]}{← keyArg m k})", 19)
  | .map_contains, [m, k] => return (s!"{← rt "mapHas"}({← expr m 1}, {← expr k 1}{← keyArg m k})", 19)
  | .map_erase, [m, k] => return (s!"{← rt "mapErase"}({← args [m, k]}{← keyArg m k})", 19)
  | .map_size, [m] => return (s!"BigInt({← expr m 19}.size)", 19)
  | .map_is_empty, [m] => return (s!"{← expr m 19}.size === 0", 8)
  | .map_alter, [m, k, f] => return (s!"{← rt "mapAlter"}({← args [m, k, f]}{← keyArg m k})", 19)
  | .map_modify, [m, k, f] => return (s!"{← rt "mapModify"}({← args [m, k, f]}{← keyArg m k})", 19)
  | .map_union, [a, b] => return (s!"{← rt "mapUnion"}({← args [a, b]}{← keyArg a})", 19)
  | .map_inter, [a, b] => return (s!"{← rt "mapInter"}({← args [a, b]}{← keyArg a})", 19)
  | .map_diff, [a, b] => return (s!"{← rt "mapDiff"}({← args [a, b]}{← keyArg a})", 19)
  | .map_filter, [f, m] | .set_filter, [f, m] => return (s!"{← rt "mapFilter"}({← args [f, m]}{← keyArg m})", 19)
  | .map_all, [m, f] | .set_all, [m, f] => return (s!"{← rt "mapAll"}({← args [m, f]})", 19)
  | .map_any, [m, f] | .set_any, [m, f] => return (s!"{← rt "mapAny"}({← args [m, f]})", 19)
  | .map_of_list, [xs] =>
    let ka ← match ← typeOf xs with
      | some (.list (.prod k _)) | some (.array (.prod k _)) => pure ((← keyFn? k).map (", " ++ ·) |>.getD "")
      | _ => pure ""
    return (s!"{← rt "mapOfList"}({← expr xs 1}{ka})", 19)
  | .map_insert_many, [m, xs] => return (s!"{← rt "mapInsertMany"}({← args [m, xs]}{← keyArg m})", 19)
  | .set_of_list, [xs] =>
    let ka ← match ← typeOf xs with
      | some (.list k) | some (.array k) => pure ((← keyFn? k).map (", " ++ ·) |>.getD "")
      | _ => pure ""
    return (s!"{← rt "setOfList"}({← expr xs 1}{ka})", 19)
  | .set_insert_many, [m, xs] => return (s!"{← rt "setInsertMany"}({← args [m, xs]}{← keyArg m})", 19)
  | .set_eq, [a, b] => return (s!"{← rt "setEq"}({← args [a, b]}{← keyArg a})", 19)
  -- entries in the host's order, only where Lean's order cannot matter
  | .map_keys, [m] => return (s!"[...{← expr m 19}.keys()]", 20)
  | .map_to_list, [m] => return (s!"[...{← expr m 19}.entries()]", 20)
  | .map_values, [m] => return (s!"[...{← expr m 19}.values()]", 20)
  | .option_none, [] => return ("null", 20)
  | .option_some, [x] => exprP x
  | .option_some_boxed, [x] => return (s!"\{ some: {← expr x 2} }", 20)
  | .option_get_d_boxed, [o, d] => return (s!"{← rt "optionGetDBoxed"}({← args [o, d]})", 19)
  | .option_map_boxed_in, [f, o] => return (s!"{← rt "optionMapBoxedIn"}({← args [f, o]})", 19)
  | .option_map_boxed_out, [f, o] => return (s!"{← rt "optionMapBoxedOut"}({← args [f, o]})", 19)
  | .option_map_boxed_both, [f, o] => return (s!"{← rt "optionMapBoxedBoth"}({← args [f, o]})", 19)
  | .list_find_boxed, [p, xs] => return (s!"{← rt "listFindBoxed"}({← args [p, xs]})", 19)
  | .list_head_boxed, [xs] => return (s!"{← rt "listHeadBoxed"}({← args [xs]})", 19)
  | .list_last_boxed, [xs] => return (s!"{← rt "listLastBoxed"}({← args [xs]})", 19)
  | .list_filter_map_boxed, [f, xs] => return (s!"{← rt "filterMapBoxed"}({← args [f, xs]})", 19)
  | .map_get_boxed, [m, k] => return (s!"{← rt "mapGetBoxed"}({← args [m, k]}{← keyArg m k})", 19)
  | .map_alter_boxed, [m, k, f] => return (s!"{← rt "mapAlterBoxed"}({← args [m, k, f]}{← keyArg m k})", 19)
  | .prod_mk, [a, b] => return (s!"[{← args [a, b]}] as const", 2)
  | .prod_fst, [p] => return (s!"{← expr p 19}[0]", 19)
  | .prod_snd, [p] => return (s!"{← expr p 19}[1]", 19)
  | .except_ok, [x] => return (s!"\{ ok: {← expr x 1} }", 20)
  | .except_error, [x] => return (s!"\{ error: {← expr x 1} }", 20)
  | op, as => return (s!"{← rt op.name}({← args as})", 19)

/-- `start`/`stop` arguments that cover the whole array `xs`. -/
partial def fullRange (xs a b : IR.Expr) : Bool :=
  match a, b with
  | .lit (.nat 0), .prim .array_size [ys] => (Expr.toJson xs).compress == (Expr.toJson ys).compress
  | _, _ => false

/-- An `Array` function with `start`/`stop` arguments: the native method
over the whole array, else a runtime helper. `margs` are the arguments
without the range. -/
partial def ranged (method helper : String) (margs : List IR.Expr) (xs a b : IR.Expr) :
    PM (String × Nat) := do
  if fullRange xs a b then
    let rest := margs.filter fun e => (Expr.toJson e).compress != (Expr.toJson xs).compress
    return (s!"{← expr xs 19}.{method}({← args rest})", 19)
  return (s!"{← rt helper}({← args (margs ++ [a, b])})", 19)

-- Statements

partial def block (b : List Stmt) (ind : Nat) : PM String := do
  let mut out := ""
  for s in b do
    out := out ++ (← stmt s ind)
  return out

partial def stmt (s : Stmt) (ind : Nat) : PM String := withReader ({ · with ind }) do
  let pad := String.join (List.replicate ind "  ")
  match s with
  | .let_ n t e =>
    -- (and where a list, option, … holds an enum: `["north", ...x]` would
    -- widen to `string[]`, TS2322)
    let types := (← read).types
    -- (and a copy of a variable the loop reassigns from the copy:
    -- `const r = result; result = f(r)` is TS7022 without one)
    let mutables := (← get).mutables
    let copiesMutable := match e with | .var x => mutables.contains x | _ => false
    -- (and where a list, option, pair, … is built around an object literal
    -- of a user type: `[{ st: { tag: "a" } }, ...xs]` widens `tag` to
    -- `string`, TS2322; tests: Fixtures/ListLiteralUnion.lean)
    let builtAround := !(t matches .named ..) && mentionsUserType types t && hasConstruct e
    let annot ← if needsAnnot e || copiesMutable || builtAround || (mentionsEnum types t && !(t matches .named ..) && !(e matches .var _))
      then (do pure s!": {← ty t}") else pure ""
    let v ← expr e 1
    -- a copy of a union-typed variable assigned in a loop is cast to its
    -- type: TS would narrow it by the loop's assignments, which can depend
    -- on the copy (TS7022), and an annotation alone still narrows
    let muts := (← get).mutables
    let isUnion := match t with
      | .named tn _ => match types.get? tn with | some (.union ..) => true | _ => false
      | _ => false
    let v ← match e with
      | .var x => if muts.contains x && isUnion then (do pure s!"{v} as {← ty t}") else pure v
      | _ => pure v
    addLocal n t
    return s!"{pad}const {n}{annot} = {v};\n"
  | .declare n t =>
    addLocal n t; modify fun st => { st with mutables := st.mutables.insert n }
    return s!"{pad}let {n}: {← ty t};\n"
  | .var_ n t e =>
    addLocal n t; modify fun st => { st with mutables := st.mutables.insert n }
    return s!"{pad}let {n}: {← ty t} = {← expr e 1};\n"
  | .assign [(n, e)] => return s!"{pad}{n} = {← expr e 1};\n"
  | .assign ts =>
    return s!"{pad}[{", ".intercalate (ts.map (·.1))}] = [{← args (ts.map (·.2))}];\n"
  | .continue_ => return s!"{pad}continue;\n"
  | .return_ e => return s!"{pad}return {← expr e 0};\n"
  | .unreachable_ => return s!"{pad}return {← rt "unreachable"}();\n"
  | .loop b => return s!"{pad}while (true) \{\n{← block b (ind + 1)}{pad}}\n"
  | .if_ c t e =>
    let r ← ifChain c t e ind
    return if r.isEmpty then "" else s!"{pad}{r}\n"
  | .match_ d t arms dflt => matchStmt d t arms dflt ind

partial def ifChain (c : IR.Expr) (t e : List Stmt) (ind : Nat) : PM String := do
  let pad := String.join (List.replicate ind "  ")
  let cs ← expr c 0
  let tb ← block t (ind + 1)
  -- (no empty block, which linters flag: `no-empty`; the IR's conditions
  -- have no effects, so an `if` with nothing in it goes)
  let rest ← match e with
    | [.if_ c2 t2 e2] => do
      let r ← ifChain c2 t2 e2 ind
      pure (if r.isEmpty then none else some r)
    | _ => do
      let eb ← block e (ind + 1)
      pure (if eb.isEmpty then none else some s!"\{\n{eb}{pad}}")
  match tb.isEmpty, rest with
  | true, none => return ""
  | true, some r =>
    if e matches [.if_ ..] then return s!"if ({cs}) \{\n{pad}} else {r}"
    return s!"if (!({cs})) {r}"
  | false, none => return s!"if ({cs}) \{\n{tb}{pad}}"
  | false, some r => return s!"if ({cs}) \{\n{tb}{pad}} else {r}"

/-- Bindings of an arm's fields that its body uses. -/
partial def binds (scrut : String) (bs : List (String × String)) (body : List Stmt)
    (access : String → PM String := fun f => pure s!"{scrut}.{fieldId f}") (ind : Nat) : PM String := do
  let pad := String.join (List.replicate ind "  ")
  let counts := countBlock none {} body
  let mut out := ""
  for (f, l) in bs do
    if counts.contains l then
      out := out ++ s!"{pad}const {l} = {← access f};\n"
  return out

partial def armOf (arms : List Arm) (dflt : Option (List Stmt)) (c : String) :
    List (String × String) × List Stmt :=
  match arms.find? (fun | .mk n _ _ => n == c) with
  | some (.mk _ bs b) => (bs, b)
  | none => ([], dflt.getD [.unreachable_])

partial def matchStmt (d : IR.Expr) (t : Ty) (arms : List Arm) (dflt : Option (List Stmt)) (ind : Nat) :
    PM String := do
  let pad := String.join (List.replicate ind "  ")
  let pad1 := pad ++ "  "
  let x ← expr d 19
  let twoWay (cond : String) (a b : String) (accessA accessB : String → PM String) (negCond := s!"!({cond})") := do
    let (bsA, bodyA) := armOf arms dflt a
    let (bsB, bodyB) := armOf arms dflt b
    let ta := (← binds x bsA bodyA accessA (ind + 1)) ++ (← block bodyA (ind + 1))
    let tb := (← binds x bsB bodyB accessB (ind + 1)) ++ (← block bodyB (ind + 1))
    -- (no empty block, which linters flag: `no-empty`)
    if ta.isEmpty && tb.isEmpty then return ""
    if ta.isEmpty then return s!"{pad}if ({negCond}) \{\n{tb}{pad}}\n"
    if tb.isEmpty then return s!"{pad}if ({cond}) \{\n{ta}{pad}}\n"
    return s!"{pad}if ({cond}) \{\n{ta}{pad}} else \{\n{tb}{pad}}\n"
  match t with
  | .list et =>
    let et ← ty et
    twoWay s!"{x}.length === 0" "nil" "cons" (fun _ => pure "")
      (fun f => pure (if f == "head" then s!"{x}[0] as {et}" else s!"{x}.slice(1)")) s!"{x}.length !== 0"
  | .option et =>
    twoWay s!"{x} === null" "none" "some" (fun _ => pure "")
      (fun _ => pure (if et.nullable then s!"{x}.some" else x)) s!"{x} !== null"
  | .except .. => twoWay s!"\"ok\" in {x}" "ok" "error" (fun f => pure s!"{x}.{f}") (fun f => pure s!"{x}.{f}")
  | .named n _ =>
    let decl := (← read).types[n]?
    let isEnum := match decl with | some (.enum ..) => true | _ => false
    let tag := if isEnum then x else s!"{x}.tag"
    let mut out := s!"{pad}switch ({tag}) \{\n"
    for .mk c bs b in arms do
      out := out ++ s!"{pad1}case {jsonString ((decl.map (ctorStr · c)).getD c)}: \{\n{← binds x bs b (ind := ind + 2)}{← block b (ind + 2)}"
      out := out ++ (if terminates b then "" else s!"{pad1}  break;\n") ++ s!"{pad1}}\n"
    if let some b := dflt then
      out := out ++ s!"{pad1}default: \{\n{← block b (ind + 2)}"
      out := out ++ (if terminates b then "" else s!"{pad1}  break;\n") ++ s!"{pad1}}\n"
    else if let some d := decl then
      -- a tag no constructor has (a value from `any`, or JSON read without
      -- the codecs): a named error, not a fall-through (TS audit #15)
      out := out ++ s!"{pad1}default:\n{pad1}  return {← rt "badTag"}({jsonString d.name.toString}, {x});\n"
    return out ++ s!"{pad}}\n"
  | _ => return s!"{pad}{← rt "unreachable"}(); // unsupported match\n"

/-- Does control never fall off the end of `b`? -/
partial def terminates (b : List Stmt) : Bool :=
  match b.getLast? with
  | some (.return_ _) | some .continue_ | some .unreachable_ => true
  -- a loop is left only by `return` (the IR has no `break`): a `break;`
  -- after it is unreachable (TS7027 under `allowUnreachableCode: false`)
  | some (.loop _) => true
  | some (.if_ _ t e) => terminates t && terminates e
  | some (.match_ _ _ arms d) =>
    arms.all (fun | .mk _ _ b => terminates b) && (d.map terminates).getD true
  | _ => false

/-- Whether `t` contains an enum type (a union of string literals, which
tsc widens to `string` in an unannotated array or object). -/
partial def mentionsEnum (types : Std.HashMap Name TypeDecl) : Ty → Bool
  | .named n as => (match types.get? n with | some (.enum ..) => true | _ => false) || as.any (mentionsEnum types)
  | .list t | .array t | .option t => mentionsEnum types t
  | .except a b | .prod a b | .map a b | .tmap a b => mentionsEnum types a || mentionsEnum types b
  | _ => false

/-- Does `t` mention a type declared in the program (a structure, union or
enum)? -/
partial def mentionsUserType (types : Std.HashMap Name TypeDecl) : Ty → Bool
  | .named n as => types.contains n || as.any (mentionsUserType types)
  | .list t | .array t | .option t => mentionsUserType types t
  | .except a b | .prod a b | .map a b | .tmap a b => mentionsUserType types a || mentionsUserType types b
  | _ => false

/-- Does `e` build an object literal (a constructor) outside any lambda? -/
partial def hasConstruct : IR.Expr → Bool
  | .construct .. => true
  | .call _ as | .prim _ as => as.any hasConstruct
  | .apply f as => hasConstruct f || as.any hasConstruct
  | .field e _ => hasConstruct e
  | _ => false

partial def needsAnnot : IR.Expr → Bool
  | .prim .list_at _ | .prim .list_nil _ | .prim .array_empty _ | .prim .map_empty _ | .prim (IR.Prim.tmap .empty) _ | .prim .option_none _ | .prim .except_ok _ | .prim .except_error _ => true
  | .prim .array_own [e] => needsAnnot e
  | .construct .. => true
  -- a generic function with no arguments (`Array.instInhabited`): only the
  -- annotation instantiates it
  | .call _ [] => true
  | _ => false
end


/-! ## Printing the syntax tree

`Leanto/Backend/TSAst.lean` is what is printed, so this only concatenates:
the old printer's text, from a tree. `tests/target-ts/` parses the text back and
checks it is the tree. -/

def binSym : Ast.BinOp → String
  | .add => "+" | .sub => "-" | .mul => "*" | .eqq => "===" | .neq => "!=="
  | .lt => "<" | .le => "<=" | .and => "&&" | .or => "||" | .nullish => "??"

mutual
partial def pE : Ast.TExpr → PM String
  | .id n => return n
  | .big n => return s!"{n}n"
  | .num n => return toString n
  | .str s => return jsonString s
  | .bool b => return toString b
  | .undef => return "undefined"
  | .null => return "null"
  | .paren e => return s!"({← pE e})"
  | .bin op a b => return s!"{← pE a} {binSym op} {← pE b}"
  | .un .not a => return s!"!{← pE a}"
  | .un .neg a => return s!"-{← pE a}"
  | .call f as => return s!"{← useSymbol f}({← pEs as})"
  | .rt f as => return s!"{← rt f}({← pEs as})"
  | .member e f => return s!"{← pE e}.{fieldId f}"
  | .prop e n => return s!"{← pE e}.{n}"
  | .method e n as => return s!"{← pE e}.{n}({← pEs as})"
  | .index e i => return s!"{← pE e}[{← pE i}]"
  | .arr xs => return s!"[{← pEs xs}]"
  | .cast e t => return s!"{← pE e} as {← ty t}"
  | .asConst e => return s!"{← pE e} as const"
  | .obj tag ps => do
    let fs ← ps.mapM fun (n, e) => do
      let v ← pE e
      let n := fieldId n
      return if v == n then n else s!"{n}: {v}"
    match tag with
    | some t => return s!"\{ {", ".intercalate (s!"tag: {jsonString t}" :: fs)} }"
    | none => return if fs.isEmpty then "{}" else s!"\{ {", ".intercalate fs} }"
  | .kv1 k e => return s!"\{ {k}: {← pE e} }"
  | .inn k e => return s!"{jsonString k} in {← pE e}"
  | .tagOf e => return s!"{← pE e}.tag"
  | .bigintOf e => return s!"BigInt({← pE e})"
  | .opq _ _ f => pE f
  | .gcall f as => return s!"{f}({← pEs as})"
  | .spread e => return s!"...{← pE e}"
  | .nonnull e => return s!"{← pE e}!"
  | .lam ps used r b => do
    let ps ← (ps.zip used).mapM fun ((n, t), u) => return s!"{if u then n else "_" ++ n}: {← ty t}"
    return s!"({", ".intercalate ps}): {← ty r} => {← pE b}"
  | .app f as => return s!"{← pE f}({← pEs as})"

partial def pEs (as : List Ast.TExpr) : PM String := do
  return ", ".intercalate (← as.mapM pE)

partial def pBlock (b : List Ast.TStmt) (ind : Nat) : PM String := do
  let mut out := ""
  for s in b do
    out := out ++ (← pStmt s ind)
  return out

partial def pElse (e : Ast.TElse) (ind : Nat) : PM String := do
  let pad := String.join (List.replicate ind "  ")
  match e with
  | .none => return ""
  | .blk b => return s!" else \{\n{← pBlock b (ind + 1)}{pad}}"
  | .elif c t e => return s!" else {← pIf c t e ind}"

partial def pIf (c : Ast.TExpr) (t : List Ast.TStmt) (e : Ast.TElse) (ind : Nat) : PM String := do
  let pad := String.join (List.replicate ind "  ")
  let cs ← pE c
  let tb ← pBlock t (ind + 1)
  return s!"if ({cs}) \{\n{tb}{pad}}{← pElse e ind}"

partial def pStmt (s : Ast.TStmt) (ind : Nat) : PM String := do
  let pad := String.join (List.replicate ind "  ")
  match s with
  | .const n used annot e =>
    if !used then return "" else
    let a ← match annot with | some t => pure s!": {← ty t}" | none => pure ""
    return s!"{pad}const {n}{a} = {← pE e};\n"
  | .letD n t => return s!"{pad}let {n}: {← ty t};\n"
  | .letI n t e => return s!"{pad}let {n}: {← ty t} = {← pE e};\n"
  | .assign n e => return s!"{pad}{n} = {← pE e};\n"
  | .assignMany ns es => return s!"{pad}[{", ".intercalate ns}] = [{← pEs es}];\n"
  | .ret e => return s!"{pad}return {← pE e};\n"
  | .cont => return s!"{pad}continue;\n"
  | .brk => return s!"{pad}break;\n"
  | .loop b => return s!"{pad}while (true) \{\n{← pBlock b (ind + 1)}{pad}}\n"
  | .ifS c t e => return s!"{pad}{← pIf c t e ind}\n"
  | .switch d cases dflt =>
    let pad1 := pad ++ "  "
    let x ← pE d
    let mut out := s!"{pad}switch ({x}) \{\n"
    for (label, b) in cases do
      out := out ++ s!"{pad1}case {jsonString label}: \{\n{← pBlock b (ind + 2)}{pad1}}\n"
    match dflt with
    | .none => pure ()
    | .blk b => out := out ++ s!"{pad1}default: \{\n{← pBlock b (ind + 2)}{pad1}}\n"
    | .bad t v => out := out ++ s!"{pad1}default:\n{pad1}  return {← rt "badTag"}({jsonString t}, {← pE v});\n"
    return out ++ s!"{pad}}\n"
end


/-! ### The tree as JSON, for the round-trip test

`tests/target-ts/` parses the printed text with TypeScript's own parser and
converts that parse to this shape (parentheses kept, shorthand properties
spelled out, `undefined` and `null` as literals): the two must be equal. A
call names its function by the identifier the printer wrote. -/

open Lean (Json) in
mutual
partial def dE : Ast.TExpr → PM Json
  | .id n => return Json.mkObj [("k", Json.str "id"), ("n", n)]
  | .big n => return Json.mkObj [("k", Json.str "big"), ("v", toString n)]
  | .num n => return Json.mkObj [("k", Json.str "num"), ("v", toString n)]
  | .str s => return Json.mkObj [("k", Json.str "str"), ("v", s)]
  | .bool b => return Json.mkObj [("k", Json.str "bool"), ("v", b)]
  | .undef => return Json.mkObj [("k", Json.str "undef")]
  | .null => return Json.mkObj [("k", Json.str "null")]
  | .paren e => return Json.mkObj [("k", Json.str "paren"), ("e", ← dE e)]
  | .bin op a b => return Json.mkObj [("k", Json.str "bin"), ("op", binSym op), ("a", ← dE a), ("b", ← dE b)]
  | .un .not a => return Json.mkObj [("k", Json.str "un"), ("op", Json.str "!"), ("a", ← dE a)]
  | .un .neg a => return Json.mkObj [("k", Json.str "un"), ("op", Json.str "-"), ("a", ← dE a)]
  | .call f as => do
    let callee := Json.mkObj [("k", Json.str "id"), ("n", ← useSymbol f)]
    return Json.mkObj [("k", Json.str "call"), ("f", callee), ("args", Json.arr (← as.mapM dE).toArray)]
  | .rt f as => do
    let callee := Json.mkObj [("k", Json.str "mem"), ("e", Json.mkObj [("k", Json.str "id"), ("n", Json.str "rt")]), ("p", f)]
    return Json.mkObj [("k", Json.str "call"), ("f", callee), ("args", Json.arr (← as.mapM dE).toArray)]
  | .member e f => return Json.mkObj [("k", Json.str "mem"), ("e", ← dE e), ("p", fieldId f)]
  | .prop e n => return Json.mkObj [("k", Json.str "mem"), ("e", ← dE e), ("p", n)]
  | .method e n as => do
    let callee := Json.mkObj [("k", Json.str "mem"), ("e", ← dE e), ("p", n)]
    return Json.mkObj [("k", Json.str "call"), ("f", callee), ("args", Json.arr (← as.mapM dE).toArray)]
  | .index e i => return Json.mkObj [("k", Json.str "idx"), ("e", ← dE e), ("i", ← dE i)]
  | .arr xs => return Json.mkObj [("k", Json.str "arr"), ("xs", Json.arr (← xs.mapM dE).toArray)]
  | .cast e t => return Json.mkObj [("k", Json.str "as"), ("e", ← dE e), ("t", ← ty t)]
  | .asConst e => return Json.mkObj [("k", Json.str "as"), ("e", ← dE e), ("t", Json.str "const")]
  | .obj tag ps => do
    let fs ← ps.mapM fun (n, e) => return Json.mkObj [("n", fieldId n), ("v", ← dE e)]
    let fs := match tag with
      | some t => Json.mkObj [("n", Json.str "tag"), ("v", Json.mkObj [("k", Json.str "str"), ("v", t)])] :: fs
      | none => fs
    return Json.mkObj [("k", Json.str "obj"), ("props", Json.arr fs.toArray)]
  | .kv1 k e => return Json.mkObj [("k", Json.str "obj"), ("props", Json.arr #[Json.mkObj [("n", k), ("v", ← dE e)]])]
  | .inn k e => return Json.mkObj [("k", Json.str "in"), ("n", k), ("e", ← dE e)]
  | .tagOf e => return Json.mkObj [("k", Json.str "mem"), ("e", ← dE e), ("p", Json.str "tag")]
  | .bigintOf e => do
    let callee := Json.mkObj [("k", Json.str "id"), ("n", Json.str "BigInt")]
    return Json.mkObj [("k", Json.str "call"), ("f", callee), ("args", Json.arr #[← dE e])]
  | .opq _ _ f => dE f
  | .gcall f as => do
    -- a dotted global (`BigInt.asUintN`) reads as member accesses
    let callee := match f.splitOn "." with
      | n :: ms => ms.foldl (fun e m => Json.mkObj [("k", Json.str "mem"), ("e", e), ("p", Json.str m)])
          (Json.mkObj [("k", Json.str "id"), ("n", Json.str n)])
      | [] => Json.mkObj [("k", Json.str "id"), ("n", Json.str f)]
    return Json.mkObj [("k", Json.str "call"), ("f", callee), ("args", Json.arr (← as.mapM dE).toArray)]
  | .spread e => return Json.mkObj [("k", Json.str "spread"), ("e", ← dE e)]
  | .nonnull e => return Json.mkObj [("k", Json.str "nn"), ("e", ← dE e)]
  | .lam ps used r b => do
    let ps ← (ps.zip used).mapM fun ((n, t), u) => do
      return Json.mkObj [("n", Json.str (if u then n else "_" ++ n)), ("t", Json.str (← ty t))]
    return Json.mkObj [("k", Json.str "arrow"), ("ps", Json.arr ps.toArray), ("r", Json.str (← ty r)), ("b", ← dE b)]
  | .app f as => return Json.mkObj [("k", Json.str "call"), ("f", ← dE f), ("args", Json.arr (← as.mapM dE).toArray)]

partial def dBlock (b : List Ast.TStmt) : PM Json := do
  let mut out : Array Json := #[]
  for s in b do
    if let some j ← dStmt s then out := out.push j
  return Json.arr out

partial def dIf (c : Ast.TExpr) (t : List Ast.TStmt) (e : Ast.TElse) : PM Json := do
  let els ← match e with
    | .none => pure Json.null
    | .blk b => pure (Json.mkObj [("k", Json.str "blk"), ("b", ← dBlock b)])
    | .elif c t e => dIf c t e
  return Json.mkObj [("k", Json.str "if"), ("c", ← dE c), ("t", ← dBlock t), ("e", els)]

/-- `none` for a statement the printer leaves out (a binding nothing reads). -/
partial def dStmt (s : Ast.TStmt) : PM (Option Json) := do
  match s with
  | .const n used annot e =>
    if !used then return none else
    let t ← match annot with | some t => pure (Json.str (← ty t)) | none => pure Json.null
    return some (Json.mkObj [("k", Json.str "const"), ("n", n), ("t", t), ("e", ← dE e)])
  | .letD n t => return some (Json.mkObj [("k", Json.str "let"), ("n", n), ("t", ← ty t), ("e", Json.null)])
  | .letI n t e => return some (Json.mkObj [("k", Json.str "let"), ("n", n), ("t", ← ty t), ("e", ← dE e)])
  | .assign n e => return some (Json.mkObj [("k", Json.str "assign"), ("n", n), ("e", ← dE e)])
  | .assignMany ns es =>
    return some (Json.mkObj [("k", Json.str "assignm"), ("ns", Json.arr (ns.map Json.str).toArray),
      ("es", Json.arr (← es.mapM dE).toArray)])
  | .ret e => return some (Json.mkObj [("k", Json.str "ret"), ("e", ← dE e)])
  | .cont => return some (Json.mkObj [("k", Json.str "cont")])
  | .brk => return some (Json.mkObj [("k", Json.str "brk")])
  | .loop b => return some (Json.mkObj [("k", Json.str "while"), ("b", ← dBlock b)])
  | .ifS c t e => return some (← dIf c t e)
  | .switch d cases dflt =>
    let cs ← cases.mapM fun (l, b) => return Json.mkObj [("l", l), ("b", ← dBlock b)]
    let df ← match dflt with
      | .none => pure Json.null
      | .blk b => pure (Json.mkObj [("k", Json.str "blk"), ("b", ← dBlock b)])
      | .bad t v => pure (Json.mkObj [("k", Json.str "bad"), ("ty", t), ("x", ← dE v)])
    return some (Json.mkObj [("k", Json.str "switch"), ("d", ← dE d), ("cases", Json.arr cs.toArray), ("dflt", df)])
end

/-! ## Declarations -/

def typeParams (ps : List String) : String :=
  if ps.isEmpty then "" else s!"<{", ".intercalate (ps.map typeVar)}>"

/-- A function's type parameters, each `extends {}`: generic code only runs
at types that are not nullable (calls at `Option`/`Unit` go to copies,
docs/design.md §3.3), and the bound makes tsc reject a host call such as
`lastOf<bigint | null>` or `lastOf<undefined>` (TS audit #12). -/
def fnTypeParams (ps : List String) : String :=
  if ps.isEmpty then "" else s!"<{", ".intercalate (ps.map fun p => s!"{typeVar p} extends \{}")}>"

/-- `export`, or for a declaration host code does not see, nothing (used
only in its own file) or `/** @internal */ export` (another generated module
uses it). Types are erased, so a hidden one is always exported as internal:
some are named only by the code of other files' signatures. -/
def exportKw (n : Name) (isType : Bool := false) : PM String := do
  let m := (← read).mod
  if !m.isHidden n then return "export "
  -- an invariant's check is called by the codec file
  if m.isLocal n && !isType && !m.checkFns.contains n then return ""
  return "/** @internal */ export "

def typeDecl (d : TypeDecl) : PM String := do
  let name ← useSymbol d.name
  let exp ← exportKw d.name (isType := true)
  let fields (fs : List Field) : PM (List String) := fs.mapM fun f => return s!"readonly {fieldId f.name}: {← ty f.ty}"
  match d with
  | .struct _ ps fs =>
    let lines ← fields fs
    return s!"{exp}interface {name}{typeParams ps} \{\n{String.join (lines.map (s!"  {·};\n"))}}\n"
  | .enum _ cs ts => return s!"{exp}type {name} = {" | ".intercalate (cs.map (jsonString ∘ enumTag cs ts))};\n"
  | .union _ ps cs =>
    let alts ← cs.mapM fun c => do
      let fs ← fields c.fields
      return s!"  | \{ {"; ".intercalate (s!"readonly tag: {jsonString c.jsonTag}" :: fs)} }"
    return s!"{exp}type {name}{typeParams ps} =\n{"\n".intercalate alts};\n"

def fnDecl (f : FnDecl) : PM String := do
  -- locals print as they are (Lower already keeps them clear of keywords),
  -- so this only guards against a future renaming
  let f := f.uniqueLocals id
  modify fun st => { st with locals := f.params.foldl (fun m (n, t) => m.insert n t) {}, mutables := {} }
  let name ← useSymbol f.name
  -- unused parameters are `_`-prefixed (`noUnusedParameters`)
  let used := countBlock none {} f.body
  let ps ← f.params.mapM fun (n, t) => return s!"{if used.contains n then n else "_" ++ n}: {← ty t}"
  let src := match f.source with
    | some l => s!" ({l.file}:{l.line})"
    | none => ""
  let exp ← exportKw f.name
  -- arguments from host code (a `@[leanto]` function's) are checked on
  -- entry (`checkStmt`, TS audit #15): a value no Lean value is like throws
  -- a `TypeError`/`RangeError` naming it. By default in O(1) per argument
  -- (not the elements of lists, arrays and maps, nor the recursive parts of
  -- recursive types); `rt.setArgChecks("deep")` checks those too.
  let checks ← if !f.exported then pure "" else do
    let mut out := ""
    for (n, t) in f.params do
      unless used.contains n do continue
      if let some c ← checkStmt t n (jsonString n) "\"\"" then out := out ++ s!"  {c}\n"
    pure out
  -- a consuming entry point (Leanto/Own.lean) says what it consumes
  let lean := match f.body, f.doc with
    | _ :: rest, some d =>
      if let some (.return_ (.prim .consume_ret _)) := rest.getLast? then s!"{d.replace "*/" "* /"}{src}"
      else s!"Lean: `{f.name}`{src}"
    | _, _ => s!"Lean: `{f.name}`{src}"
  -- the contract block (`gen --proofs`), one comment line per line of it
  let doc := match Common.docLines f with
    | [] => s!"/** {lean} */\n"
    | ls => "/**\n" ++ String.join ((lean :: ls).map fun (l : String) => s!" * {l.replace "*/" "* /"}\n") ++ " */\n"
  -- the body: from the syntax tree where the translator takes the function
  -- (`TSLower.lean`, the subset the proof covers), else as it always was
  -- The text is always the old printer's: a tree is the function's tree only when the
  -- checker (`Check.chkFn`, proved sound in Correctness/Target/TS/Check.lean) accepts it and
  -- its printed text is that same text, so the output does not depend on the translator.
  let ctx ← read
  let lowered := if ctx.useAst then Lower.lowerFnK ctx.types (Lower.eraseFixed f) else none
  let retTy ← ty f.ret
  -- an entry point turns the host's stack overflow into a leanto error that
  -- names it (`rt.tooDeep`; docs/limitations.md, "Recursion depth")
  let entry := f.exported
  let ind := if entry then 2 else 1
  let st0 ← get
  let treeTxt ← match lowered with
    | some tf => do pure (some (← pBlock tf.body ind))
    | none => pure none
  set st0
  let oldTxt ← block f.body ind
  let verdict := match lowered with
    | none => "untranslated"
    | some tf =>
      let sig := fun g => ctx.sigs[g]?.map fun (_, ts, r) => (ts.map Check.paramKind, Check.tyKind r)
      if !Check.chkFn { types := ctx.types, ok := fun _ => true, sig } tf f then "rejected"
      else if treeTxt != some oldTxt then "text differs"
      else "tree"
  modify fun st => { st with treeLog := st.treeLog.push (f.name, verdict, f, lowered) }
  let body ← if !entry then pure oldTxt else do
    let td ← rt "tooDeep"
    pure s!"  try \{\n{oldTxt}  } catch (e) \{\n    throw {td}(e, {jsonString name});\n  }\n"
  let text := s!"{doc}{exp}function {name}{fnTypeParams f.typeParams}({", ".intercalate ps}): {retTy} \{\n{checks}{body}}\n"
  if ctx.dump && verdict == "tree" then
    if let some tf := lowered then
      let j := Lean.Json.mkObj [("name", name), ("ir", f.name.toString), ("exported", f.exported),
        ("params", Lean.Json.arr (ps.map Lean.Json.str).toArray),
        ("ret", ← ty f.ret), ("body", ← dBlock tf.body)]
      modify fun st => { st with dumps := st.dumps.push (name, j) }
  return text

/-- Print one module. -/
def printModuleWith (m : Module) (symbols : Std.HashMap Name Symbol) (types : Std.HashMap Name TypeDecl)
    (sigs : Std.HashMap Name (List String × List Ty × Ty)) (useAst dump : Bool) :
    String × Array (String × Lean.Json) × Array (Name × String × FnDecl × Option Ast.TFn) :=
  let body : PM String := do
    let ts ← m.types.mapM typeDecl
    let fs ← m.fns.mapM fnDecl
    return "\n".intercalate (ts ++ fs ++ (← get).helpers.toList)
  let own := symbols.fold (fun acc _ s => if s.module == m.name then acc.insert s.ident else acc) {}
  let (body, st) := (body.run { module := m.name, symbols, types, mod := m, own, sigs, useAst, dump }).run {}
  let rtImport := if st.usesRt then [s!"import * as rt from \"{relImport m.name "runtime.ts"}\";"] else []
  let imports := st.imports.toList.toArray.qsort (fun a b => a.1.lt b.1) |>.toList.map fun (mod, ids) =>
    let key (i : String) := if i.startsWith "type " then i.drop 5 |>.toString else i
    let ids := ids.toList.eraseDups.toArray.qsort (fun a b => key a < key b) |>.toList
    s!"import \{ {", ".intercalate ids} } from \"{relImport m.name (modulePath mod)}\";"
  let header := s!"// @generated by leanto from `{m.name}`. Do not edit.\n"
  let imps := rtImport ++ imports
  (header ++ (if imps.isEmpty then "" else "\n".intercalate imps ++ "\n") ++ "\n" ++ body, st.dumps, st.treeLog)

/-- Type parameters renamed apart for every language (Leanto/Backend/TyVars.lean). -/
def renameTyVars (mods : Array Module) : Array Module := TyVars.renameTyVars mods

/-- The TypeScript identifier of each function of `m`: `declIdent`, numbered
where two collide. Exported (`@[leanto]`) functions keep their names first:
`foo?` and `foo_` are both `foo_`, and the first one keeps it. -/
def fnIdents (m : Module) : Std.HashMap Name String :=
  let order := m.fns.filter (·.exported) ++ m.fns.filter (!·.exported)
  IR.declIdents (declIdent m.name) id (order.map (·.name))

/-- All generated files: (root-relative path, contents, the trees of the
functions printed from one when `dump`). `useAst` false prints every body the
old way (the round-trip test compares the two). -/
def generateFull (mods : Array Module) (useAst dump : Bool) :
    Array (String × String × Array (String × Lean.Json) × Array (Name × String × FnDecl × Option Ast.TFn)) := Id.run do
  let mods := renameTyVars mods
  let tids := typeIdents mods
  let mut symbols : Std.HashMap Name Symbol := {}
  let mut types : Std.HashMap Name TypeDecl := {}
  for m in mods do
    for t in m.types do
      symbols := symbols.insert t.name { module := m.name, ident := tids.getD t.name (declIdent m.name t.name), isType := true }
      types := types.insert t.name t
    let ids := fnIdents m
    for f in m.fns do
      symbols := symbols.insert f.name { module := m.name, ident := ids.getD f.name (declIdent m.name f.name), isType := false }
  let sigs : Std.HashMap Name (List String × List Ty × Ty) :=
    mods.foldl (fun acc m => m.fns.foldl (fun acc f => acc.insert f.name (f.typeParams, f.params.map (·.2), f.ret)) acc) {}
  let files := mods.map fun m =>
    let (text, dumps, log) := printModuleWith m symbols types sigs useAst dump
    (modulePath m.name, text, dumps, log)
  return files.push ("runtime.ts", runtimeCanonical, #[], #[])

/-- All generated files: (root-relative path, contents, the trees of the
functions printed from one when `dump`). -/
def generateWith (mods : Array Module) (useAst dump : Bool) :
    Array (String × String × Array (String × Lean.Json)) :=
  (generateFull mods useAst dump).map fun (p, t, d, _) => (p, t, d)

/-- What became of each function's tree (`St.treeLog`): its name, the verdict, the
declaration printed and the tree. -/
def treeLog (mods : Array Module) : Array (Name × String × FnDecl × Option Ast.TFn) :=
  (generateFull mods true false).foldl (fun acc (_, _, _, l) => acc ++ l) #[]


/-- All generated files: (root-relative path, contents). -/
def generate (mods : Array Module) : Array (String × String) :=
  (generateWith mods true false).map fun (p, t, _) => (p, t)

end Leanto.Backend.TS
