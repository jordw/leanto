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

/-- The internal twin of a declaration host code sees (`Ctx.conv`, `Ctx.twins`): its
symbol, printed as the declaration's identifier and `$`. -/
def twinName (n : Name) : Name := .str n "$internal"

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
  /-- Record each function's tree (`St.dumps`), for the round-trip test
  (`tests/target-ts/`). -/
  dump : Bool := false
  /-- Printing a type as host code sees it (`tyH`): a `List` as an array, an `Option` as
  `T | null`, a user type as its host declaration. Inside generated code (`false`) they
  are the Core IR's values (`rt.List`, `rt.Option`, the internal twin of a user type). -/
  host : Bool := false
  /-- The user types whose values differ inside generated code from host code (a field
  holds a list or an option): each has an internal twin declaration (`convTypes`). -/
  conv : Std.HashSet Name := {}
  /-- The functions host code calls whose signature differs inside generated code: each
  has an internal twin, which generated code calls (`twinFns`). -/
  twins : Std.HashSet Name := {}
  /-- The twins another module calls: exported (`@internal`). -/
  twinsShared : Std.HashSet Name := {}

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
  /-- Each function's tree (`fnDecl`), with the checker's verdict: `tree` (`Check.chkFn`
  accepts it, every call allowed) or `rejected`. -/
  treeLog : Array (Name × String × FnDecl × Option Ast.TFn) := #[]
  /-- Forms the tree cannot express, each with the function it is in: the module is refused. -/
  errors : Array String := #[]
  /-- The result type of the function or block-bodied lambda being built (`return`). -/
  ret : Option Ty := none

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
  | .index => return "bigint"
  | .list t => do
    let s ← ty t
    if (← read).host then return if atomic s then s!"readonly {s}[]" else s!"ReadonlyArray<{s}>"
    return s!"{← rt "List"}<{s}>"
  | .array t => do
    let s ← ty t
    return if atomic s then s!"readonly {s}[]" else s!"ReadonlyArray<{s}>"
  | .option t => do
    if (← read).host then
      -- host code sees `T | null`, boxed where `T` can be `null` (`rt.Some`)
      if t.nullable then return s!"{← rt "Some"}<{← ty t}> | null"
      return s!"{← ty t} | null"
    return s!"{← rt "Option"}<{← ty t}>"
  | .except e a => return s!"{← rt "Except"}<{← ty e}, {← ty a}>"
  | .prod a b => return s!"readonly [{← ty a}, {← ty b}]"
  | .map k v => return s!"{← rt "HashMap"}<{← ty k}, {← ty v}>"
  | .tmap k v => return s!"{← rt "TreeMap"}<{← ty k}, {← ty v}>"
  | .fn as r => do
    let ps ← as.mapIdxM fun i a => return s!"a{i}: {← ty a}"
    return s!"(({", ".intercalate ps}) => {← ty r})"
  | .named n as => do
    let ctx ← read
    let id ← useSymbol (if !ctx.host && ctx.conv.contains n then twinName n else n)
    if as.isEmpty then return id
    return s!"{id}<{", ".intercalate (← as.mapM ty)}>"
  | .var n => return typeVar n

/-- `t` as host code sees it (`Ctx.host`). -/
def tyH (t : Ty) : PM String := withReader ({ · with host := true }) (ty t)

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

/-- The type parameters of a declaration. -/
def declParams : TypeDecl → List String
  | .struct _ ps _ | .union _ ps _ => ps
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
  | .option _ => true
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
  | .index => return s!"{← rt "hashBig"}({v})"
  | .bounded _ => return s!"({v} | 0)"
  | .bool => return s!"({v} ? 1 : 0)"
  | .string | .char | .strBuf => return s!"{← rt "hashStr"}({v})"
  | .unit => return "0"
  | .option a => return s!"({v}.tag === \"none\" ? 0 : ({← hashExpr a s!"{v}.val"} + 1) | 0)"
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
    return s!"({a}.tag === \"none\" ? {b}.tag === \"none\" : {b}.tag === \"some\" && {← eqExpr x s!"{a}.val" s!"({b} as typeof {a}).val"})"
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
    | .array x =>
      let h ← hashExpr x "x"
      let e ← eqExpr x "x" "(b[i] as typeof x)"
      return s!"{head}  hash: (v) => v.reduce((h: number, x) => {← rt "hashMix"}(h, {h}), 1),\n" ++
        s!"  eq: (a, b) => a.length === b.length && a.every((x, i) => {e}),\n};\n"
    | .list x =>
      -- over the elements, as an array (`rt.seqElems`)
      let h ← hashExpr x "x"
      let e ← eqExpr x "x" "(ys[i] as typeof x)"
      let el ← rt "seqElems"
      return s!"{head}  hash: (v) => {el}(v).reduce((h: number, x) => {← rt "hashMix"}(h, {h}), 1),\n" ++
        s!"  eq: (a, b) => \{ const xs = {el}(a), ys = {el}(b); return xs.length === ys.length && xs.every((x, i) => {e}); },\n};\n"
    | _ =>
      return s!"{head}  hash: (v) => {← hashExpr t "v"},\n  eq: (a, b) => {← eqExpr t "a" "b"},\n};\n"
end

/-- The `KeyFn` to pass to the map operations for keys of type `t`, if they
need one and `t` is known. -/
def keyFn? (t : Ty) : PM (Option String) := do
  if hasTyVar t || !needsKeyFn (← read).types t then return none
  return some (← keyHelper t)

/-! ## The boundary with host code

Inside generated code a `List` is `rt.List` (cons cells) and an `Option` is `rt.Option`
(tagged): the Core IR's values (runtime.ts, "Lists and options"). Host code keeps the
forms it always had: arrays, `T | null` (boxed where `T` can be `null`). An exported
function whose signature mentions one (`needsConv`) is a wrapper that converts its
arguments in, calls its internal twin (which internal code calls), and converts the
result out. The conversions are helpers of the module, written once per type. -/

/-- The type variables of `t`, each once. -/
partial def tyVarsOf (t : Ty) : List String :=
  (go t).eraseDups
where
  go : Ty → List String
    | .var n => [n]
    | .list a | .array a | .option a => go a
    | .except a b | .prod a b | .map a b | .tmap a b => go a ++ go b
    | .fn as r => as.flatMap go ++ go r
    | .named _ as => as.flatMap go
    | _ => []

/-- Values of `t` have another form inside generated code than in host code. -/
partial def needsConvIn (conv : Std.HashSet Name) : Ty → Bool
  | .list _ | .option _ => true
  | .array t => needsConvIn conv t
  | .except a b | .prod a b | .map a b | .tmap a b => needsConvIn conv a || needsConvIn conv b
  | .fn as r => as.any (needsConvIn conv) || needsConvIn conv r
  | .named n as => conv.contains n || as.any (needsConvIn conv)
  | _ => false

/-- Values of `t` differ inside generated code. -/
def needsConv (t : Ty) : PM Bool := do return needsConvIn (← read).conv t

/-- The user types whose values have another form inside generated code (a field holds a
list or an option, directly or through another such type): the least fixed point. -/
def convTypes (types : Std.HashMap Name TypeDecl) : Std.HashSet Name := Id.run do
  let mut s : Std.HashSet Name := {}
  for _ in [0:types.size + 1] do
    let s' := types.fold (init := s) fun acc n d =>
      if acc.contains n then acc else
      let fs := (declFields d ((declParams d).map Ty.var)).flatMap (·.2)
      if fs.any (needsConvIn acc ·.ty) then acc.insert n else acc
    if s'.size == s.size then break
    s := s'
  return s

mutual
/-- `v : t` converted to the internal form (`toI`) or to the host's: an expression. -/
partial def convE (toI : Bool) (t : Ty) (v : String) : PM String := do
  if !(← needsConv t) then return v
  let elem (a : Ty) : PM (Option String) := do
    if !(← needsConv a) then return none
    return some s!"(x) => {← convE toI a "x"}"
  match t with
  | .list a =>
    match ← elem a, toI with
    | none, true => return s!"{← rt "listOfArray"}({v})"
    | none, false => return s!"{← rt "arrayOfList"}({v})"
    | some f, true => return s!"{← rt "listOfArrayMap"}({v}, {f})"
    | some f, false => return s!"{← rt "arrayOfListMap"}({v}, {f})"
  | .array a =>
    match ← elem a with
    | some f => return s!"{← rt "arrayMap"}({v}, {f})"
    | none => return v
  | .option a =>
    let f := match ← elem a with | some f => s!", {f}" | none => ""
    let fn := match a.nullable, toI with
      | true, true => "optionOfBoxed" | true, false => "boxedOfOption"
      | false, true => "optionOfNullable" | false, false => "nullableOfOption"
    return s!"{← rt fn}({v}{f})"
  | _ => return s!"{← convHelper toI t}({v})"

/-- The helper converting a value of `t` (a pair, an `Except`, a map, a function, a user
type): its identifier. -/
partial def convHelper (toI : Bool) (t : Ty) : PM String := do
  let dir := if toI then "toI" else "toH"
  helper s!"{dir} {repr t}" (← helperBase dir t) fun name => do
    let src ← if toI then tyH t else ty t
    let dst ← if toI then ty t else tyH t
    let tps := tyVarsOf t
    let tp := if tps.isEmpty then "" else s!"<{", ".intercalate (tps.map fun p => s!"{typeVar p} extends \{}")}>"
    let head := s!"function {name}{tp}(v: {src}): {dst} \{\n"
    match t with
    | .prod a b =>
      return s!"{head}  return [{← convE toI a "v[0]"}, {← convE toI b "v[1]"}] as const;\n}\n"
    | .except e a =>
      return s!"{head}  return \"ok\" in v ? \{ ok: {← convE toI a "v.ok"} } : \{ error: {← convE toI e "v.error"} };\n}\n"
    | .map k x =>
      let kf := match ← keyFn? k with | some f => s!", {f}" | none => ""
      return s!"{head}  return {← rt "mapOfList"}([...v].map(([k, x]) => [{← convE toI k "k"}, {← convE toI x "x"}] as const){kf});\n}\n"
    | .tmap k x =>
      return s!"{head}  return {← rt "treeMapOf"}([...v].map(([k, x]) => [{← convE toI k "k"}, {← convE toI x "x"}] as const));\n}\n"
    | .fn as r =>
      let ps := as.mapIdx fun i _ => s!"a{i}"
      let cargs ← (as.zip ps).mapM fun (a, p) => convE (!toI) a p
      return s!"{head}  return ({", ".intercalate ps}) => {← convE toI r s!"v({", ".intercalate cargs})"};\n}\n"
    | .named n args =>
      match (← read).types[n]? with
      | some d@(.struct ..) =>
        let fs := ((declFields d args).head?.map (·.2)).getD []
        let ps ← fs.mapM fun f => do return s!"{fieldId f.name}: {← convE toI f.ty s!"v.{fieldId f.name}"}"
        return s!"{head}  return \{ {", ".intercalate ps} };\n}\n"
      | some d@(.union ..) =>
        let mut cases := ""
        for (tg, fs) in declFields d args do
          let ps ← fs.mapM fun f => do return s!"{fieldId f.name}: {← convE toI f.ty s!"v.{fieldId f.name}"}"
          cases := cases ++ s!"    case {jsonString tg}: return \{ {", ".intercalate (s!"tag: {jsonString tg}" :: ps)} };\n"
        return s!"{head}  switch (v.tag) \{\n{cases}    default: return {← rt "badTag"}({jsonString n.toString}, v);\n  }\n}\n"
      | _ => return s!"{head}  return v;\n}\n"
    | _ => return s!"{head}  return v;\n}\n"
end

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
    -- what the IR's lists and arrays hold (the TypeScript kinds, `coerceTo`)
    | .option_map, [.lambda _ r _, _] => return some (.option r)
    | .option_some, [x] => return (← typeOf x).map .option
    | .option_get_d, [o, _] => return match ← typeOf o with | some (.option t) => some t | _ => none
    | .list_head_d, [xs, _] | .array_get_d, [xs, _, _] | .array_get, [xs, _] | .list_get_bang, [_, xs, _] =>
      return match ← typeOf xs with | some (.list t) | some (.array t) => some t | _ => none
    | .map_get, [m, _] => return match ← typeOf m with | some (.map _ v) => some (.option v) | _ => none
    | .map_get_d, [m, _, _] | .map_get_present, [m, _] =>
      return match ← typeOf m with | some (.map _ v) => some v | _ => none
    | .list_map, [.lambda _ r _, xs] | .list_filter_map, [.lambda _ (.option r) _, xs] =>
      return match ← typeOf xs with
        | some (.array _) => some (.array r)
        | some (.list _) => some (.list r)
        | _ => none
    | .list_filter, [_, xs] | .list_reverse, [xs] | .list_take, [_, xs] | .list_dropn, [_, xs] => typeOf xs
    | _, _ => return none
  | _ => return none

/-! ## Function bodies: IR → the syntax tree (`TSAst.lean`)

Every body is built as a tree here and printed from it (`pBlock`, below): there is no
other path. The tree is what the checker (`TSCheck.chkFn`, proved sound in
Correctness/Target/TS/Check.lean) reads; a function whose tree it accepts is proved
(link 3), the others are printed from the same tree, unproved. A form the tree cannot
express is refused (`St.errors`), never printed some other way. -/

open Ast in
/-- Binary operators: (primitive, operator, precedence). -/
def binOps : List (IR.Prim × BinOp × Nat) := [
  (.nat_add, .add, 11), (.nat_mul, .mul, 12), (.string_append, .add, 11),
  (.nat_eq, .eqq, 8), (.string_eq, .eqq, 8), (.bool_eq, .eqq, 8), (.enum_eq, .eqq, 8),
  (.n53_eq, .eqq, 8), (.n53_lt, .lt, 9), (.n53_le, .le, 9),
  (.i53_eq, .eqq, 8), (.i53_lt, .lt, 9), (.i53_le, .le, 9),
  (.nat_lt, .lt, 9), (.nat_le, .le, 9),
  (.int_add, .add, 11), (.int_sub, .sub, 11), (.int_mul, .mul, 12),
  (.int_eq, .eqq, 8), (.int_lt, .lt, 9), (.int_le, .le, 9),
  ((IR.Prim.float .eq), .eqq, 8), ((IR.Prim.float .lt), .lt, 9), ((IR.Prim.float .le), .le, 9),
  (.bool_and, .and, 4), (.bool_or, .or, 3)]

/-- `float_to_uint64` → `Uint64`: the width part of a to/from-float
conversion primitive, capitalized (the TS runtime's `floatToUint64`, …). -/
def simp (op : IR.Prim) : String :=
  match op.name.splitOn "_" with
  | _ :: "to" :: rest | _ :: "from" :: rest => String.join (rest.map String.capitalize)
  | _ => op.name

/-- Record a form the tree cannot express: the function is refused. -/
def refuse (msg : String) : PM Unit :=
  modify fun st => { st with errors := st.errors.push msg }

/-- Statements that print nothing (bindings of fields nothing reads). -/
def printsNothing (b : List Ast.TStmt) : Bool :=
  b.all fun | .const _ false _ _ => true | _ => false

/-- Does the text of the tree start with `{`? (An arrow body that does is parenthesized.) -/
def startsBrace : Ast.TExpr → Bool
  | .obj .. | .kv1 .. => true
  | .bin _ a _ | .member a _ | .prop a _ | .method a _ _ | .index a _ | .cast a _ | .asConst a
  | .nonnull a | .app a _ | .opq _ _ a | .cond a _ _ => startsBrace a
  | _ => false

/-- A runtime call `rt.f(args)` at precedence 19: a `hof` node when `f` is a higher-order
function the tree evaluator models and its function operand an arrow with an expression body. -/
def rtc (f : String) (xs : List Ast.TExpr) : Ast.TExpr × Nat :=
  if Ast.hofFirst.contains f then
    match xs with
    | .lam ps us r b :: rest => (.hof f ps us r b rest, 19)
    | _ => (.rt f xs, 19)
  else if Ast.hofLast.contains f then
    match xs.reverse with
    | .lam ps us r b :: rest => (.hof f ps us r b rest.reverse, 19)
    | _ => (.rt f xs, 19)
  else (.rt f xs, 19)

/-- The sequence primitives written as the checked forms of `TSLower.opqTpl` (`seqPrim`). -/
def checkedSeq : List IR.Prim :=
  [.list_cons, .list_reverse, .list_append, .list_length, .list_is_empty, .list_head_d,
   .array_push, .array_set, .array_get_d, .array_size, .string_of_list, .string_intercalate,
   .list_range, .list_replicate, .string_to_list, .string_split_on, .array_to_list]

/-- The checked form of `op` on the operand trees `rs` (`TSLower.opqTpl`, which takes every
operand count it is called with here). -/
def opqOr (op : IR.Prim) (rs : List (Ast.TExpr × Nat)) : Ast.TExpr :=
  match Lower.opqTpl op rs with
  | some (t, _) => t
  | none => .rt "unreachable" []

mutual
/-- Is `e` an array (`some true`) or a list (`some false`), as far as the builder sees
(the IR's list primitives keep the kind of their sequence, `seqOf`)? -/
partial def kindOf (e : IR.Expr) : PM (Option Bool) := do
  let ofTy : Option Ty → Option Bool
    | some (.array _) => some true
    | some (.list _) => some false
    | _ => none
  match e with
  | .prim op as =>
    match op, as with
    | .list_nil, [] | .list_range, _ | .list_replicate, _ | .list_zip, _ | .string_to_list, _
    | .string_split_on, _ | .map_keys, _ | .map_values, _ | .map_to_list, _ | (IR.Prim.tmap .to_list), _
    | (IR.Prim.tmap .keys), _ | (IR.Prim.tmap .values), _ | .array_to_list_aux, _
    | .list_drop, _ => return some false
    | .array_empty, _ | .array_push, _ | .array_set, _ | .array_extract, _ | .array_filter, _
    | .array_modify, _ | .array_erase_idx_bang, _ | .array_set_owned, _ => return some true
    | .list_cons, [_, t] | .list_reverse, [t] | .list_take, [_, t] | .list_dropn, [_, t]
    | .list_map, [_, t] | .list_map_idx, [_, t] | .list_filter, [_, t] | .list_filter_map, [_, t]
    | .list_erase_idx, [t, _] | .list_zip_idx, [t, _] | .list_merge_sort, [t, _]
    | .list_zip_with, [_, t, _] | .array_own, [t] => kindOf t
    | .list_append, [a, b] =>
      match ← kindOf a, ← kindOf b with
      | some true, some true => return some true
      | some false, _ | _, some false => return some false
      | _, _ => return none
    | .array_to_list, [t] => return (← kindOf t).map (!·)
    | _, _ => return ofTy (← typeOf e)
  -- a call: its signature's result, whatever its type variables are
  | .call f _ => match (← read).sigs[f]? with
    | some (_, _, r) => return ofTy (some r)
    | none => return none
  | _ => return ofTy (← typeOf e)

/-- The elements of a list literal (`a :: b :: []`), if `e` is one. -/
partial def listLit : IR.Expr → Option (List IR.Expr)
  | .prim .list_nil [] => some []
  | .prim .list_cons [h, t] => (listLit t).map (h :: ·)
  | _ => none

/-- `e` as the kind `want` says, as IR (`array_to_list` flips the kind): for an argument
the IR binds to a parameter of type `want`. -/
partial def coerceIR (want : Ty) (e : IR.Expr) : PM IR.Expr := do
  match want, e with
  | .prod a b, .prim .prod_mk [x, y] => return .prim .prod_mk [← coerceIR a x, ← coerceIR b y]
  | .option a, .prim .option_some [x] => return .prim .option_some [← coerceIR a x]
  | .list a, .prim .list_cons [h, t] =>
    match ← kindOf t with
    | some false => return .prim .list_cons [← coerceIR a h, ← coerceIR want t]
    | _ => pure ()
  | _, _ => pure ()
  match want, ← kindOf e with
  | .array _, some false | .list _, some true => return .prim .array_to_list [e]
  | _, _ => return e

/-- A constructor applied, at the type arguments `targs` (none: the declared field types):
each field is bound at its type (`coerceTo`). -/
partial def constructAt (t : Name) (targs : List Ty) (c : String) (fs : List (String × IR.Expr)) :
    PM Ast.TExpr := do
  let decl := (← read).types[t]?
  let ftys : List Field := match decl with
    | some d@(.struct ..) => ((declFields d targs).head?.map (·.2)).getD []
    | some d@(.union ..) =>
      match (declFields d targs).find? (·.1 == ctorStr d c) with
      | some (_, fs) => fs
      | none => []
    | _ => []
  let ps ← fs.mapM fun (n, e) => do
    match ftys.find? (·.name == n) with
    | some f => return (n, ← coerceTo f.ty e 1)
    | none => return (n, ← expr e 1)
  match decl with
  | some d@(.enum ..) => return .str (ctorStr d c)
  | some d@(.union ..) => return .obj (some (ctorStr d c)) ps
  | _ => return .obj none ps

/-- `e` where a value of type `want` is bound: the IR's evaluator turns a list into an
array there and back (`Eval.coerce`, at a `let`, a `var`, a parameter and a `return`), so
the tree does too; a literal is built as the kind wanted. -/
partial def coerceTo (want : Ty) (e : IR.Expr) (prec : Nat) : PM Ast.TExpr := do
  -- through the literals of pairs, options and lists: a component is bound at its type too
  match want, e with
  | .prod a b, .prim .prod_mk [x, y] => return .asConst (.arr [← coerceTo a x 1, ← coerceTo b y 1])
  | .option a, .prim .option_some [x] =>
    return opqOr .option_some [(← coerceTo a x 1, 1)]
  | .list a, _ =>
    -- a literal: `rt.listOfArray([a, b])` (TypeScript types its elements by the context, a
    -- union's tags, which a chain of `rt.cons` calls loses), as the checked forms build it
    if let some xs@(_ :: _) := listLit e then
      return ← litOnto (.rt "nil" [], 19) (← xs.mapM (coerceTo a · 1))
    if let .prim .list_cons [h, t] := e then
      if (← kindOf t) == some false then
        return opqOr .list_cons [(← coerceTo a h 1, 1), (← coerceTo want t 19, 19)]
  | .named _ targs@(_ :: _), .construct t c fs => return ← constructAt t targs c fs
  | .array a, .prim .array_to_list [l] =>
    -- `#[a, b]`: the array literal (`array_to_list` of the list literal, `seqKinds`)
    if (listLit l).isSome then
      return opqOr .array_to_list [(← coerceTo (.list a) l 19, 19)]
  | .array a, _ =>
    if let some xs := listLit e then return ← litOnto (.arr [], 20) (← xs.mapM (coerceTo a · 1))
  | _, _ => pure ()
  match want with
  | .array _ =>
    match ← kindOf e with
    | some true => expr e prec
    | some false => return .rt "arrayOfList" [← expr e 1]
    | none => return .rt "asArray" [← expr e 1]
  | .list _ =>
    match ← kindOf e with
    | some false => expr e prec
    | some true => return .rt "listOfArray" [← expr e 1]
    | none => return .rt "asList" [← expr e 1]
  | _ => expr e prec

/-- The elements `xs` consed onto the tree `nil` (`[]` or `rt.nil()`), as the checked form
of `list_cons` writes them: one literal. -/
partial def litOnto (nil : Ast.TExpr × Nat) (xs : List Ast.TExpr) : PM Ast.TExpr :=
  return Lower.wrapP (xs.foldr (fun x t => (Lower.opqTpl .list_cons [(x, 1), t]).getD t) nil) 1

/-- `e`, parenthesized unless it binds at least as tightly as `prec` (20 = atom). -/
partial def expr (e : IR.Expr) (prec : Nat := 0) : PM Ast.TExpr := do
  let r ← exprP e
  return Lower.wrapP r prec

/-- Operands, each at precedence 1. -/
partial def args (as : List IR.Expr) : PM (List Ast.TExpr) := as.mapM (expr · 1)

/-- The tree of `e` with its precedence. -/
partial def exprP : IR.Expr → PM (Ast.TExpr × Nat)
  | .var n => return (.id n, 20)
  | .lit (.nat n) => return (.big n, 20)
  | .lit (.str s) => return (.str s, 20)
  | .lit (.char c) => return (.str (String.singleton c), 20)
  | .lit (.bool b) => return (.bool b, 20)
  | .lit .unit => return (.undef, 20)
  | .lit (.float b) => return rtc "floatFromBits" [.big b.toNat]
  | .lit (.sint _ n) => return if n ≥ 0 then (.big n.toNat, 20) else (.un .neg (.big n.natAbs), 15)
  | .call f as => do
    match (← read).sigs[f]? with
    | some (_, ps, _) =>
      if ps.length == as.length then
        return (.call f (← (ps.zip as).mapM fun (t, a) => coerceTo t a 1), 19)
      return (.call f (← args as), 19)
    | none => return (.call f (← args as), 19)
  | .apply f as => return (.app (← expr f 19) (← args as), 19)
  | .field e f => return (.member (← expr e 19) f, 19)
  | .construct t c fs => return (← constructAt t [] c fs, 20)
  | .lambda ps r body => do
    for (n, t) in ps do addLocal n t
    let used := countBlock none {} body
    let us := ps.map fun (n, _) => used.contains n
    match body with
    | [.return_ e] =>
      let b ← coerceTo r e 2
      return (.lam ps us r (if startsBrace b then .paren b else b), 2)
    | _ =>
      let saved := (← get).ret
      modify fun st => { st with ret := some r }
      let b ← block body
      modify fun st => { st with ret := saved }
      return (.lamB ps us r b, 2)
  | .prim op as => prim op as

/-- A shift amount modulo the width (folded for literals). -/
partial def shiftBy (b : IR.Expr) (bits : Nat) : PM Ast.TExpr := do
  match b with
  | .lit (.nat k) => return .big (k % bits)
  | _ => return .paren (.bin .rem (← expr b 12) (.big bits))

/-- `uint<bits>_<op>`: `bigint` arithmetic wrapped with `BigInt.asUintN`. -/
partial def uintPrim (op : IR.Prim) (as : List IR.Expr) : PM (Option (Ast.TExpr × Nat)) := do
  let rest := (op.name.drop 4).toString
  let some (bitsStr, name) := (match rest.splitOn "_" with
    | b :: n => some (b, "_".intercalate n)
    | _ => none) | return none
  let some bits := bitsStr.toNat? | return none
  let wrapU (e : Ast.TExpr) : Ast.TExpr := .gcall "BigInt.asUintN" [.num bits, e]
  let bin (o : Ast.BinOp) (p : Nat) : PM (Option Ast.TExpr) := match as with
    | [a, b] => return some (.bin o (← expr a p) (← expr b (p + 1)))
    | _ => return none
  match name, as with
  | "add", _ => return (← bin .add 11).map (wrapU ·, 19)
  | "sub", _ => return (← bin .sub 11).map (wrapU ·, 19)
  | "mul", _ => return (← bin .mul 12).map (wrapU ·, 19)
  | "div", [_, _] => return some (rtc "natDiv" (← args as))
  | "mod", [_, _] => return some (rtc "natMod" (← args as))
  | "and", _ => return (← bin .band 7).map (·, 7)
  | "or", _ => return (← bin .bor 5).map (·, 5)
  | "xor", _ => return (← bin .bxor 6).map (·, 6)
  -- Lean shifts by the amount modulo the width
  | "shl", [a, b] => return some (wrapU (.bin .shl (← expr a 10) (← shiftBy b bits)), 19)
  | "shr", [a, b] => return some (.bin .shr (← expr a 10) (← shiftBy b bits), 10)
  | "not", [a] => return some (wrapU (.un .bnot (← expr a 15)), 19)
  | "eq", _ => return (← bin .eqq 8).map (·, 8)
  | "lt", _ => return (← bin .lt 9).map (·, 9)
  | "le", _ => return (← bin .le 9).map (·, 9)
  | "to_nat", [a] => return some (← exprP a)
  | "of_nat", [a] => return some (wrapU (← expr a 1), 19)
  | _, _ => return none

/-- `sint<bits>_<op>` and the inter-width / uint-to-sint conversions: `bigint`
arithmetic wrapped with `BigInt.asIntN` (JS bigint is arbitrary precision, so
wraparound and the `min / -1` division overflow are explicit; JS bigint `/`
truncates and `%` keeps the dividend's sign). `/` `%` by 0 need the
`rt.sintDiv`/`sintMod` guards; shifts move by the amount modulo the width;
`to_nat` clamps negatives to 0; `of_nat`/`of_int` take the value modulo the
width. `uint<bits>_to_sint<bits>` (`of_uint`) reinterprets the unsigned bits. -/
partial def sintPrim (op : IR.Prim) (as : List IR.Expr) : PM (Option (Ast.TExpr × Nat)) := do
  let some (bits, name) := Common.sintOpAny? op | return none
  let wrapS (e : Ast.TExpr) : Ast.TExpr := .gcall "BigInt.asIntN" [.num bits, e]
  let bin (o : Ast.BinOp) : PM (Option Ast.TExpr) := match as with
    | [a, b] => return some (.bin o (← expr a 11) (← expr b 12))
    | _ => return none
  let shiftAmt (b : IR.Expr) : PM Ast.TExpr := match b with
    | .lit (.sint _ k) =>
      let r := k % (bits : Int)
      return if r ≥ 0 then .big r.toNat else .un .neg (.big r.natAbs)
    | _ => return .rt "sintShift" [← expr b 1, .num bits]
  match name, as with
  | "add", _ => return (← bin .add).map (wrapS ·, 19)
  | "sub", _ => return (← bin .sub).map (wrapS ·, 19)
  | "mul", _ => return (← bin .mul).map (wrapS ·, 19)
  | "div", [_, _] => return some (wrapS (.rt "sintDiv" (← args as)), 19)
  | "mod", [_, _] => return some (wrapS (.rt "sintMod" (← args as)), 19)
  | "and", _ => return (← bin .band).map (wrapS ·, 7)
  | "or", _ => return (← bin .bor).map (wrapS ·, 5)
  | "xor", _ => return (← bin .bxor).map (wrapS ·, 6)
  | "shl", [a, b] => return some (wrapS (.bin .shl (← expr a 10) (← shiftAmt b)), 19)
  | "shr", [a, b] => return some (wrapS (.bin .shr (← expr a 10) (← shiftAmt b)), 19)
  | "not", [a] => return some (wrapS (.un .bnot (← expr a 15)), 19)
  | "neg", [a] =>
    let x ← expr a 15
    return some (wrapS (.un .neg (if Lower.startsNeg x then .paren x else x)), 19)
  | "abs", [_] => return some (wrapS (.rt "sintAbs" (← args as)), 19)
  | "pow", [_, _] => return some (.rt "sintPow" (.num bits :: (← args as)), 19)
  | "eq", _ => return (← bin .eqq).map (·, 8)
  | "lt", _ => return (← bin .lt).map (·, 9)
  | "le", _ => return (← bin .le).map (·, 9)
  | "to_nat", [a] => return some (rtc "sintToNat" [← expr a 1])
  | "to_int", [a] => return some (← exprP a)
  | "to_uint", [a] => return some (.gcall "BigInt.asUintN" [.num bits, ← expr a 1], 19)
  | "of_nat", [a] | "of_uint", [a] | "of_int", [a] => return some (wrapS (← expr a 1), 19)
  | "of_bool", [a] => return some (.cond (← expr a 15) (.big 1) (.big 0), 19)
  | name', [a] =>
    if name'.startsWith "to_sint" then
      -- `sint<s>_to_sint<t>`: truncate to the target width `t` (in the name)
      return some (.gcall "BigInt.asIntN" [.num (name'.drop 7).toString.toNat!, ← expr a 1], 19)
    else return none
  | _, _ => return none

/-- A `Char` literal below the surrogates, which compares the same as UTF-16. -/
partial def bmpLit : IR.Expr → Bool
  | .lit (.char c) => c.toNat < 0xD800
  | _ => false

/-- An index operand (`number`, not `bigint`). -/
partial def primIndex : IR.Expr → PM Ast.TExpr
  | .lit (.nat k) => return .num k
  | e => return .gcall "Number" [← expr e 1]

/-- The `KeyFn` argument for a map operation on `m` with key `k`, if one is needed. -/
partial def keyArg (m : IR.Expr) (k : Option IR.Expr := none) : PM (List Ast.TExpr) := do
  let kt ← match ← typeOf m with
    | some (.map kt _) => pure (some kt)
    | _ => match k with
      | some k => typeOf k
      | none => pure none
  match kt with
  | some kt => return match ← keyFn? kt with
    | some _ => [.keyFn kt]
    | none => []
  | none => return []

/-- The `KeyFn` of the keys of a list of pairs or of keys (`ofList`). -/
partial def keyOfElems (xs : IR.Expr) (pairs : Bool) : PM (List Ast.TExpr) := do
  let kt := match ← typeOf xs, pairs with
    | some (.list (.prod k _)), true | some (.array (.prod k _)), true => some k
    | some (.list k), false | some (.array k), false => some k
    | _, _ => none
  match kt with
  | some k => return match ← keyFn? k with
    | some _ => [.keyFn k]
    | none => []
  | none => return []

/-- An index (`Ty.index`, a `bigint` like every `Nat`) plus or below a literal or a `Nat`. -/
partial def bigIdx : IR.Expr → PM Ast.TExpr
  | .lit (.nat k) => return .big k
  | e => expr e 11

/-- The primitives over lists and options, which are the Core IR's values inside generated
code (runtime.ts, "Lists and options"): `none` for the others. A list primitive applies to
arrays too, keeping the kind (`seqOf`), as the runtime's functions do. -/
partial def seqPrim (op : IR.Prim) (as : List IR.Expr) : PM (Option (Ast.TExpr × Nat)) := do
  let call (f : String) (xs : List IR.Expr := as) : PM (Option (Ast.TExpr × Nat)) := do
    return some (rtc f (← args xs))
  let opt (e : Ast.TExpr) : Option (Ast.TExpr × Nat) := some (rtc "optionOfNullable" [e])
  let listOf (e : Ast.TExpr) : Option (Ast.TExpr × Nat) := some (rtc "listOfArray" [e])
  let elems (xs : IR.Expr) : PM Ast.TExpr := do return .rt "seqElems" [← expr xs 1]
  -- the checked forms (`TSLower.opqTpl`): the runtime's sequence functions, which dispatch on
  -- an array and a chain of cons cells as the IR's `seqOf` does on the kinds
  if checkedSeq.contains op then
    if let some r := Lower.opqTpl op (← as.mapM exprP) then return some r
  -- a primitive that keeps the kind of its sequence (`seqOf`) on an array: the array
  -- forms below (`prim`)
  let seqArg : Option IR.Expr := match op, as with
    | .list_cons, [_, t] | .list_reverse, [t] | .list_take, [_, t] | .list_dropn, [_, t]
    | .list_map, [_, t] | .list_map_idx, [_, t] | .list_filter, [_, t]
    | .list_erase_idx, [t, _] | .list_zip_idx, [t, _] | .list_merge_sort, [t, _]
    | .list_zip_with, [_, t, _] | .list_partition, [_, t] => some t
    -- (not those giving or taking an `Option`: the array forms used `null`)
    | .list_length, [t] | .list_is_empty, [t] | .list_head_d, [t, _]
    | .list_contains, [t, _] | .list_elem, [_, t] | .list_sum, [t]
    | .list_get_bang, [_, t, _] | .list_foldl, [_, _, t] | .list_foldr, [_, _, t]
    | .list_all, [t, _] | .list_any, [t, _] => some t
    | _, _ => none
  if let some t := seqArg then
    if (← kindOf t) == some true then return none
  match op, as with
  | .list_nil, [] => call "nil"
  -- the checked forms (`TSLower.opqTpl`)
  | .option_none, [] | .option_some, [_] | .option_get_d, [_, _] | .option_is_some, [_]
  | .option_is_none, [_] => return Lower.opqTpl op (← as.mapM exprP)
  | .option_map, [_, _] => call "optionMapT"
  | .list_rev_own, [_] | .list_unrev, [_] => call "listReverse"
  | .list_append_owned, [_, _] => call "listAppend"
  -- the ownership pass's updates (Leanto/Own.lean), which it makes of lists too: a list is
  -- never updated in place
  | .array_own, [e@(.prim .list_nil _)] | .array_own, [e@(.prim .list_cons _)] => return some (← exprP e)
  | .array_own, [.prim .array_empty _] | .array_own, [.prim .array_push _] => return none
  | .array_own, [e] =>
    match ← kindOf e with
    | some false => return some (← exprP e)
    | some true => return none
    | none => call "seqOwn"
  | .array_push_owned, [xs, _] =>
    match ← typeOf xs with
    | some (.array _) => return none
    | _ => call "seqPushOwned"
  | .list_head, [_] => call "listHead"
  | .list_last, [_] => call "listLast"
  | .list_take, [_, _] => call "listTake"
  | .list_dropn, [_, _] => call "listDropn"
  | .list_zip, [_, _] => call "listZip"
  | .list_zip_idx, [_, _] => call "listZipIdx"
  | .list_erase_idx, [_, _] => call "listEraseIdx"
  | .list_contains, [_, _] => call "listContains"
  | .list_elem, [x, xs] => call "listContains" [xs, x]
  | .list_sum, [_] => call "listSum"
  | .list_get_bang, [_, _, _] => call "listGetBang"
  | .list_get_opt, [_, _] => call "listGetOpt"
  | .list_map, [_, _] => call "listMap"
  | .list_map_idx, [_, _] => call "listMapIdx"
  | .list_filter, [_, _] => call "listFilter"
  | .list_filter_map, [_, _] => call "listFilterMap"
  | .list_foldl, [_, _, _] => call "listFoldl"
  | .list_foldr, [_, _, _] => call "listFoldr"
  | .list_all, [_, _] => call "listAll"
  | .list_any, [_, _] => call "listAny"
  | .list_find, [_, _] => call "listFind"
  | .list_partition, [_, _] => call "listPartition"
  | .list_zip_with, [_, _, _] => call "listZipWith"
  | .list_merge_sort, [_, _] => call "listMergeSort"
  -- the cursors (`IR.cursorize`): an index over an array, the list itself over a list
  -- (Leanto/IR/ListCursors.lean)
  | .index_zero, [] => return some (.big 0, 20)
  | .index_add, [i, k] => return some (.bin .add (← expr i 11) (← bigIdx k), 11)
  | .index_lt, [i, k] => return some (.bin .lt (← expr i 10) (← bigIdx k), 9)
  | .list_done, [xs, i] =>
    if let some (.array _) ← typeOf xs then
      return some (.bin .ge (← expr i 10) (.bigintOf (.prop (← expr xs 19) "length")), 9)
    call "listDone"
  | .list_at, [xs, i] =>
    if let some (.array _) ← typeOf xs then
      return some (.nonnull (.index (← expr xs 19) (.gcall "Number" [← expr i 1])), 19)
    call "listAt"
  | .list_drop, [_, _] => call "listDrop"
  | .array_to_list_aux, [_, _] => call "arrayToListAux"
  | .string_find, [_, _, _] => return opt (.rt "strFind" (← args as))
  | .string_rev_find, [_, _, _] => return opt (.rt "strRevFind" (← args as))
  | .string_find_str, [_, _, _] => return opt (.rt "strFindStr" (← args as))
  -- maps: the runtime's functions read and give arrays and `null`
  | .map_get, [m, k] => return opt (.rt "mapGet" ((← args as) ++ (← keyArg m k)))
  | .map_alter, [m, k, _] => return some (rtc "mapAlterOpt" ((← args as) ++ (← keyArg m k)))
  | .map_keys, [m] => return listOf (.arr [.spread (.method (← expr m 19) "keys" [])])
  | .map_to_list, [m] => return listOf (.arr [.spread (.method (← expr m 19) "entries" [])])
  | .map_values, [m] => return listOf (.arr [.spread (.method (← expr m 19) "values" [])])
  | .map_of_list, [xs] => return some (rtc "mapOfList" ([← elems xs] ++ (← keyOfElems xs true)))
  | .set_of_list, [xs] => return some (rtc "setOfList" ([← elems xs] ++ (← keyOfElems xs false)))
  | .map_insert_many, [m, xs] => return some (rtc "mapInsertMany" ([← expr m 1, ← elems xs] ++ (← keyArg m)))
  | .set_insert_many, [m, xs] => return some (rtc "setInsertMany" ([← expr m 1, ← elems xs] ++ (← keyArg m)))
  | (IR.Prim.tmap .get), [_, _] => return opt (.rt "treeMapGet" (← args as))
  | (IR.Prim.tmap .min_key), [_] => return opt (.rt "treeMapMinKey" (← args as))
  | (IR.Prim.tmap .max_key), [_] => return opt (.rt "treeMapMaxKey" (← args as))
  | (IR.Prim.tmap .to_list), [_] => return listOf (.rt "treeMapToList" (← args as))
  | (IR.Prim.tmap .keys), [_] => return listOf (.rt "treeMapKeys" (← args as))
  | (IR.Prim.tmap .values), [_] => return listOf (.rt "treeMapValues" (← args as))
  | (IR.Prim.tmap .of_list), [_, xs] => return some (rtc "treeMapOf" [← elems xs])
  | (IR.Prim.tmap .set_of_list), [_, xs] => return some (rtc "treeSetOf" [← elems xs])
  | _, _ => return none

/-- A primitive call. -/
partial def prim (op : IR.Prim) (as : List IR.Expr) : PM (Ast.TExpr × Nat) := do
  -- `!(a === b)` on enums is written `a !== b`
  if let (.bool_not, [.prim .enum_eq [a, b]]) := (op, as) then
    return (.bin .neq (← expr a 9) (← expr b 9), 8)
  -- an array primitive on a list (the IR's `arrayOf` takes either): the list as an array
  let as ← match op with
    | .array_to_list | .array_to_list_aux | .array_own | .array_push_owned | .array_set_owned => pure as
    | _ =>
      if !op.name.startsWith "array_" then pure as else
      as.mapM fun a => do
        if (← kindOf a) == some false then return IR.Expr.prim .array_to_list [a] else return a
  -- a fold's initial value is bound to its function's first parameter (`Eval.coerce`)
  let as ← match op, as with
    | .list_foldl, [f@(.lambda ((_, t) :: _) _ _), init, xs] => do pure [f, ← coerceIR t init, xs]
    | .array_foldl, f@(.lambda ((_, t) :: _) _ _) :: init :: rest => do pure (f :: (← coerceIR t init) :: rest)
    | .map_get_d, [m, k, d] => do
      match ← typeOf m with
      | some (.map _ v) => pure [m, k, ← coerceIR v d]
      | _ => pure as
    | .option_get_d, [o, d] => do
      match ← typeOf o with
      | some (.option v) => pure [o, ← coerceIR v d]
      | _ => pure as
    | .list_head_d, [xs, d] => do
      match ← typeOf xs with
      | some (.list v) | some (.array v) => pure [xs, ← coerceIR v d]
      | _ => pure as
    | .array_get_d, [xs, i, d] => do
      match ← typeOf xs with
      | some (.list v) | some (.array v) => pure [xs, i, ← coerceIR v d]
      | _ => pure as
    | .map_insert, [m, k, v] | .map_insert_if_new, [m, k, v] => do
      match ← typeOf m with
      | some (.map _ t) => pure [m, k, ← coerceIR t v]
      | _ => pure as
    | .array_set, [xs, i, v] | .array_set_owned, [xs, i, v] => do
      match ← typeOf xs with
      | some (.array t) => pure [xs, i, ← coerceIR t v]
      | _ => pure as
    | .array_push, [xs, v] | .array_push_owned, [xs, v] => do
      match ← typeOf xs with
      | some (.array t) => pure [xs, ← coerceIR t v]
      | _ => pure as
    | _, _ => pure as
  -- lists, options and indexes: the Core IR's values (`seqPrim`)
  if let some r ← seqPrim op as then return r
  -- the forms the checker reads (`TSLower.primTpl`: operators, runtime calls, the `opq`
  -- primitives), from the operands with their precedences
  -- (whether a form applies does not depend on the operands: tested first, so that each
  -- operand is lowered once)
  if (Lower.primTpl op (as.map fun _ => (.undef, 20))).isSome then
    if let some r := Lower.primTpl op (← as.mapM exprP) then return r
  if let some (_, o, p) := binOps.find? (·.1 == op) then
    if let [a, b] := as then
      -- left-associative: the right operand needs strictly higher precedence
      return (.bin o (← expr a p) (← expr b (p + 1)), p)
  -- fixed width: `uint<bits>_<op>`
  if op.name.startsWith "uint" then
    if let some r ← uintPrim op as then return r
  -- the signed fixed-width primitives
  if let some r ← sintPrim op as then return r
  let rt1 (f : String) : PM (Ast.TExpr × Nat) := do return rtc f (← args as)
  match op, as with
  | .bool_not, [a] => return (.un .not (← expr a 15), 15)
  | (IR.Prim.float .add), [_, _] => rt1 "floatAdd"
  | (IR.Prim.float .sub), [_, _] => rt1 "floatSub"
  | (IR.Prim.float .mul), [_, _] => rt1 "floatMul"
  | (IR.Prim.float .div), [_, _] => rt1 "floatDiv"
  | (IR.Prim.float .neg), [_] => rt1 "floatNeg"
  -- each NaN result is Lean's one canonical NaN: the hosts' native `Math.*`
  -- would keep a NaN operand's payload (Lean's ops all give 0x7ff8…)
  | (IR.Prim.float .floor), [_] => rt1 "floatFloor"
  | (IR.Prim.float .ceil), [_] => rt1 "floatCeil"
  | (IR.Prim.float .abs), [_] => rt1 "floatAbs"
  | (IR.Prim.float .sqrt), [_] => rt1 "floatSqrt"
  | (IR.Prim.float .min), [_, _] => rt1 "floatMin"
  | (IR.Prim.float .max), [_, _] => rt1 "floatMax"
  | (IR.Prim.float .round), [_] => rt1 "floatRound"
  | (IR.Prim.float .pow), [_, _] => rt1 "floatPow"
  | (IR.Prim.float .to_string), [_] => rt1 "floatToString"
  | (IR.Prim.float .is_nan), [a] => return (.gcall "Number.isNaN" [← expr a 1], 19)
  | (IR.Prim.float .is_inf), [a] =>
    let x ← expr a 1
    return (.bin .or (.bin .eqq x (.id "Infinity")) (.bin .eqq x (.un .neg (.id "Infinity"))), 3)
  | (IR.Prim.float .is_finite), [a] => return (.gcall "Number.isFinite" [← expr a 1], 19)
  | (IR.Prim.float .of_nat), [_] | (IR.Prim.float .from_uint64), [_] | (IR.Prim.float .from_int64), [_] => rt1 "floatOfNat"
  | (IR.Prim.float .of_int), [_] => rt1 "floatOfInt"
  | (IR.Prim.float .from_uint32), [_] | (IR.Prim.float .from_int32), [_] | (IR.Prim.float .from_uint16), [_]
  | (IR.Prim.float .from_int16), [_] | (IR.Prim.float .from_uint8), [_] | (IR.Prim.float .from_int8), [_] =>
    rt1 s!"floatFrom{simp op}"
  | (IR.Prim.float .to_uint64), [_] | (IR.Prim.float .to_uint32), [_] | (IR.Prim.float .to_uint16), [_]
  | (IR.Prim.float .to_uint8), [_] | (IR.Prim.float .to_int64), [_] | (IR.Prim.float .to_int32), [_]
  | (IR.Prim.float .to_int16), [_] | (IR.Prim.float .to_int8), [_] => rt1 s!"floatTo{simp op}"
  | (IR.Prim.float .of_bits), [_] => rt1 "floatFromBits"
  | (IR.Prim.float .to_bits), [_] => rt1 "floatToBits"
  | (IR.Prim.float .of_scientific), [_, _, _] => rt1 "floatOfScientific"
  | .int_neg, [a] =>
    let x ← expr a 15
    return (.un .neg (if Lower.startsNeg x then .paren x else x), 15)
  | .char_val, [c] => return (.bigintOf (.nonnull (.method (← expr c 19) "codePointAt" [.num 0])), 19)
  | .string_to_utf8, [_] => rt1 "utf8"
  | .string_find, [_, _, _] => rt1 "strFind"
  | .string_rev_find, [_, _, _] => rt1 "strRevFind"
  | .string_find_str, [_, _, _] => rt1 "strFindStr"
  | .string_replace, [_, _, _] => rt1 "strReplace"
  | .list_foldl, [f, init, xs] => return (.method (← expr xs 19) "reduce" (← args [f, init]), 19)
  | .list_map, [f, xs] => return (.method (← expr xs 19) "map" [← expr f 1], 19)
  | .n53_add, [_, _] => rt1 "addN53"
  | .n53_sub, [_, _] => rt1 "subN53"
  | .n53_mul, [_, _] => rt1 "mulN53"
  | .n53_div, [_, _] => rt1 "divN53"
  | .n53_mod, [_, _] => rt1 "modN53"
  | .i53_add, [_, _] => rt1 "addI53"
  | .i53_sub, [_, _] => rt1 "subI53"
  | .i53_mul, [_, _] => rt1 "mulI53"
  | .i53_div, [_, _] => rt1 "divI53"
  | .i53_mod, [_, _] => rt1 "modI53"
  | .n53_lit, [.lit (.nat k)] | .i53_lit, [.lit (.nat k)] => return (.num k, 20)
  | .n53_of_nat, [_] => rt1 "n53"
  | .i53_of_int, [_] | .i53_of_nat, [_] => rt1 "i53"
  | .n53_to_nat, [x] | .i53_to_int, [x] => return (.bigintOf (← expr x 1), 19)
  | .n53_to_i53, [x] => return (← expr x 19, 19)
  | .i53_to_n53, [x] => return (.gcall "Math.max" [← expr x 1, .num 0], 19)
  | .n53_min, [x, y] | .i53_min, [x, y] => return (.gcall "Math.min" [← expr x 1, ← expr y 1], 19)
  | .n53_max, [x, y] | .i53_max, [x, y] => return (.gcall "Math.max" [← expr x 1, ← expr y 1], 19)
  | .i53_neg, [_] => rt1 "negI53"
  | .stack_new, [] => rt1 "stackNew"
  | .stack_push, [_, _] => rt1 "stackPush"
  | .stack_top, [_] => rt1 "stackTop"
  | .stack_pop, [_] => rt1 "stackPop"
  | .index_zero, [] => return (.num 0, 20)
  | .index_add, [i, k] => return (.bin .add (← expr i 11) (← primIndex k), 11)
  | .index_lt, [i, k] => return (.bin .lt (← expr i 10) (← primIndex k), 9)
  | .list_done, [xs, i] => return (.bin .ge (← expr i 10) (.prop (← expr xs 19) "length"), 9)
  | .list_at, [xs, i] => return (.nonnull (.index (← expr xs 19) (← expr i 0)), 19)
  | .list_drop, [xs, i] => return (.method (← expr xs 19) "slice" [← expr i 1], 19)
  -- `**` is right-associative, and a unary operand on its left is a syntax error
  | .nat_pow, [a, b] => return (.bin .pow (← expr a 16) (← expr b 14), 14)
  | .nat_land, [a, b] => return (.bin .band (← expr a 7) (← expr b 8), 7)
  | .nat_xor, [a, b] => return (.bin .bxor (← expr a 6) (← expr b 7), 6)
  | .nat_lor, [a, b] => return (.bin .bor (← expr a 5) (← expr b 6), 5)
  | .nat_shr, [a, b] => return (.bin .shr (← expr a 10) (← expr b 11), 10)
  | .nat_shl, [a, b] => return (.bin .shl (← expr a 10) (← expr b 11), 10)
  | .list_filter_map, [_, _] => rt1 "filterMap"
  | .list_erase_idx, [_, _] => rt1 "eraseIdx"
  | .list_get_bang, [_, _, _] => rt1 "getBang"
  | .list_get_opt, [_, _] => rt1 "listGetOpt"
  -- in-place updates of an array nothing else holds (Leanto/InPlace.lean)
  | .array_own, [e@(.prim .array_empty _)] | .array_own, [e@(.prim .list_nil [])] => exprP e
  -- a literal (`#[a, b]`, `[a, b]`) is a fresh array already (Leanto/Own.lean)
  | .array_own, [e] =>
    let rec freshLit : IR.Expr → Bool
      | .prim .array_empty _ | .prim .list_nil [] => true
      | .prim .array_push [ys, _] | .prim .list_cons [_, ys] => freshLit ys
      | _ => false
    if freshLit e then exprP e else return (.arr [.spread (← expr e 19)], 20)
  -- a consuming entry point's arguments and result (Leanto/Own.lean,
  -- `hostConsume`): checked in a development build (`LEANTO_DEV=1`)
  | .consume_arg, [a, .lit (.str n)] => return rtc "consumeArg" [← expr a 1, .str n]
  | .consume_ret, _ => rt1 "consumeRet"
  | .array_push_owned, [_, _] => rt1 "pushOwned"
  | .list_append_owned, [_, _] => rt1 "appendOwned"
  | .array_set_owned, [_, _, _] => rt1 "setOwned"
  -- a list built by `::` in reverse (Leanto/InPlace.lean)
  | .list_rev_own, [xs] | .list_unrev, [xs] => return (.method (.arr [.spread (← expr xs 19)]) "reverse" [], 19)
  | .array_freeze, [xs] => exprP xs
  | .list_sum, [xs] =>
    let add : Ast.TExpr := .lam [("a", .nat), ("b", .nat)] [true, true] .nat (.bin .add (.id "a") (.id "b"))
    return (.method (← expr xs 19) "reduce" [add, .big 0], 19)
  | .list_contains, [xs, x] => return (.method (← expr xs 19) "includes" [← expr x 1], 19)
  | .list_elem, [x, xs] => return (.method (← expr xs 19) "includes" [← expr x 1], 19)
  | .list_filter, [p, xs] => return (.method (← expr xs 19) "filter" [← expr p 1], 19)
  | .list_any, [xs, p] => return (.method (← expr xs 19) "some" [← expr p 1], 19)
  | .list_all, [xs, p] => return (.method (← expr xs 19) "every" [← expr p 1], 19)
  | .list_find, [p, xs] => return (.bin .nullish (.method (← expr xs 19) "find" [← expr p 1]) .null, 2)
  | .list_head, [xs] => return (.bin .nullish (.index (← expr xs 19) (.num 0)) .null, 2)
  | .list_last, [xs] => return (.bin .nullish (.method (← expr xs 19) "at" [.un .neg (.num 1)]) .null, 2)
  | .list_zip_with, [_, _, _] => rt1 "zipWith"
  | .list_foldr, [_, _, _] => rt1 "foldr"
  | .list_map_idx, [_, _] => rt1 "mapIdx"
  | .list_zip_idx, [_, _] => rt1 "zipIdx"
  | .list_partition, [_, _] => rt1 "partition"
  | .list_take, [n, xs] => return (.method (← expr xs 19) "slice" [.num 0, .gcall "Number" [← expr n 1]], 19)
  | .list_dropn, [n, xs] => return (.method (← expr xs 19) "slice" [.gcall "Number" [← expr n 1]], 19)
  | .list_zip, [_, _] => rt1 "zip"
  | .option_map, [_, _] => rt1 "optionMap"
  | .option_is_some, [o] => return (.bin .neq (← expr o 9) .null, 8)
  | .option_is_none, [o] => return (.bin .eqq (← expr o 9) .null, 8)
  | .array_to_list, [xs] => exprP xs
  | .array_to_list_aux, [xs, acc] => return (.arr [.spread (← expr acc 19), .spread (← expr xs 19)], 20)
  | .array_get, [xs, i] => return (.nonnull (.index (← expr xs 19) (.gcall "Number" [← expr i 1])), 19)
  | .array_all, [xs, f, a, b] => ranged "every" "arrayAll" [xs, f] xs a b
  | .array_any, [xs, f, a, b] => ranged "some" "arrayAny" [xs, f] xs a b
  | .array_filter, [f, xs, a, b] => ranged "filter" "arrayFilter" [f, xs] xs a b
  | .array_foldl, [f, init, xs, a, b] =>
    if fullRange xs a b then return (.method (← expr xs 19) "reduce" (← args [f, init]), 19)
    else rt1 "arrayFoldl"
  | .array_extract, [xs, a, b] =>
    if fullRange xs a b then exprP xs
    else match a with
      | .lit (.nat 0) => return (.method (← expr xs 19) "slice" [.num 0, .gcall "Number" [← expr b 1]], 19)
      | _ => return (.method (← expr xs 19) "slice" [.gcall "Number" [← expr a 1], .gcall "Number" [← expr b 1]], 19)
  | .array_erase_idx_bang, [_, _] => rt1 "eraseIdxBang"
  | .array_modify, [_, _, _] => rt1 "arrayModify"
  | .list_merge_sort, [_, _] => rt1 "mergeSort"
  | .map_empty, [] => rt1 "mapEmpty"
  -- ordered maps (`Std.TreeMap`, `Std.TreeSet`): a persistent tree; the comparator is its own
  | (IR.Prim.tmap .empty), [_] => return rtc "treeMapEmpty" []
  | (IR.Prim.tmap .insert), [_, _, _] => rt1 "treeMapInsert"
  | (IR.Prim.tmap .erase), [_, _] => rt1 "treeMapErase"
  | (IR.Prim.tmap .get), [_, _] => rt1 "treeMapGet"
  | (IR.Prim.tmap .get_d), [_, _, _] => rt1 "treeMapGetD"
  | (IR.Prim.tmap .contains), [_, _] => rt1 "treeMapHas"
  | (IR.Prim.tmap .size), [m] => return (.bigintOf (.prop (← expr m 19) "size"), 19)
  | (IR.Prim.tmap .is_empty), [m] => return (.bin .eqq (.prop (← expr m 19) "size") (.num 0), 8)
  | (IR.Prim.tmap .to_list), [_] => rt1 "treeMapToList"
  | (IR.Prim.tmap .keys), [_] => rt1 "treeMapKeys"
  | (IR.Prim.tmap .values), [_] => rt1 "treeMapValues"
  | (IR.Prim.tmap .foldl), [_, _, _] => rt1 "treeMapFoldl"
  | (IR.Prim.tmap .set_foldl), [_, _, _] => rt1 "treeSetFoldl"
  | (IR.Prim.tmap .filter), [_, _] => rt1 "treeMapFilter"
  | (IR.Prim.tmap .set_filter), [_, _] => rt1 "treeSetFilter"
  | (IR.Prim.tmap .all), [_, _] => rt1 "treeMapAll"
  | (IR.Prim.tmap .any), [_, _] => rt1 "treeMapAny"
  | (IR.Prim.tmap .set_all), [_, _] => rt1 "treeSetAll"
  | (IR.Prim.tmap .set_any), [_, _] => rt1 "treeSetAny"
  | (IR.Prim.tmap .of_list), [_, xs] => return rtc "treeMapOf" [← expr xs 1]
  | (IR.Prim.tmap .set_of_list), [_, xs] => return rtc "treeSetOf" [← expr xs 1]
  | (IR.Prim.tmap .min_key), [_] => rt1 "treeMapMinKey"
  | (IR.Prim.tmap .max_key), [_] => rt1 "treeMapMaxKey"
  -- operations on keys pass the key type's `KeyFn` (`keyArg`) when the
  -- keys are objects: `rt.keyOf` would read their every property (TS audit #3)
  | .map_insert, [m, k, _] => return rtc "mapInsert" ((← args as) ++ (← keyArg m k))
  | .map_insert_if_new, [m, k, _] => return rtc "mapInsertIfNew" ((← args as) ++ (← keyArg m k))
  | .map_get, [m, k] => return rtc "mapGet" ((← args as) ++ (← keyArg m k))
  | .map_get_present, [m, k] =>
    let ka ← keyArg m k
    if ka.isEmpty then return (.nonnull (.method (← expr m 19) "get" [← expr k 1]), 19)
    return rtc "mapGetIn" ((← args as) ++ ka)
  | .map_get_d, [m, k, _] => return rtc "mapGetD" ((← args as) ++ (← keyArg m k))
  | .map_contains, [m, k] => return rtc "mapHas" ((← args as) ++ (← keyArg m k))
  | .map_erase, [m, k] => return rtc "mapErase" ((← args as) ++ (← keyArg m k))
  | .map_size, [m] => return (.bigintOf (.prop (← expr m 19) "size"), 19)
  | .map_is_empty, [m] => return (.bin .eqq (.prop (← expr m 19) "size") (.num 0), 8)
  | .map_alter, [m, k, _] => return rtc "mapAlter" ((← args as) ++ (← keyArg m k))
  | .map_modify, [m, k, _] => return rtc "mapModify" ((← args as) ++ (← keyArg m k))
  | .map_union, [a, _] => return rtc "mapUnion" ((← args as) ++ (← keyArg a))
  | .map_inter, [a, _] => return rtc "mapInter" ((← args as) ++ (← keyArg a))
  | .map_diff, [a, _] => return rtc "mapDiff" ((← args as) ++ (← keyArg a))
  | .map_filter, [_, m] | .set_filter, [_, m] => return rtc "mapFilter" ((← args as) ++ (← keyArg m))
  | .map_all, [_, _] | .set_all, [_, _] => rt1 "mapAll"
  | .map_any, [_, _] | .set_any, [_, _] => rt1 "mapAny"
  | .map_of_list, [xs] => return rtc "mapOfList" ((← args as) ++ (← keyOfElems xs true))
  | .map_insert_many, [m, _] => return rtc "mapInsertMany" ((← args as) ++ (← keyArg m))
  | .set_of_list, [xs] => return rtc "setOfList" ((← args as) ++ (← keyOfElems xs false))
  | .set_insert_many, [m, _] => return rtc "setInsertMany" ((← args as) ++ (← keyArg m))
  | .set_eq, [a, _] => return rtc "setEq" ((← args as) ++ (← keyArg a))
  -- entries in the host's order, only where Lean's order cannot matter
  | .map_keys, [m] => return (.arr [.spread (.method (← expr m 19) "keys" [])], 20)
  | .map_to_list, [m] => return (.arr [.spread (.method (← expr m 19) "entries" [])], 20)
  | .map_values, [m] => return (.arr [.spread (.method (← expr m 19) "values" [])], 20)
  | .option_some_boxed, [x] => return (.kv1 "some" (← expr x 2), 20)
  | .option_get_d_boxed, [_, _] => rt1 "optionGetDBoxed"
  | .option_map_boxed_in, [_, _] => rt1 "optionMapBoxedIn"
  | .option_map_boxed_out, [_, _] => rt1 "optionMapBoxedOut"
  | .option_map_boxed_both, [_, _] => rt1 "optionMapBoxedBoth"
  | .list_find_boxed, [_, _] => rt1 "listFindBoxed"
  | .list_head_boxed, [_] => rt1 "listHeadBoxed"
  | .list_last_boxed, [_] => rt1 "listLastBoxed"
  | .list_filter_map_boxed, [_, _] => rt1 "filterMapBoxed"
  | .map_get_boxed, [m, k] => return rtc "mapGetBoxed" ((← args as) ++ (← keyArg m k))
  | .map_alter_boxed, [m, k, _] => return rtc "mapAlterBoxed" ((← args as) ++ (← keyArg m k))
  | op, _ => rt1 op.name

/-- `start`/`stop` arguments that cover the whole array `xs`. -/
partial def fullRange (xs a b : IR.Expr) : Bool :=
  match a, b with
  | .lit (.nat 0), .prim .array_size [ys] => (Expr.toJson xs).compress == (Expr.toJson ys).compress
  | _, _ => false

/-- An `Array` function with `start`/`stop` arguments: the native method
over the whole array, else a runtime helper. `margs` are the arguments
without the range. -/
partial def ranged (method helper : String) (margs : List IR.Expr) (xs a b : IR.Expr) :
    PM (Ast.TExpr × Nat) := do
  if fullRange xs a b then
    let rest := margs.filter fun e => (Expr.toJson e).compress != (Expr.toJson xs).compress
    return (.method (← expr xs 19) method (← args rest), 19)
  return rtc helper (← args (margs ++ [a, b]))

/-- A block. -/
partial def block (b : List Stmt) : PM (List Ast.TStmt) := do
  let mut out := []
  for s in b do
    out := out ++ (← stmt s)
  return out

/-- A statement: none (an `if` with nothing in it), one or more. -/
partial def stmt (s : Stmt) : PM (List Ast.TStmt) := do
  match s with
  | .let_ n t e =>
    let ctx ← read
    let mutables := (← get).mutables
    let cx : Lower.Cx := { types := ctx.types, muts := mutables.toList }
    let (annot, cast) := Lower.annotFor cx t e
    let v ← coerceTo t e 1
    addLocal n t
    return [.const n true annot (if cast then .cast v t else v)]
  | .declare n t =>
    addLocal n t; modify fun st => { st with mutables := st.mutables.insert n }
    return [.letD n t]
  | .var_ n t e =>
    addLocal n t; modify fun st => { st with mutables := st.mutables.insert n }
    return [.letI n t (← coerceTo t e 1)]
  | .assign ts =>
    -- (the IR does not convert at an assignment; the variable's type says what it holds)
    let locals := (← get).locals
    let es ← ts.mapM fun (n, e) => match locals[n]? with
      | some t => coerceTo t e 1
      | none => expr e 1
    match ts, es with
    | [(n, _)], [v] => return [.assign n v]
    | _, _ => return [.assignMany (ts.map (·.1)) es]
  | .continue_ => return [.cont]
  | .return_ e =>
    match (← get).ret with
    | some t => return [.ret (← coerceTo t e 0)]
    | none => return [.ret (← expr e 0)]
  | .unreachable_ => return [.ret (.rt "unreachable" [])]
  | .loop b => return [.loop (← block b)]
  | .if_ c t e => return (← ifChain c t e).toList
  | .match_ d t arms dflt => matchStmt d t arms dflt

/-- An `if`, `else if` chain: nothing when no branch writes anything (the IR's
conditions have no effects, and linters flag an empty block: `no-empty`). -/
partial def ifChain (c : IR.Expr) (t e : List Stmt) : PM (Option Ast.TStmt) := do
  let cs ← expr c 0
  let tb ← block t
  let rest : Option Ast.TElse ← match e with
    | [.if_ c2 t2 e2] => do
      match ← ifChain c2 t2 e2 with
      | some (.ifS c' t' e') => pure (some (.elif c' t' e'))
      | _ => pure none
    | _ => do
      let eb ← block e
      pure (if printsNothing eb then none else some (.blk eb))
  match printsNothing tb, rest with
  | true, none => return none
  | true, some r@(.elif ..) => return some (.ifS cs [] r)
  | true, some (.blk eb) => return some (.ifS (.un .not (.paren cs)) eb .none)
  | true, some .none => return none
  | false, none => return some (.ifS cs tb .none)
  | false, some r => return some (.ifS cs tb r)

/-- The bindings of an arm's fields (`used`: the printer writes only those its body reads). -/
partial def binds (bs : List (String × String)) (body : List Stmt)
    (access : String → Ast.TExpr) : List Ast.TStmt :=
  let counts := countBlock none {} body
  bs.map fun (f, l) => .const l (counts.contains l) none (access f)

partial def armOf (arms : List Arm) (dflt : Option (List Stmt)) (c : String) :
    List (String × String) × List Stmt :=
  match arms.find? (fun | .mk n _ _ => n == c) with
  | some (.mk _ bs b) => (bs, b)
  | none => ([], dflt.getD [.unreachable_])

/-- A `match`: a `switch` on the tag of an enum or union, an `if` for the builtin types. -/
partial def matchStmt (d : IR.Expr) (t : Ty) (arms : List Arm) (dflt : Option (List Stmt)) :
    PM (List Ast.TStmt) := do
  -- a scrutinee that is not a variable or a field is bound first, so that TypeScript
  -- narrows it (`x.tag === "nil"`, then `x.head`) and it is computed once
  let (pre, x) ← match d with
    | .var _ | .field .. => pure ([], ← expr d 19)
    | _ =>
      let locals := (← get).locals
      let n := firstFree (locals.contains ·) "scrut" (locals.size + 1) 0
      addLocal n t
      pure ([Ast.TStmt.const n true none (← expr d 1)], Ast.TExpr.id n)
  return pre ++ (← matchOn x t arms dflt)

/-- `match` on `x` (a variable, a field or a bound scrutinee). -/
partial def matchOn (x : Ast.TExpr) (t : Ty) (arms : List Arm) (dflt : Option (List Stmt)) :
    PM (List Ast.TStmt) := do
  let twoWay (cond : Ast.TExpr) (a b : String) (accessA accessB : String → Ast.TExpr)
      (negCond : Ast.TExpr := .un .not (.paren cond)) : PM (List Ast.TStmt) := do
    let (bsA, bodyA) := armOf arms dflt a
    let (bsB, bodyB) := armOf arms dflt b
    let ta := binds bsA bodyA accessA ++ (← block bodyA)
    let tb := binds bsB bodyB accessB ++ (← block bodyB)
    if printsNothing ta && printsNothing tb then return []
    if printsNothing ta then return [.ifS negCond tb .none]
    if printsNothing tb then return [.ifS cond ta .none]
    return [.ifS cond ta (.blk tb)]
  -- the types of the fields an arm binds (`kindOf` reads a tail as a list)
  let fieldTy : String → Option Ty := fun f => match t, f with
    | .list a, "head" => some a
    | .list _, "tail" => some t
    | .option a, "val" => some a
    | _, _ => none
  for .mk _ bs _ in arms do
    for (f, l) in bs do
      if let some ft := fieldTy f then addLocal l ft
  match t with
  -- the Core IR's cons cells and tagged options (runtime.ts, "Lists and options"): a test
  -- of the tag and field reads
  | .list _ =>
    twoWay (.bin .eqq (.tagOf x) (.str "nil")) "nil" "cons" (fun _ => .undef)
      (fun f => .member x f) (.bin .neq (.tagOf x) (.str "nil"))
  | .option _ =>
    twoWay (.bin .eqq (.tagOf x) (.str "none")) "none" "some" (fun _ => .undef)
      (fun f => .member x f) (.bin .neq (.tagOf x) (.str "none"))
  | .except .. => twoWay (.inn "ok" x) "ok" "error" (fun f => .member x f) (fun f => .member x f)
  | .named n _ =>
    let decl := (← read).types[n]?
    let isEnum := match decl with | some (.enum ..) => true | _ => false
    let disc : Ast.TExpr := if isEnum then x else .tagOf x
    let mut cases := []
    for .mk c bs b in arms do
      let body := binds bs b (fun f => .member x f) ++ (← block b) ++
        (if Lower.terminates b then [] else [.brk])
      cases := cases ++ [((decl.map (ctorStr · c)).getD c, body)]
    let df ← match dflt, decl with
      | some b, _ => pure (Ast.TDefault.blk ((← block b) ++ (if Lower.terminates b then [] else [.brk])))
      -- a tag no constructor has (a value from `any`, or JSON read without
      -- the codecs): a named error, not a fall-through (TS audit #15)
      | none, some dd => pure (.bad dd.name.toString x)
      | none, none => pure .none
    return [.switch disc cases df]
  | _ =>
    refuse s!"a `match` on a value of type {repr t}, which the TypeScript backend has no form for"
    return []
end


/-! ## Printing the syntax tree

`Leanto/Backend/TSAst.lean` is what is printed, so this only concatenates:
the old printer's text, from a tree. `tests/target-ts/` parses the text back and
checks it is the tree. -/

def binSym : Ast.BinOp → String
  | .add => "+" | .sub => "-" | .mul => "*" | .eqq => "===" | .neq => "!=="
  | .lt => "<" | .le => "<=" | .and => "&&" | .or => "||" | .nullish => "??"
  | .ge => ">=" | .band => "&" | .bor => "|" | .bxor => "^" | .shl => "<<" | .shr => ">>"
  | .pow => "**" | .rem => "%"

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
  | .un .bnot a => return s!"~{← pE a}"
  | .call f as =>
    -- generated code calls a host-facing function's internal twin (`fnDecl`)
    return s!"{← useSymbol (if (← read).twins.contains f then twinName f else f)}({← pEs as})"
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
  | .hof f ps used r b as => pE (.rt f (Ast.hofArgs f (.lam ps used r b) as))
  | .lamB ps used r b => do
    let ps ← (ps.zip used).mapM fun ((n, t), u) => return s!"{if u then n else "_" ++ n}: {← ty t}"
    let ind := (← read).ind
    return s!"({", ".intercalate ps}): {← ty r} => \{\n{← pBlock b (ind + 1)}{String.join (List.replicate ind "  ")}}"
  | .cond c a b => return s!"{← pE c} ? {← pE a} : {← pE b}"
  | .keyFn t => do
    match ← keyFn? t with
    | some k => return k
    | none => return "undefined"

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

partial def pStmt (s : Ast.TStmt) (ind : Nat) : PM String := withReader ({ · with ind }) do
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
  | .un .bnot a => return Json.mkObj [("k", Json.str "un"), ("op", Json.str "~"), ("a", ← dE a)]
  | .call f as => do
    let callee := Json.mkObj [("k", Json.str "id"),
      ("n", ← useSymbol (if (← read).twins.contains f then twinName f else f))]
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
  | .hof f ps used r b as => dE (.rt f (Ast.hofArgs f (.lam ps used r b) as))
  | .lamB ps used r b => do
    let ps ← (ps.zip used).mapM fun ((n, t), u) => do
      return Json.mkObj [("n", Json.str (if u then n else "_" ++ n)), ("t", Json.str (← ty t))]
    return Json.mkObj [("k", Json.str "arrowb"), ("ps", Json.arr ps.toArray), ("r", Json.str (← ty r)), ("b", ← dBlock b)]
  | .cond c a b => return Json.mkObj [("k", Json.str "cond"), ("c", ← dE c), ("a", ← dE a), ("b", ← dE b)]
  | .keyFn t => do
    let n ← match ← keyFn? t with | some k => pure k | none => pure "undefined"
    return if n == "undefined" then Json.mkObj [("k", Json.str "undef")] else Json.mkObj [("k", Json.str "id"), ("n", n)]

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

/-- A type declaration under the identifier `name`, its fields printed as the context
says (`Ctx.host`). -/
def declText (d : TypeDecl) (name exp : String) : PM String := do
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

/-- A type's declaration as host code sees it and, if its values differ inside generated
code (`Ctx.conv`), its internal twin (`Foo$`), which only generated code names. -/
def typeDecl (d : TypeDecl) : PM String := do
  let name ← useSymbol d.name
  let exp ← exportKw d.name (isType := true)
  let host ← withReader ({ · with host := true }) (declText d name exp)
  if !(← read).conv.contains d.name then return host
  return host ++ "\n" ++ (← declText d (← useSymbol (twinName d.name)) "/** @internal */ export ")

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
  let checks ← if !f.exported then pure "" else withReader ({ · with host := true }) do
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
  -- the body: its syntax tree (`exprP`, `stmt` above), the only path. The checker
  -- (`Check.chkFn`, proved sound in Correctness/Target/TS/Check.lean) gives the verdict.
  let ctx ← read
  let e0 := (← get).errors.size
  modify fun st => { st with ret := some f.ret }
  let tbody ← block f.body
  -- a form the tree cannot express refuses the function, with its location
  let loc := match f.source with
    | some l => s!"{l.file}:{l.line}:{l.col}: "
    | none => ""
  modify fun st => { st with errors := (st.errors.extract 0 e0) ++
    (st.errors.extract e0 st.errors.size).map (s!"{loc}error: TypeScript: `{f.name}`: " ++ ·) }
  let tf : Ast.TFn := { decl := f, used := (f.params.map (·.1)).filter used.contains, body := tbody }
  let sig := fun g => ctx.sigs[g]?.map fun (_, ts, r) => (ts.map Check.paramKind, Check.tyKind r)
  let verdict := if Check.chkFn { types := ctx.types, ok := fun _ => true, sig } tf f then "tree" else "rejected"
  modify fun st => { st with treeLog := st.treeLog.push (f.name, verdict, f, some tf) }
  let retTy ← ty f.ret
  -- an entry point turns the host's stack overflow into a leanto error that
  -- names it (`rt.tooDeep`; docs/limitations.md, "Recursion depth")
  let entry := f.exported
  let twin := ctx.twins.contains f.name
  let ind := if entry && !twin then 2 else 1
  let bodyTxt ← pBlock tbody ind
  let wrapTry (b : String) : PM String := do
    if !entry then return b
    let td ← rt "tooDeep"
    return s!"  try \{\n{b}  } catch (e) \{\n    throw {td}(e, {jsonString name});\n  }\n"
  let tps := fnTypeParams f.typeParams
  let text ← if !twin then
      pure s!"{doc}{exp}function {name}{tps}({", ".intercalate ps}): {retTy} \{\n{checks}{← wrapTry bodyTxt}}\n"
    else do
      -- host code calls `name`, which converts its arguments to the Core IR's forms, calls
      -- the internal twin (the tree), and converts the result back (`convE`)
      let tname ← useSymbol (twinName f.name)
      let texp := if ctx.twinsShared.contains f.name then "/** @internal */ export " else ""
      let internal := s!"/** `{name}` inside generated code (Lean: `{f.name}`) */\n{texp}function {tname}{tps}({", ".intercalate ps}): {retTy} \{\n{bodyTxt}}\n"
      let hps ← f.params.mapM fun (n, t) => do return s!"{n}: {← tyH t}"
      let cargs ← f.params.mapM fun (n, t) => convE true t n
      let res ← convE false f.ret s!"{tname}({", ".intercalate cargs})"
      let wrapper := s!"{doc}{exp}function {name}{tps}({", ".intercalate hps}): {← tyH f.ret} \{\n{checks}{← wrapTry s!"{String.join (List.replicate (if entry then 2 else 1) "  ")}return {res};\n"}}\n"
      pure (internal ++ "\n" ++ wrapper)
  if ctx.dump then
    -- the tree is the body of the internal twin when there is one (no `try` around it)
    let dname ← if twin then useSymbol (twinName f.name) else pure name
    let j := Lean.Json.mkObj [("name", dname), ("ir", f.name.toString), ("exported", entry && !twin),
      ("params", Lean.Json.arr (ps.map Lean.Json.str).toArray),
      ("ret", ← ty f.ret), ("body", ← dBlock tbody)]
    modify fun st => { st with dumps := st.dumps.push (dname, j) }
  return text

/-- What printing one module gives: its text, the trees as JSON (`dump`), the tree log,
and the refusals. -/
structure Printed where
  text : String
  dumps : Array (String × Lean.Json)
  log : Array (Name × String × FnDecl × Option Ast.TFn)
  errors : Array String

/-- Print one module. -/
def printModuleWith (m : Module) (symbols : Std.HashMap Name Symbol) (types : Std.HashMap Name TypeDecl)
    (sigs : Std.HashMap Name (List String × List Ty × Ty)) (dump : Bool)
    (conv : Std.HashSet Name := {}) (twins twinsShared : Std.HashSet Name := {}) : Printed :=
  let body : PM String := do
    let ts ← m.types.mapM typeDecl
    let fs ← m.fns.mapM fnDecl
    return "\n".intercalate (ts ++ fs ++ (← get).helpers.toList)
  let own := symbols.fold (fun acc _ s => if s.module == m.name then acc.insert s.ident else acc) {}
  let (body, st) := (body.run { module := m.name, symbols, types, mod := m, own, sigs, dump, conv, twins, twinsShared }).run {}
  let rtImport := if st.usesRt then [s!"import * as rt from \"{relImport m.name "runtime.ts"}\";"] else []
  let imports := st.imports.toList.toArray.qsort (fun a b => a.1.lt b.1) |>.toList.map fun (mod, ids) =>
    let key (i : String) := if i.startsWith "type " then i.drop 5 |>.toString else i
    let ids := ids.toList.eraseDups.toArray.qsort (fun a b => key a < key b) |>.toList
    s!"import \{ {", ".intercalate ids} } from \"{relImport m.name (modulePath mod)}\";"
  let header := s!"// @generated by leanto from `{m.name}`. Do not edit.\n"
  let imps := rtImport ++ imports
  { text := header ++ (if imps.isEmpty then "" else "\n".intercalate imps ++ "\n") ++ "\n" ++ body,
    dumps := st.dumps, log := st.treeLog, errors := st.errors }

/-- Type parameters renamed apart for every language (Leanto/Backend/TyVars.lean). -/
def renameTyVars (mods : Array Module) : Array Module := TyVars.renameTyVars mods

/-- The TypeScript identifier of each function of `m`: `declIdent`, numbered
where two collide. Exported (`@[leanto]`) functions keep their names first:
`foo?` and `foo_` are both `foo_`, and the first one keeps it. -/
def fnIdents (m : Module) : Std.HashMap Name String :=
  let order := m.fns.filter (·.exported) ++ m.fns.filter (!·.exported)
  IR.declIdents (declIdent m.name) id (order.map (·.name))

mutual
/-- The functions an expression calls. -/
partial def callsE : Expr → List Name
  | .call f as => f :: as.flatMap callsE
  | .prim _ as => as.flatMap callsE
  | .apply f as => callsE f ++ as.flatMap callsE
  | .field e _ => callsE e
  | .construct _ _ fs => fs.flatMap (callsE ·.2)
  | .lambda _ _ b => callsB b
  | _ => []

/-- The functions a block calls. -/
partial def callsB (b : List Stmt) : List Name := b.flatMap fun
  | .let_ _ _ e | .var_ _ _ e | .return_ e => callsE e
  | .assign ts => ts.flatMap (callsE ·.2)
  | .match_ sc _ arms d =>
    callsE sc ++ arms.flatMap (fun (.mk _ _ body) => callsB body) ++ (d.map callsB).getD []
  | .if_ c t e => callsE c ++ callsB t ++ callsB e
  | .loop b => callsB b
  | _ => []
end

/-- Is `n` (a function of `m`) called by host code: exported, or an invariant's check
(the codec file calls it)? -/
def hostFacing (m : Module) (n : Name) : Bool := !m.isHidden n || m.checkFns.contains n

/-- Every module printed: (root-relative path, what printing gave), then `runtime.ts`. -/
def generateFull (mods : Array Module) (dump : Bool) : Array (String × Printed) := Id.run do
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
  -- the Core IR's lists and options inside generated code, the host's forms outside
  -- (`Ctx.host`): the types and functions that need an internal twin
  let conv := convTypes types
  for n in conv do
    if let some s := symbols[n]? then
      symbols := symbols.insert (twinName n) { s with ident := s.ident ++ "$" }
  let mut twins : Std.HashSet Name := {}
  for m in mods do
    for f in m.fns do
      if hostFacing m f.name && (needsConvIn conv f.ret || f.params.any (needsConvIn conv ·.2)) then
        twins := twins.insert f.name
        if let some s := symbols[f.name]? then
          symbols := symbols.insert (twinName f.name) { s with ident := s.ident ++ "$" }
  let mut twinsShared : Std.HashSet Name := {}
  for m in mods do
    for f in m.fns do
      for g in callsB f.body do
        if twins.contains g && (symbols[g]?.map (·.module != m.name)).getD false then
          twinsShared := twinsShared.insert g
  let files := mods.map fun m => (modulePath m.name, printModuleWith m symbols types sigs dump conv twins twinsShared)
  return files.push ("runtime.ts", { text := runtimeCanonical, dumps := #[], log := #[], errors := #[] })

/-- All generated files: (root-relative path, contents, the trees of the
functions as JSON when `dump`). -/
def generateWith (mods : Array Module) (dump : Bool) :
    Array (String × String × Array (String × Lean.Json)) :=
  (generateFull mods dump).map fun (p, r) => (p, r.text, r.dumps)

/-- Each function's tree and the checker's verdict (`St.treeLog`): its name, the
verdict, the declaration printed and the tree. -/
def treeLog (mods : Array Module) : Array (Name × String × FnDecl × Option Ast.TFn) :=
  (generateFull mods false).foldl (fun acc (_, r) => acc ++ r.log) #[]

/-- The forms the tree cannot express (`St.errors`), each located: `gen` refuses the
modules when there is one. -/
def refusals (mods : Array Module) : Array String :=
  (generateFull mods false).foldl (fun acc (_, r) => acc ++ r.errors) #[]

/-- All generated files: (root-relative path, contents). -/
def generate (mods : Array Module) : Array (String × String) :=
  (generateWith mods false).map fun (p, t, _) => (p, t)

end Leanto.Backend.TS
