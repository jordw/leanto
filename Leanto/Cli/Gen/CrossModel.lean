import Leanto.Cli.Gen.Files
import Leanto.Schema.Schema

/-! A module that uses other models: which they are, and how its file is pointed at theirs. -/
namespace Leanto.Cli.Gen
open Lean Meta Leanto.Frontend Leanto.Core Leanto.Verification Leanto.Backend

/-- The dependencies of `mod` (for `roots`): other models whose public
operations the roots reach, or whose types their signatures mention. One per
model: a model's generated file is the gen of a module of it that declares
`@[leanto]` functions (its whole public API, whichever of them), so a type
declared in a sibling file with no functions (`Owner/Types.lean`) comes
through that file, never through its own. -/
def computeDeps (mod : Name) (roots : List Name) : MetaM (List DepInfo) := do
  let env ← getEnv
  let own := Leanto.targetModel mod
  let reached ← Leanto.Schema.reachConsts own roots
  let moduleOf (n : Name) : Name :=
    ((env.getModuleIdxFor? n).bind fun i => env.header.moduleNames[i.toNat]?).getD n
  -- a type is not an operation, tagged `@[leanto]` or not: it comes through
  -- its model's file, never makes a module of types that file
  let isType (n : Name) : Bool := match env.find? n with
    | some (.inductInfo _) => true
    | _ => false
  let mut ops : List (Name × Name) := []
  for c in reached do
    match Leanto.declModel env c with
    | some m => if m != own && Leanto.isPublic env c && !isType c then ops := (m, c) :: ops
    | none => pure ()
  let sigTypes (r : Name) : MetaM (Array Name) := do
    forallTelescope (← getConstInfo r).type fun xs res => do
      let mut acc : Array Name := #[]
      for x in xs do
        let t ← inferType x
        unless (← isProp t) || t.isSort do acc ← TypeScript.userTypes t acc
      return ← TypeScript.userTypes res acc
  let mut tys : List (Name × Name × Name) := []
  for r in roots do
    for ty in ← sigTypes r do
      match (Leanto.declModel env ty : Option Name) with
      | some mm => if mm != own then tys := (mm, ty, r) :: tys
      | none => pure ()
  let models := ((ops.map (·.1)) ++ (tys.map (·.1))).eraseDups
  let exported := Leanto.exportedDecls env
  let mut out : List DepInfo := []
  for m in models do
    let mine := exported.toList.filter fun n => Leanto.declModel env n == some m && !isType n
    let opMods := ((ops.filter (·.1 == m)).map fun x => moduleOf x.2).eraseDups
    let mods := (mine.map moduleOf).eraseDups
    let pick (l : List Name) : Option Name := (l.toArray.qsort Name.lt)[0]?
    let some depMod := (pick opMods).orElse fun _ => pick mods
      | let (_, ty, r) := (tys.find? (·.1 == m)).get!
        throwError "{r} mentions {ty}, of model {m} ({Leanto.modelWhy mod m}), but {m} exports no `@[leanto]` function, so it has no generated file to take {ty} from: export a function of {m} that mentions {ty}"
    -- every type taken from m must be in m's file: its exports' signatures reach it
    let mut carried : Array Name := #[]
    for n in mine do
      if ← isProp (← getConstInfo n).type then continue
      carried ← (do return carried ++ (← sigTypes n)) <|> pure carried
    for (mm, ty, r) in tys do
      if mm == m && !carried.contains ty then
        throwError "{r} mentions {ty}, of model {m} ({Leanto.modelWhy mod m}), but no `@[leanto]` function of {m} mentions it, so {m}'s generated file ({depMod}) does not carry it: export a function of {m} that mentions {ty}"
    let depOps := ((ops.filter (·.1 == m)).map (·.2)).eraseDups
    let depTys := ((tys.filter (·.1 == m)).map (·.2.1)).eraseDups
    let info : DepInfo := ⟨m, depMod, depOps, depTys⟩
    out := out ++ [info]
  return out

/-- `cs` up to and including the end of the string, character or template
literal that `close` ends (`cs` starts just after its opening quote), with
backslash escapes; the rest after it. -/
partial def skipQuoted (close : Char) (escapes : Bool) : List Char → List Char → List Char × List Char
  | [], acc => (acc.reverse, [])
  | '\\' :: c :: rest, acc => if escapes then skipQuoted close escapes rest (c :: '\\' :: acc)
      else if '\\' == close then (('\\' :: acc).reverse, c :: rest)
      else skipQuoted close escapes (c :: rest) ('\\' :: acc)
  | c :: rest, acc => if c == close then ((c :: acc).reverse, rest) else skipQuoted close escapes rest (c :: acc)

/-- `cs` up to the end of the line (not included), and the rest. -/
def skipLine (cs : List Char) : List Char × List Char :=
  (cs.takeWhile (· != '\n'), cs.dropWhile (· != '\n'))

/-- `cs` through the closing `*/`, and the rest (`cs` starts after `/*`). -/
partial def skipBlock : List Char → List Char → List Char × List Char
  | [], acc => (acc.reverse, [])
  | '*' :: '/' :: rest, acc => (('/' :: '*' :: acc).reverse, rest)
  | c :: rest, acc => skipBlock rest (c :: acc)

/-- Rewrite the identifiers of generated `code` text that `reps` names (an
identifier token equal to a key, not right after `.` or `:`, so neither a
member nor a path segment), in one pass. Strings, character and template
literals and comments are copied unchanged: a Lean string that spells a
dependency's name is data, and must reach the output as Lean has it. -/
partial def rewriteIdents (code : String) (reps : Std.HashMap String String) :
    List Char → Option Char → List Char → List Char
  | [], _, acc => acc.reverse
  | cs@(c :: rest), prev, acc =>
    let slashComments := ["ts", "go", "rs", "java"].contains code
    let hashComments := ["py", "rb"].contains code
    let emit (lit rest' : List Char) : List Char :=
      rewriteIdents code reps rest' (lit.getLast?.orElse fun _ => prev) (lit.reverse ++ acc)
    match cs with
    | '/' :: '/' :: _ => if slashComments then let (l, r) := skipLine cs; emit l r else rewriteIdents code reps rest (some c) (c :: acc)
    | '/' :: '*' :: more => if slashComments then let (l, r) := skipBlock more ['*', '/']; emit l r else rewriteIdents code reps rest (some c) (c :: acc)
    | '#' :: _ => if hashComments then let (l, r) := skipLine cs; emit l r else rewriteIdents code reps rest (some c) (c :: acc)
    | '"' :: '"' :: '"' :: more =>
      if code == "py" then
        -- a triple-quoted string (a docstring): through the next `"""`
        let rec go : List Char → List Char → List Char × List Char
          | [], a => (a.reverse, [])
          | '"' :: '"' :: '"' :: r, a => (('"' :: '"' :: '"' :: a).reverse, r)
          | x :: r, a => go r (x :: a)
        let (l, r) := go more ['"', '"', '"']; emit l r
      else let (l, r) := skipQuoted '"' true rest ['"']; emit l r
    | '"' :: _ => let (l, r) := skipQuoted '"' true rest ['"']; emit l r
    | '`' :: _ =>
      if code == "ts" || code == "go" then let (l, r) := skipQuoted '`' (code == "ts") rest ['`']; emit l r
      else rewriteIdents code reps rest (some c) (c :: acc)
    | '\'' :: _ =>
      -- py/rb/ts strings; a Rust, Java or Go character literal (`'a'`,
      -- `'\n'`); otherwise (a Rust lifetime) the quote alone
      let isLit := ["py", "rb", "ts"].contains code || (match rest with
        | '\\' :: _ => true
        | _ :: '\'' :: _ => true
        | _ => false)
      if isLit then let (l, r) := skipQuoted '\'' true rest ['\'']; emit l r
      else rewriteIdents code reps rest (some c) (c :: acc)
    | _ =>
      if identChar c && !(prev.map identChar).getD false then
        let w := cs.takeWhile identChar
        let after := cs.drop w.length
        let word := String.ofList w
        let member := prev == some '.' || prev == some ':'
        match (if member || c.isDigit then none else reps[word]?) with
        | some r => rewriteIdents code reps after (r.toList.getLast?) (r.toList.reverse ++ acc)
        | none => rewriteIdents code reps after (w.getLast?) (w.reverse ++ acc)
      else rewriteIdents code reps rest (some c) (c :: acc)

/-- Apply (identifier, replacement) pairs to generated `code` text, tokens
only (`rewriteIdents`). -/
def applyReplaces (code text : String) (reps : List (String × String)) : String :=
  if reps.isEmpty then text
  else String.ofList (rewriteIdents code (Std.HashMap.ofList reps) text.toList none [])

/-- A string field of a JSON object. -/
def objStr (j : Lean.Json) (k : String) : Option String :=
  match j.getObjVal? k with | .ok (.str s) => some s | _ => none

/-- The (word, replacement) pairs that point this model's file at its
dependencies' core layers and types, for target index `idx`. -/
def replacesFor (t : Target) (o : Opts) (st : St) (idx : Nat) (mainText : String) :
    List (String × String) := Id.run do
  let mut reps : List (String × String) := []
  for dep in o.deps do
    let pfx := t.qualifier o dep
    let depBuild := o.cross.find? (·.module == dep.module)
    let depText : String := match depBuild.bind fun b => b.results[idx]? with
      | some r => ((r.2.1.head?).map (·.2)).getD ""
      | none => ""
    let depPubs : List (String × String × List String) := match depBuild.bind fun b => b.results[idx]? with
      | some r => r.2.2
      | none => []
    for op in dep.ops do
      let plain := (st.plain.toList.find? (·.1 == op)).map (·.2)
      let pub := (depPubs.lookup op.toString).map (·.1)
      match plain, pub with
      | some pl, some pb =>
        -- (as its own gen named it; `f` and `fCore` can both be functions of the user's)
        let core := (((depBuild.bind (·.names.lookup t.code)).map (·.1)).bind (·.lookup op)).getD (t.coreName pb depText)
        match (t.callNames pl).find? (fun cand => has mainText (cand ++ "(")) with
        | some cand => reps := reps ++ [(cand, pfx ++ core)]
        | none => pure ()
      | _, _ => pure ()
    for ty in dep.types do
      match objStr (Leanto.Schema.typeNames [t.code] ty) t.code with
      | some host =>
        if has mainText host then reps := reps ++ [(host, pfx ++ host)]
        if has mainText (host ++ "Core") then reps := reps ++ [(host ++ "Core", pfx ++ host ++ "Core")]
      | none => pure ()
    if t.variantsNamed then
      for ty in dep.types do
        match st.types.find? (·.lean.isAppOf ty) with
        | some ti =>
          let shapeEnum := ti.ctors.all (fun c => c.2.isEmpty)
          for (cn, _) in ti.ctors do
            match objStr (Leanto.Schema.variantNames [t.code] ty shapeEnum cn) t.code with
            | some v =>
              if has mainText v then reps := reps ++ [(v, pfx ++ v)]
              -- (a type with a twin has its constructors twice: `RuleNot` and `RuleCoreNot`)
              let host := (objStr (Leanto.Schema.typeNames [t.code] ty) t.code).getD ""
              if !host.isEmpty && v.startsWith host then
                let core := host ++ "Core" ++ (v.drop host.length).toString
                if has mainText core then reps := reps ++ [(core, pfx ++ core)]
            | none => pure ()
        | none => pure ()
  return reps

/-- The models that the dependencies' files import in turn, and that aren't dependencies themselves. -/
def below (o : Opts) : List DepBuild := (closure o.cross).filter fun b => !o.deps.any (·.module == b.module)
/-- The program's types that `model` has, those that only a function's body mentions too. -/
def typesOf (env : Environment) (st : St) (model : Name) : List Name :=
  (st.types.toList.filterMap (·.lean.getAppFn.constName?)).eraseDups.filter fun c => Leanto.declModel env c == some model

/-- Point a generated main file at its dependencies: rewrite calls to their
core functions and mentions of their (host and core) types to the imported
names. The dependency's own file carries those definitions. -/
def transformFiles (t : Target) (o : Opts) (st : St) (mod : Name) (idx : Nat)
    (files : List (String × String)) : List (String × String) :=
  let mainText := ((files.head?).map (·.2)).getD ""
  let reps := replacesFor t o st idx mainText
  files.zipIdx.map fun ((path, text), i) =>
    (path, if i == 0 then applyReplaces t.code text reps else t.repoint o (mod.components.map toString) reps path text)

end Leanto.Cli.Gen
