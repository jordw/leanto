import Leanto.Backend.Text
import Leanto.Backend.TypeScript.TSRead
import Leanto.Backend.TypeScript.TSFile
import Leanto.Backend.TypeScript.TSStmts
import Leanto.Backend.TypeScript.Checks
import Leanto.Backend.TypeScript.Model
import Leanto.Frontend.TwinRun
import Leanto.Backend.TypeParams
import Leanto.Backend.Boundary
import Leanto.Backend.Docs
import Leanto.Backend.Theorems
import Leanto.Verification.ToJSProof
import Leanto.Verification.JSOps
/-!
# JavaScript trees to TypeScript text, and modules

A function's body becomes a tree of TypeScript's syntax (TSTree.lean, TSStmts.lean), which TSSyntax.lean writes as text and reads back:
a gen fails if the text doesn't read as that tree. Types are only for `tsc`: JavaScript ignores them.
-/
namespace Leanto.Backend.TypeScript
open Lean Meta Leanto.Frontend Leanto.Verification Leanto.Core Leanto.Verification.ToJS
open Check.Read (X S Fun)

/-- It is an error if the text of a function, without its types, doesn't read as it. -/
def checkRead (f : Fun) : Except String Unit :=
  match readBack f ("\n".intercalate (Item.lines (.func [] false [] f (f.args.map fun _ => .simple "any") (.simple "any")))) with
  | .ok () => return ()
  | .error e => throw s!"leanto wrote {f.name} as TypeScript that it can't read back, which is a bug in leanto: {e}"

/-! ## Types -/

/-- What a box holds, as `rt.Boxed` has it. -/
def boxOf (t : TsTy) : TsTy := .obj [("val", t)]
def rtTy (x : String) (as : List TsTy) : TsTy := .name ["rt", x] as

/-- How a file names what it takes from those of other models. -/
structure Links where
  /-- functions of the program, by their names there: `RatesMod.stepCore` -/
  fns : List (String × String) := []
  /-- the import that has a type -/
  types : List (Name × String) := []
  /-- the imports that there can be, and their paths; the file has those that it names -/
  imports : List (String × String) := []

def reservedTypeNames : List String :=
  ["Array", "BigInt", "Boolean", "Date", "Error", "Function", "JSON", "Map", "Math", "Number", "Object",
   "Promise", "Proxy", "RegExp", "Set", "String", "Symbol", "WeakMap", "WeakSet"]
/-- A user type's name, renamed with `_` when it would shadow a built-in
the generated module itself uses (`Date`, `RegExp`, …), matching the
other printers' collision rule (Go/Java/Python/Rust rename theirs). -/
def dataTypeName (c : Name) : String :=
  let n := c.getString!
  if reservedTypeNames.contains n then n ++ "_" else n

/-- The type `t`, as the functions have it among themselves, or with `host`, as the host has it: lists are arrays there, and the types that have
two forms (`mirrors`) in that one. -/
partial def tsType (L : Links) (mirrors : List Name) (host : Bool) (t : Expr) : MetaM TsTy := do
  let t ← whnfR (noId t)
  let sub := tsType L mirrors host
  if t.isForall then
    return ← forallTelescope t fun xs b => return .fn (← xs.toList.mapM fun x => do sub (← inferType x)) (← sub b)
  let args := t.getAppArgs
  match t.getAppFn.constName? with
  | some ``Nat | some ``Int | some ``UInt64 => return .simple "bigint"
  | some ``UInt8 | some ``UInt16 | some ``UInt32 | some ``Char => return .simple "number"
  | some ``String => return .simple "string"
  | some ``Bool => return .simple "boolean"
  | some ``List => let t ← sub args[0]!; return if host then .arr t else rtTy "List" [t]
  | some ``Array => return .arr (← sub args[0]!)
  | some ``Option =>
    -- (an option of what is `null` itself is a box: `some none` is not `none`. A list is an array for the host.)
    let null := if host then TypeParams.hostNull else nullable
    if ← null args[0]! then return rtTy "Boxed" [← sub args[0]!]
    return (← TypeParams.contentOf .blank .simple sub boxOf args[0]! null).orNull
  | some ``Prod => return .tup [← sub args[0]!, ← sub args[1]!]
  | some ``Map => return rtTy "Map" (← [args[0]!, args[1]!].mapM (tsType L mirrors false))
  | some ``Set => return rtTy "Set" [← tsType L mirrors false args[0]!]
  | some c =>
    let args ← TypeParams.argsOf .blank .simple sub boxOf t (if host then TypeParams.hostNull else nullable)
    return .name ((L.types.lookup c).toList ++ [dataTypeName c ++ (if !host && mirrors.contains c then "Core" else "")]) args
  | none =>
    if let .fvar x := t then return .simple (← TypeParams.name .blank x)
    throwError "no TypeScript type for{indentExpr t}"

def declType (L : Links) (st : St) (c : Name) (mirrors : List Name) (host : Bool := false) : MetaM (Option Item) := do
  let some (.inductInfo iv) := (← getEnv).find? c | throwError "{c}"
  let some ti := st.types.find? (·.lean.isAppOf c) | return none
  let params ← TypeParams.params .blank c iv
  let n := dataTypeName c ++ (if !host && mirrors.contains c then "Core" else "")
  let doc ← docOf c
  let ctors ← iv.ctors.zip ti.ctors |>.mapM fun (cn, (name, fs)) => do
    forallTelescope (← inferType (← mkConstWithFreshMVarLevels cn)) fun ys _ => do
      let ts ← (← dataOf cn (ys.toList.drop iv.numParams)).mapM fun y => do tsType L mirrors host (← inferType y)
      return (name, (fs.map (·.1)).zip ts)
  match shapeOf ti with
  | .enum => return some (.alias doc n params (match ctors with | [(c, _)] => .lit c | cs => .union (cs.map (.lit ·.1))))
  | .struct => return some (.record doc n params (ctors.head!).2)
  | _ => return some (.alias doc n params (.union (ctors.map fun (c, fs) => .obj (("tag", .lit c) :: fs))))

/-- The exported functions that get a wrapper, which checks its arguments, with the names of the functions they wrap. -/
def coreRenames (st : St) (roots : List Name) : List (String × String) :=
  let conv := converted st roots
  let wrappedB : List String := (st.fns.toList.filter fun f => isExported st roots f && (!f.sig.1.isEmpty || conv.contains f.name)).map (·.name)
  wrappedB.foldl (fun acc w =>
    let taken := acc.map (·.2) ++ (st.fns.toList.map (·.name)).filter (· != w)
    let go (cand : String) : String := (List.range 10).foldl (fun c _ => if taken.contains c then c ++ "Core" else c) cand
    acc ++ [(w, go (w ++ "Core"))]) []
/-- The names that the module's file has its functions under, but for the wrappers. -/
def fileNames (st : St) (roots : List Name) : List (String × String) :=
  let renames := coreRenames st roots
  (st.fns.toList.map (·.name)).filter (!st.omitFns.contains ·) |>.map fun f => (f, (renames.lookup f).getD f)

/-- For each wrapper: the function that it calls, the types of its arguments, and its own name. -/
def wrappers (st : St) (roots : List Name) : List (String × List Ty × String) :=
  (coreRenames st roots).filterMap fun (f, core) => do
    if st.omitFns.contains f then none else
    match (st.twins.lookup f).bind fun tw => st.fns.toList.find? (·.name == tw) with
    | some tw => some (tw.name, tw.sig.1, f)
    | none => (st.fns.toList.find? (·.name == f)).map fun g => (core, g.sig.1, f)

/-- The functions that ask whether a value is of a type: one for each type that the wrappers' arguments have in them, but for those
that rt.ts asks about. -/
def checkers (st : St) (roots : List Name) : Checkers :=
  let ws := wrappers st roots
  let tys := (walkTysB st (ws.flatMap (·.2.1))).filter fun t => (rtCheck t).isNone && !t.isFn
  let taken := ["_v", "_i", "_todo", "rt"] ++ globals ++ reservedWords ++ st.fns.toList.flatMap (fun f => f.name :: f.params) ++ (coreRenames st roots).map (·.2)
  tys.foldl (init := []) fun (T : List (Ty × String)) t =>
    let base := "is" ++ checkedName t.key
    let used (n : String) := taken.contains n || T.any fun p => p.2 == n
    T ++ [(t, ((base :: (List.range (T.length + taken.length)).map fun i => s!"{base}{i + 2}").find? (!used ·)).getD base)]
/-- Whether how much there is of a value has no end: a list, an array, a map or a type made of itself is in it. -/
partial def grows (st : St) (seen : List String) : Ty → Bool
  | .arr _ => true
  | .data l => seen.contains l || match st.types.find? (·.label == l) with
    | some t => t.ctors.any fun (_, fs) => fs.any fun (_, t) => grows st (l :: seen) t
    | none => false
  | _ => false
/-- What `rt.made` is told of what a function gives, a `t`: by the way to each part that isn't to be asked about again, its type. Those are the
whole, or the parts of a pair or an option, and those that a function of the file takes (`taken`). An array is none of them: the host may change it.
Only what the check of the whole looks at may be named here: a property that a host's object has besides is of no type, so a field of a
union's constructor is named with that constructor (`ok/acct`), and what is in the box of an option of options isn't. -/
partial def madeOf (st : St) (taken : List Ty) (path : List String) (t : Ty) (n : Nat := 3) : List (List String × String) :=
  match n, t with
  | n + 1, .data l => match st.types.find? (·.label == l) with
    | none => []
    | some ti => if !grows st [] t then [] else
      let at_ (path : List String) (fs : List (String × Ty)) := fs.flatMap fun (f, a) => madeOf st taken (path ++ [f]) a n
      let me := if path.isEmpty || taken.any (Ty.same t) then [(path, l)] else []
      match shapeOf ti, ti.ctors with
      | .opt, [_, (_, [(_, a)])] => if isBoxed st ti then [] else madeOf st taken path a (n + 1)
      | .pair, [(_, [(_, a), (_, b)])] => (if path.isEmpty then [] else me) ++ madeOf st (a :: b :: taken) (path ++ ["0"]) a n ++ madeOf st (a :: b :: taken) (path ++ ["1"]) b n
      | .struct, [(_, fs)] => me ++ at_ path fs
      -- (`.` and `/` are of the way's own)
      | .union, cs => me ++ cs.flatMap fun (c, fs) => if c.any fun x => x == '.' || x == '/' then [] else at_ path (fs.map fun (f, a) => (s!"{c}/{f}", a))
      | _, _ => me
  | _, _ => []
/-- What a type's values are, in words. -/
def inWords (st : St) : Nat → Ty → String
  | 0, _ => "a value of its type"
  | n + 1, t => match t with
    | .nat => "a bigint, not negative" | .int => "a bigint" | .str => "a string without half surrogate pairs" | .char => "a character's number"
    | .u 64 => "a bigint of 64 bits, not negative" | .u w => s!"a number from 0 to {2 ^ w - 1}" | .fn .. => "a function"
    | .arr a => s!"an array, each element {inWords st n a}"
    | .data l => if l == "Bool" then "a boolean" else match st.types.find? (·.label == l) with
      | none => l
      | some ti => match shapeOf ti, ti.ctors with
        | .enum, cs => s!"one of {", ".intercalate (cs.map (quote ·.1))}"
        | .opt, [_, (_, [(_, a)])] => s!"{inWords st n a}, or null"
        | .pair, [(_, fs)] => s!"an array of {fs.length}: {"; ".intercalate (fs.map fun (_, a) => inWords st n a)}"
        | _, _ => let c := headOfB l; s!"{if ["A", "E", "I", "O", "U"].contains (c.take 1).toString then "an" else "a"} {c}"

/-- The TypeScript file of a translated program, and each exported function's public name (here
the core name itself: the wrapper, when there is one, is printed under it). `Gen`'s schema
uses the same list. `look` is given each function's text. -/
def moduleText (st : St) (roots : List Name) (runtime : String) (look : String → MetaM Unit := fun _ => pure ()) (L : Links := {}) : MetaM (TsFile × List (String × String × List String)) := do
  let env ← getEnv
  -- host-shaped boundaries: which records mirror, which exported
  -- functions get wrappers (see Backend/Boundary.lean)
  let isExp := isExported st roots
  let (_, mirrorsB) := boundary st roots
  let mirrorNamesB : List Name := mirrorsB.filterMap fun l =>
    ((tyInfoOfB st l).bind fun ti => ti.lean.getAppFn.constName?) <|>
    ((st.types.find? fun ti => ti.lean.getAppFn.constName?.map (·.toString) == some l).bind fun ti => ti.lean.getAppFn.constName?)
  -- a type with a host twin prints as `<Name>Core`, its twin under its name
  let mirrorNamesB := mirrorNamesB ++ (st.twinTypes ++ st.coreTypes).eraseDups.filter (!mirrorNamesB.contains ·)
  let coreRenamesB := coreRenames st roots
  let wrappersB := wrappers st roots
  let checkersB := checkers st roots
  let wrappedB := coreRenamesB.map (·.1)
  let coreNameOf (n : String) : String := (coreRenamesB.lookup n).getD (n ++ "Core")
  let prog : Prog := st.fns.toList.map fun f => (f.name, f.params, f.code)
  let cfg := cfgOf st
  let some js := toJS cfg prog |
    let bad := prog.find? fun (f, ps, e) => (fnJS cfg 200 f ps e).isNone
    let badT := cfg.D.filter fun (_, d) => !okShape cfg.D d
    throwError "no JavaScript for {bad.map (·.1)}; types {repr badT}"
  let mut types := #[]
  for f in st.fns do
    let (ts, r) ← lambdaTelescope f.lean fun xs b => return (← xs.mapM inferType, ← inferType b)
    for t in ts.push r do types ← userTypes t types
  -- and those that only a body mentions
  for t in st.types do types ← userTypes t.lean types
  let mut out : List Item := []
  for c in types.filter (!st.omitTypes.contains ·) do
    out := out ++ (← declType L st c mirrorNamesB).toList
    if mirrorNamesB.contains c && !st.twinTypes.contains c then out := out ++ (← declType L st c mirrorNamesB true).toList
  let texts ← st.types.toList.mapM fun t => return (t.label, ← tsType L mirrorNamesB false t.lean)
  let rec deep (n : Nat) (t : Ty) : Bool :=
    match n, t with
    | n + 1, .arr t => deep n t
    | n + 1, .data l => match st.types.find? (·.label == l) with
      | some t => !(t.lean.isAppOf ``List || t.lean.isAppOf ``Map || t.lean.isConstOf ``Bool) &&
          ((shapeOf t matches .enum | .union | .opt) || t.ctors.any fun (_, fs) => fs.any fun (_, t) => deep n t)
      | none => false
    | _, _ => false
  let several (t : Ty) : Option String := do
    let .data l := t | none
    if deep 8 t then (texts.lookup l).map TsTy.text else none
  -- the functions, as they are called in the file, and the names that no variable has
  let namesB : Cx := ⟨js.map fun (f, _) => (f, (L.fns.lookup f).getD ((coreRenamesB.lookup f).getD f))⟩
  let reservedB := "rt" :: globals ++ L.imports.map (·.1) ++ namesB.names.map (·.2)
  for (f, (_, fn)) in (st.fns.toList.zip js).filter (fun (f, _) => !st.omitFns.contains f.name) do
    if ("rt" :: globals ++ reservedWords).contains f.name then
      throwError "{f.name}: a function can't have this name in a TypeScript file, where it means something else; rename it"
    for p in fn.params do if prog.any (·.1 == p) then throwError "{f.name}: the parameter {p} has a function's name"
    for p in fn.params ++ Backend.Text.bound fn.body do if ("rt" :: globals ++ reservedWords).contains p then
      throwError "{f.name}: {p} can't be a variable's name in a TypeScript file, where it means something else: call the argument, or the variable, otherwise"
    -- (the wrapper's are the host's: with a twin, the twin's, which it calls)
    let sig (lean : Expr) (host : Bool) : MetaM (List TsTy × TsTy) := lambdaTelescope lean fun xs b => do
      return (← (fn.params.zip xs.toList).mapM fun (_, x) => do tsType L mirrorNamesB host (← inferType x), ← tsType L mirrorNamesB host (← inferType b))
    let (psC, retC) ← sig f.lean false
    let (psH, retH) ← match (st.twins.lookup f.name).bind fun tw => st.fns.toList.find? (·.name == tw) with
      | some tf => sig tf.lean false
      | none => sig f.lean true
    let some g := funcOf namesB (proved namesB several) reservedB ((cfg.S.lookup f.name).map (·.1) |>.getD []) f.name fn |
      throwError "{f.name}: leanto can't write this function in TypeScript in a way that its proofs cover"
    let g := { g with body := g.body.map (Check.Read.mapS clear) }
    let func (doc : List String) (exported : Bool) (g : Fun) (ps : List TsTy) (r : TsTy) : MetaM Item := do
      ofExcept (checkRead g)
      return .func doc exported [] g ps r
    let shown (i : Item) : String := "\n".intercalate i.lines
    if wrappedB.contains f.name then
      let item ← func [s!"`{f.name}`, without the checks of its arguments."] (isExp f) { g with name := coreNameOf f.name } psC retC
      look (shown item)
      out := out ++ [item]
      -- of lists, the host's twin (proved, over arrays) does the converting. (Without one gen refuses the function.)
      if let some (target, ts, _) := wrappersB.find? (·.2.2 == f.name) then
        let checks ← (fn.params.zip ts).mapM fun (p, t) => do
          let some q := ask checkersB t (.id p) | throwError "{f.name}: leanto can't check the argument {p}, {Leanto.withArticle t.key}"
          let q := match t, q with
            | .data l, .call (.id c) [_] => if grows st [] t then .call (.mem (.id "rt") "asked") [.str (markOf env st l), .id p, .id c] else q
            | _, _ => q
          return S.ifS (.un "!" q) [.ret (.call (.mem (.id "rt") "refused") [.str s!"{f.name}: {p}", .str (inWords st 4 t), .id p])] []
        let result : X := .call (.id target) (fn.params.map .id)
        let made := match st.fns.toList.find? (·.name == target) <|> st.fns.toList.find? (·.name == f.name) with
          | some g => madeOf st (wrappersB.flatMap fun (w : String × List Ty × String) => w.2.1) [] g.sig.2
          | none => []
        let result := if made.isEmpty then result else .call (.mem (.id "rt") "made") (result :: made.map fun (path, l) => .arr [.str (".".intercalate path), .str (markOf env st l)])
        out := out ++ [← func (← fnDoc st roots f) (isExp f) ⟨f.name, fn.params.map (·, ""), checks ++ [.ret result]⟩ psH retH]
    else
      let item ← func (← fnDoc st roots f) (isExp f) g psC retC
      look (shown item)
      out := out ++ [item]
  for (t, n) in checkersB do
    let some b := checkBody cfg.D checkersB t | throwError "leanto can't check that something is a {t.key}"
    let f : Fun := ⟨n, [("_v", "")], b⟩
    ofExcept (checkRead f)
    out := out ++ [.func [s!"Whether `_v` is {inWords st 4 t}."] false [] f [.simple "any"] (.simple "boolean")]
  let file : TsFile := { items := out, casts := (texts.map (·.2)).eraseDups }
  let named := file.qualifiers
  return ({ file with imports := (("rt", runtime) :: L.imports).filter fun (g, _) => named.contains g },
    (st.fns.toList.filter isExp).map fun f => (f.name, f.name, List.replicate f.sig.1.length "value"))

initialize registerTraceClass `small.time
/-- Off: code without `c ? a : b` and `{ ...e, f: v }`, as for a target that has neither. -/
register_option small.forms : Bool := { defValue := true }

open Elab Command in
/-- `#small_ts "file.ts" f g`: prove `f`, `g` and what they call, Lean to TypeScript, and write the TypeScript. -/
elab "#small_ts " file:str ids:ident+ : command => liftTermElabM <| withoutModifyingEnv <| (withTheReader Core.Context ({ · with maxHeartbeats := 2000000 * 1000 }) : TermElabM Unit → TermElabM Unit) do
  let roots ← ids.toList.mapM fun i => realizeGlobalConstNoOverloadWithInfo i.raw
  let t0 ← IO.monoMsNow
  let (st, all) ← HostTwin.translateWith (roots.head! ++ `module) roots (small.forms.get (← getOptions))
  let t1 ← IO.monoMsNow
  let base := roots.head! ++ `module
  let (code, _) ← moduleText st roots "./rt.ts"
  let t2 ← IO.monoMsNow
  proveAll base st false
  let t3 ← IO.monoMsNow
  let thms ← proveLang ``jsLang ``jsOK `typescript (cfgOf st) base st all
  let t4 ← IO.monoMsNow
  trace[small.time] "translate {t1 - t0} ms, TypeScript {t2 - t1} ms, prove {t3 - t2} ms, prove TypeScript {t4 - t3} ms"
  let path : System.FilePath := file.getString
  if let some d := path.parent then IO.FS.createDirAll d
  IO.FS.writeFile path code.text
  logInfo m!"proved from Lean to TypeScript, {st.fns.size} functions: {thms}\n{← inferType (mkConst thms.head!)}"

end Leanto.Backend.TypeScript
