import Leanto.Backend.TypeScript.TSTree
import Leanto.Backend.TypeScript.Checks
import Leanto.Backend.TypeScript.Model
import Leanto.Frontend.TwinRun
import Leanto.Verification.ToJSProof
import Leanto.Verification.JSOps
/-!
# JavaScript trees to TypeScript text, and modules

A function's body becomes a tree of TypeScript's syntax (TSTree.lean), which TSSyntax.lean writes as text and reads back:
a gen fails if the text doesn't read as that tree. Types are only for `tsc`: JavaScript ignores them.
-/
namespace Leanto.Backend.TypeScript
open Lean Meta Leanto.Frontend Leanto.Verification Leanto.Core Leanto.Verification.ToJS

/-- A function's text, read back: `head` is its text up to the body. It is an error if it doesn't read as `f`. -/
def funcText (head : String) (f : Func) : Except String String := do
  let text := s!"{head} \{\n{"\n".intercalate ((f.body.flatMap S.lines).map ("  " ++ ·))}\n}"
  match readBack f text with
  | .ok () => return text
  | .error e => throw s!"leanto wrote {f.name} as TypeScript that it can't read back, which is a bug in leanto: {e}"

/-! ## Types -/

/-- The name of a type parameter; a Greek letter gets its Latin one. -/
def tyVar (n : Name) : String :=
  let s := n.eraseMacroScopes.toString
  (([("α", "A"), ("β", "B"), ("γ", "C"), ("δ", "D"), ("ε", "E"), ("ι", "I"), ("κ", "K"), ("π", "P"), ("ρ", "R"), ("σ", "S"), ("τ", "T")] :
    List (String × String)).lookup s).getD (clean n)

def reservedTypeNames : List String :=
  ["Array", "BigInt", "Boolean", "Date", "Error", "Function", "JSON", "Map", "Math", "Number", "Object",
   "Promise", "Proxy", "RegExp", "Set", "String", "Symbol", "WeakMap", "WeakSet"]
/-- A user type's name, renamed with `_` when it would shadow a built-in
the generated module itself uses (`Date`, `RegExp`, …), matching the
other printers' collision rule (Go/Java/Python/Rust rename theirs). -/
def dataTypeName (c : Name) : String :=
  let n := c.getString!
  if reservedTypeNames.contains n then n ++ "_" else n

partial def tsType (t : Expr) (mirrors : List Name := []) : MetaM String := do
  let t ← whnfR (noId t)
  if t.isForall then
    return ← forallTelescope t fun xs b => do
      let ps ← xs.toList.zipIdx.mapM fun (x, i) => return s!"a{i}: {← tsType (← inferType x) mirrors}"
      return s!"({", ".intercalate ps}) => {← tsType b mirrors}"
  let args := t.getAppArgs
  let paren (s : String) : String := if (s.splitOn " ").length > 1 && !s.startsWith "{" then s!"({s})" else s
  match t.getAppFn.constName? with
  | some ``Nat | some ``Int | some ``UInt64 => return "bigint"
  | some ``UInt8 | some ``UInt16 | some ``UInt32 | some ``Char => return "number"
  | some ``String => return "string"
  | some ``Bool => return "boolean"
  | some ``List => return s!"rt.List<{← tsType args[0]! mirrors}>"
  | some ``Array => return s!"readonly {paren (← tsType args[0]! mirrors)}[]"
  | some ``Option =>
    if ← nullable args[0]! then return s!"rt.Boxed<{← tsType args[0]! mirrors}>" else return s!"{← tsType args[0]! mirrors} | null"
  | some ``Prod => return s!"readonly [{← tsType args[0]! mirrors}, {← tsType args[1]! mirrors}]"
  | some ``Map => return s!"rt.Map<{← tsType args[0]! mirrors}, {← tsType args[1]! mirrors}>"
  | some ``Set => return s!"rt.Set<{← tsType args[0]! mirrors}>"
  | some c =>
    let args ← typeArgs t
    let nm := dataTypeName c ++ (if mirrors.contains c then "Core" else "")
    if args.isEmpty then return nm
    return s!"{nm}<{", ".intercalate (← args.mapM fun a => tsType a mirrors)}>"
  | none =>
    if t.isFVar then return tyVar (← t.fvarId!.getUserName)
    throwError "no TypeScript type for{indentExpr t}"

/-- The host (boundary) spelling of a type: lists are arrays, mirrored
records are the host records, everything else as `tsType`. -/
partial def tsHostType (t : Expr) (mirrors : List Name) : MetaM String := do
  let t ← whnfR (noId t)
  if t.isForall then
    return ← forallTelescope t fun xs b => do
      let ps ← xs.toList.zipIdx.mapM fun (x, i) => return s!"a{i}: {← tsHostType (← inferType x) mirrors}"
      return s!"({", ".intercalate ps}) => {← tsHostType b mirrors}"
  let args := t.getAppArgs
  let paren (s : String) : String := if (s.splitOn " ").length > 1 && !s.startsWith "{" then s!"({s})" else s
  match t.getAppFn.constName? with
  | some ``Nat | some ``Int | some ``UInt64 => return "bigint"
  | some ``UInt8 | some ``UInt16 | some ``UInt32 | some ``Char => return "number"
  | some ``String => return "string"
  | some ``Bool => return "boolean"
  | some ``List => return s!"readonly {paren (← tsHostType args[0]! mirrors)}[]"
  | some ``Array => return s!"readonly {paren (← tsHostType args[0]! mirrors)}[]"
  | some ``Option =>
    -- an option of a type that is `null` itself (`Option`, `Map`; not a list, which is an array
    -- here) is a box, as in the core: `some none` is not `none`
    let t' := (← whnf args[0]!)
    if t'.isAppOf ``Option || t'.isAppOf ``Map then return s!"rt.Boxed<{← tsHostType args[0]! mirrors}>"
    else return s!"{← tsHostType args[0]! mirrors} | null"
  | some ``Prod => return s!"readonly [{← tsHostType args[0]! mirrors}, {← tsHostType args[1]! mirrors}]"
  | some ``Map | some ``Set => tsType t mirrors
  | some c =>
    let targs ← typeArgs t
    let nm := dataTypeName c
    if targs.isEmpty then return nm
    return s!"{nm}<{", ".intercalate (← targs.mapM fun a => tsHostType a mirrors)}>"
  | none =>
    if t.isFVar then return tyVar (← t.fvarId!.getUserName)
    return ← tsType t mirrors

/-- The types of users' own that `t` mentions, after those they mention. -/
partial def userTypes (t : Expr) (seen : Array Name) (within : List Name := []) : MetaM (Array Name) := do
  let t ← whnfR (noId t)
  let mut seen := seen
  for a in ← typeArgs t do seen ← userTypes a seen within
  let some c := t.getAppFn.constName? | return seen
  if c.getRoot ∈ [`Nat, `Int, `String, `Bool, `List, `Array, `Option, `Prod, `Char, `UInt8, `UInt16, `UInt32, `UInt64] ||
    c == ``Map || c == ``Set || seen.contains c || within.contains c then return seen
  let some (.inductInfo iv) := (← getEnv).find? c | return seen
  for cn in iv.ctors do
    seen ← forallTelescope (← inferType (← mkConstWithFreshMVarLevels cn)) fun ys _ => do
      let mut s := seen
      for y in ys do
        let yt ← inferType y
        unless yt.isAppOf c || (← isProp yt) do s ← userTypes yt s (c :: within)
      return s
  return seen.push c

/-- The lines of the doc comment of `n`, a type or function in Lean. -/
def docOf (n : Name) : MetaM (List String) := do
  let some d ← findDocString? (← getEnv) n | return []
  return (d.trimAscii.toString.splitOn "\n").map fun l => l.trimAsciiEnd.toString
/-- That of the function that `f` is the code of, if others can call it. -/
def fnDoc (st : St) (roots : List Name) (f : Fn) : MetaM (List String) := do
  let some (l, _) := st.plain.toList.find? fun (l, n) => n == f.name && roots.contains l | return []
  let doc ← docOf l
  let notes := st.notes.lookup l |>.getD []
  return doc ++ (if doc.isEmpty || notes.isEmpty then [] else [""]) ++ notes
/-- `/** … */`, where a line may hold neither end of it. -/
def starDoc (ls : List String) : List String :=
  match ls.map (·.replace "*/" "*\u200b/") with
  | [] => []
  | [l] => [s!"/** {l} */"]
  | ls => ["/**"] ++ ls.map (fun l => if l.isEmpty then " *" else s!" * {l}") ++ [" */"]
def above (ls : List String) : String := String.join (ls.map (· ++ "\n"))

/-- How a type's values are written. -/
def shapeOf (t : TyInfo) : Shape :=
  if t.lean.isAppOf ``List || t.lean.isAppOf ``Map then .nul
  else if t.lean.isAppOf ``Option then .opt
  else if t.lean.isAppOf ``Prod then .pair
  else match t.ctors with
    | cs => if cs.all (·.2.isEmpty) then .enum else if cs.length == 1 then .struct else .union

def declType (st : St) (c : Name) (mirrors : List Name := []) (host : Bool := false) : MetaM String := do
  let some (.inductInfo iv) := (← getEnv).find? c | throwError "{c}"
  let some ti := st.types.find? (·.lean.isAppOf c) | return ""
  let params ← forallBoundedTelescope iv.type iv.numParams fun xs _ => do
    (← xs.toList.filterM fun x => return (← inferType x).isSort).mapM fun x => return tyVar (← x.fvarId!.getUserName)
  let cnm := dataTypeName c ++ (if !host && mirrors.contains c then "Core" else "")
  let n := if params.isEmpty then cnm else s!"{cnm}<{", ".intercalate params}>"
  let ctors ← iv.ctors.zip ti.ctors |>.mapM fun (cn, (name, fs)) => do
    forallTelescope (← inferType (← mkConstWithFreshMVarLevels cn)) fun ys _ => do
      let ts ← (← dataOf cn (ys.toList.drop iv.numParams)).mapM fun y => do if host then tsHostType (← inferType y) mirrors else tsType (← inferType y) mirrors
      return (name, (fs.zip ts).map fun ((f, _), t) => s!"readonly {f}: {t}")
  match shapeOf ti with
  | .enum => return s!"export type {n} = {" | ".intercalate (ctors.map (quote ·.1))};\n"
  | .struct => return s!"export interface {n} \{\n" ++ String.join (ctors.head!.2.map (s!"  {·};\n")) ++ "}\n"
  | _ =>
    let cs := ctors.map fun (c, fs) => s!"  | \{ {"; ".intercalate (s!"readonly tag: {quote c}" :: fs)} }"
    return s!"export type {n} =\n{"\n".intercalate cs};\n"

/-- An option of a type that has `null` itself is `null` or a box. -/
def isBoxed (st : St) (t : TyInfo) : Bool := t.lean.isAppOf ``Option && match t.ctors with
  | [_, (_, [(_, .data l)])] => st.types.any fun t' => t'.label == l && (shapeOf t' matches .opt | .nul)
  | _ => false
def cfgOf (st : St) (wrapped : List String := []) : Cfg where
  D := st.types.toList.map fun t => (t.label, ⟨if isBoxed st t then .nul else shapeOf t, t.ctors⟩)
  S := st.fns.toList.map fun f => ((if wrapped.contains f.name then f.name ++ "Core" else f.name), f.sig)
  forms := st.forms

deriving instance ToExpr for Shape
deriving instance ToExpr for TyDef


/-! ## Host-shaped boundaries

Exported functions whose signatures mention `List` (directly or through a record) get host signatures: lists are arrays,
records are mirrored with host field types. The core function keeps the core types under a `<Name>Core` type / `<name>Core`
function. The conversion is Lean (Leanto/Frontend/HostTwin.lean), and proved as the rest is: the function that the host
calls is a call of the twin. -/

/-- Why the host can't be given the function `f`, if it can't: its lists have no twin. -/
def untwinned (st : St) (converted : List String) : List String :=
  converted.filter fun f => !st.omitFns.contains f && (st.twins.lookup f).isNone

def shortOfB (l : String) : String :=
  let n := (((l.splitOn "<").headD l).splitOn ".").getLast?.getD l
  if reservedTypeNames.contains n then n ++ "_" else n

def headOfB (l : String) : String :=
  (((l.splitOn "<").headD l).splitOn ".").getLast?.getD l

def tyInfoOfB (st : St) (l : String) : Option TyInfo := st.types.find? (·.label == l)

def subTysB (st : St) (t : Ty) : List Ty :=
  match t with
  | .arr α => [α]
  | .data l => ((tyInfoOfB st l).map fun ti => ti.ctors.flatMap fun (_, fs) => fs.map (·.2)).getD []
  | _ => []

partial def walkTysB (st : St) (ts : List Ty) : List Ty :=
  let init := ts
  let rec go (seen : List Ty) (todo : List Ty) : List Ty :=
    match todo with
    | [] => seen
    | t :: r =>
      if seen.contains t then go seen r
      else go (seen ++ [t]) (r ++ subTysB st t)
  go [] init

def labelArgsB (l : String) : List String :=
  match l.splitOn "<" with
  | [] => []
  | _ :: rest =>
    let joined := "<".intercalate rest
    let inside : String := (joined.take (joined.length - 1)).toString
    let rec splitTop (s : List Char) (depth : Nat) (cur : String) (acc : List String) : List String :=
      match s with
      | [] => acc ++ [cur.trimAscii.toString]
      | '<' :: r => splitTop r (depth + 1) (cur ++ "<") acc
      | '>' :: r => splitTop r (depth - 1) (cur ++ ">") acc
      | ',' :: r => if depth == 0 then splitTop r depth "" (acc ++ [cur.trimAscii.toString]) else splitTop r depth (cur ++ ",") acc
      | c :: r => splitTop r depth (cur.push c) acc
    if inside.isEmpty then [] else splitTop inside.toList 0 "" []

/-- The argument `i` of the type `l`. One that no value has the type of (`T Nat`, of `inductive T (α) | node (kids : List (T α)) | leaf`)
isn't in `all`, and no field says what it is. -/
def elemTyB (st : St) (all : List Ty) (l : String) (i : Nat) : Ty :=
  let known := all ++ [.nat, .int, .str, .char, .u 8, .u 16, .u 32, .u 64, .data "Bool"] ++ st.types.toList.map (.data ·.label)
  let rec byKey : Nat → String → Option Ty
    | 0, _ => none
    | n + 1, k => known.find? (·.key == k) <|>
      if k.startsWith "Array<" then (byKey n ((k.drop 6).dropEnd 1).toString).map .arr else none
  match (labelArgsB l)[i]? with
  | none => ((subTysB st (.data l))[i]?).getD .nat
  | some k => match byKey k.length k with
    | some t => t
    | none => match (subTysB st (.data l))[i]? with
      | some t => if (walkTysB st [t]).contains (.data l) then .data k else t
      | none => .nat

/-- What a type mentions: the types of its fields, and its arguments (Lean's twin for the host has another type there too,
where no field has a value of it). -/
def mentionedB (st : St) (all : List Ty) (l : String) : List Ty :=
  subTysB st (.data l) ++ (List.range (labelArgsB l).length).map (elemTyB st all l)
/-- `walkTysB`, through what the types mention. -/
partial def walkMentionedB (st : St) (all : List Ty) (seen todo : List Ty) : List Ty :=
  match todo with
  | [] => seen
  | t :: r => if seen.contains t then walkMentionedB st all seen r else
    walkMentionedB st all (seen ++ [t]) (r ++ match t with | .arr α => [α] | .data l => mentionedB st all l | _ => [])

def nullableTyB (t : Ty) : Bool :=
  match t with
  | .data l => ["Option", "List", "Map"].contains (headOfB l)
  | _ => false

partial def mentionsListB (st : St) (all : List Ty) (mirrors : List String) (t : Ty) : Bool :=
  let rec go (seen : List String) (t : Ty) : Bool :=
    match t with
    | .arr α => go seen α
    | .data l =>
      if headOfB l == "List" || mirrors.contains l then true
      else
        (mentionedB st all l).any fun ft => !(seen.contains l) && go (l :: seen) ft
    | _ => false
  go [] t

def needsConvB (st : St) (all : List Ty) (mirrors : List String) (t : Ty) : Bool :=
  mentionsListB st all mirrors t

/-- Base consts of generic types (labels with arguments) that need a
conversion in some application: typed languages split these into a
core declaration (`<Name>Core`, core field types) and a host
declaration (host field types). -/
def mirrorBaseConstsB (st : St) (all : List Ty) (mirrors : List String) (sigs : List Ty) : List Name :=
  (walkTysB st sigs).filterMap fun t => match t with
    | .data l =>
      if (l.splitOn "<").length > 1 && needsConvB st all mirrors t then
        (tyInfoOfB st l).bind fun ti =>
          match ti.lean.getAppFn.constName? with
          | some c => if shapeOf ti matches .struct | .union then some c else none
          | none => none
      else none
    | _ => none

partial def mirrorLabelsB (st : St) (all : List Ty) (sigs : List Ty) : List String :=
  let reach := (walkMentionedB st all [] sigs).filterMap fun t => match t with
    | .data l => if (headOfB l ∈ ["List", "Option", "Pair", "Map", "Set", "Bool"]) || (l.splitOn "<").length > 1 then none else some l
    | _ => none
  let rec fix (fuel : Nat) (mirrors : List String) : List String :=
    if fuel == 0 then mirrors
    else
      let add := reach.filter fun l =>
        if mirrors.contains l then false
        else
          (mentionedB st all l).any (mentionsListB st all mirrors)
      if add.isEmpty then mirrors else fix (fuel - 1) (mirrors ++ add)
  fix (reach.length + 1) []

def convKeyB (t : Ty) : String :=
  "__" ++ String.ofList (t.key.toList.map fun c => if c.isAlpha || c.isDigit then c else '_')

/-- The exported functions' signature types that keep a printed conversion: those of the
functions without a host twin (a twin's wrapper converts nothing). -/
def untwinnedSigTys (st : St) (isExp : Fn → Bool) : List Ty :=
  (st.fns.toList.filter fun f => isExp f && (st.twins.lookup f.name).isNone).flatMap fun f => f.sig.1 ++ [f.sig.2]

/-- The mirrored types that keep printed converters: those without a host twin. -/
def untwinnedMirrors (st : St) (mirrors : List String) : List String :=
  mirrors.filter fun l =>
    match (tyInfoOfB st l).bind (·.lean.getAppFn.constName?) with
    | some c => !st.twinTypes.contains c
    | none => true

def isExported (st : St) (roots : List Name) (f : Fn) : Bool := st.plain.toList.any fun (l, n) => n == f.name && roots.contains l
/-- The exported functions whose signatures hold lists. -/
def converted (st : St) (roots : List Name) : List String :=
  let expSigTys : List Ty := st.fns.toList.filter (isExported st roots) |>.flatMap fun f => f.sig.1 ++ [f.sig.2]
  let allTysB := walkTysB st expSigTys
  let mirrorsB := mirrorLabelsB st allTysB expSigTys
  (st.fns.toList.filter fun f => isExported st roots f && (f.sig.1 ++ [f.sig.2]).any (needsConvB st allTysB mirrorsB)).map (·.name)
/-- The exported functions that get a wrapper, which checks its arguments, with the names of the functions they wrap. -/
def coreRenames (st : St) (roots : List Name) : List (String × String) :=
  let conv := converted st roots
  let wrappedB : List String := (st.fns.toList.filter fun f => isExported st roots f && (!f.sig.1.isEmpty || conv.contains f.name)).map (·.name)
  wrappedB.foldl (fun acc w =>
    let taken := acc.map (·.2) ++ (st.fns.toList.map (·.name)).filter (· != w)
    let go (cand : String) : String := (List.range 10).foldl (fun c _ => if taken.contains c then c ++ "Core" else c) cand
    acc ++ [(w, go (w ++ "Core"))]) []
/-- The types of a module's signatures, and those that mirror the host's. -/
def boundary (st : St) (roots : List Name) : List Ty × List String :=
  let expSigTys : List Ty := st.fns.toList.filter (isExported st roots) |>.flatMap fun f => f.sig.1 ++ [f.sig.2]
  let allTysB := walkTysB st expSigTys
  let mirrorsB0 := mirrorLabelsB st allTysB expSigTys
  (allTysB, mirrorsB0 ++ (mirrorBaseConstsB st allTysB mirrorsB0 (untwinnedSigTys st (isExported st roots))).map (·.toString))
/-- The types that the module's file has in two forms. -/
def coreTypes (st : St) (roots : List Name) : List Name :=
  ((boundary st roots).2.filterMap fun l =>
    ((tyInfoOfB st l).bind fun ti => ti.lean.getAppFn.constName?) <|>
    ((st.types.find? fun ti => ti.lean.getAppFn.constName?.map (·.toString) == some l).bind fun ti => ti.lean.getAppFn.constName?)) ++ st.twinTypes ++ st.coreTypes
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

/-- `Array<Shop.Rule>`: `ArrayRule` -/
def checkedName (k : String) : String :=
  let parts := (String.ofList (k.toList.map fun c => if inWord c || c == '.' then c else ' ')).splitOn " " |>.filter (!·.isEmpty)
  String.join (parts.map fun p => let p := (p.splitOn ".").getLastD p; String.ofList (match p.toList with | c :: r => c.toUpper :: r | [] => []))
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
/-- What `rt.made` and `rt.asked` call the type `l`. Models that know nothing of each other can share one rt.ts, and each can have a type of
its own of that name, in a namespace or not: so each type that a module of the user's declares is followed by that module, where it stands in
`l`. A type that several models take from one module has one name in all of them. (A host twin is declared by gen, and has its module in its name.) -/
def markOf (env : Environment) (st : St) (l : String) : String :=
  let from? (word : String) : Option Name := st.types.toList.findSome? fun ti => do
    let c ← ti.lean.getAppFn.constName?
    guard (toString c == word)
    let m := env.header.moduleNames[(← env.getModuleIdxFor? c).toNat]!
    guard !([`Init, `Std, `Lean, `Leanto].contains m.getRoot)
    return m
  let said (word : List Char) : List Char :=
    let w := String.ofList word.reverse
    match from? w with | some m => s!"{w} of {m}".toList | none => w.toList
  -- (what is between the names in a `Ty.key`)
  let rec go (word : List Char) : List Char → List Char
    | [] => said word
    | c :: r => if "<>, ".contains c then said word ++ c :: go [] r else go (c :: word) r
  String.ofList (go [] l.toList)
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

/-- The TypeScript of a translated program, and each exported function's public name (here
the core name itself: the wrapper, when there is one, is printed under it). `Gen`'s schema
uses the same list. `look` is given each function's text. -/
def moduleText (st : St) (roots : List Name) (runtime : String) (look : String → MetaM Unit := fun _ => pure ()) : MetaM (String × List (String × String × List String)) := do
  let env ← getEnv
  -- host-shaped boundaries: which records mirror, which exported
  -- functions get wrappers (see the boundary section above)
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
  let mut out := ""
  for c in types.filter (!st.omitTypes.contains ·) do
    let d ← declType st c mirrorNamesB
    unless d.isEmpty do out := out ++ above (starDoc (← docOf c)) ++ d ++ "\n"
    if mirrorNamesB.contains c && !st.twinTypes.contains c then
      let md ← declType st c mirrorNamesB true
      unless md.isEmpty do out := out ++ above (starDoc (← docOf c)) ++ md ++ "\n"
  let texts ← st.types.toList.mapM fun t => return (t.label, ← tsType t.lean mirrorNamesB)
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
    if deep 8 t then texts.lookup l else none
  for (f, (_, fn)) in (st.fns.toList.zip js).filter (fun (f, _) => !st.omitFns.contains f.name) do
    if ("rt" :: globals ++ reservedWords).contains f.name then
      throwError "{f.name}: a function can't have this name in a TypeScript file, where it means something else; rename it"
    for p in fn.params do if prog.any (·.1 == p) then throwError "{f.name}: the parameter {p} has a function's name"
    let sig ← lambdaTelescope f.lean fun xs b => do
      let ps ← (fn.params.zip xs.toList).mapM fun (p, x) => return s!"{p}: {← tsType (← inferType x) mirrorNamesB}"
      let ph ← (fn.params.zip xs.toList).mapM fun (p, x) => return s!"{p}: {← tsHostType (← inferType x) mirrorNamesB}"
      return (", ".intercalate ps, ← tsType (← inferType b) mirrorNamesB, ", ".intercalate ph, ← tsHostType (← inferType b) mirrorNamesB)
    let ⟨psC, retC, psH, retH⟩ := sig
    let Γ := fn.params.zip ((cfg.S.lookup f.name).map (·.1) |>.getD [])
    let g := funcOf ⟨coreRenamesB⟩ several Γ f.name fn
    let g := { g with body := S.clearL g.body }
    let exp := if isExp f then "export " else ""
    if wrappedB.contains f.name then
      let text ← ofExcept (funcText s!"{exp}function {coreNameOf f.name}({psC}): {retC}" g)
      look text
      out := out ++ above (starDoc [s!"`{f.name}`, without the checks of its arguments."]) ++ text ++ "\n\n"
      -- of lists, the host's twin (proved, over arrays) does the converting. (Without one gen refuses the function.)
      if let some (target, ts, _) := wrappersB.find? (·.2.2 == f.name) then
        let checks ← (fn.params.zip ts).mapM fun (p, t) => do
          let some q := ask checkersB t (.id p) | throwError "{f.name}: leanto can't check the argument {p}, {Leanto.withArticle t.key}"
          let q := match t, q with
            | .data l, .call (.id c) [_] => if grows st [] t then .call (.mem (.id "rt") "asked") [.str (markOf env st l), .id p, .id c] else q
            | _, _ => q
          return S.ifS (.not q) [.ret (.call (.mem (.id "rt") "refused") [.str s!"{f.name}: {p}", .str (inWords st 4 t), .id p])] none
        let result : X := .call (.id target) (fn.params.map .id)
        let made := match st.fns.toList.find? (·.name == target) <|> st.fns.toList.find? (·.name == f.name) with
          | some g => madeOf st (wrappersB.flatMap fun (w : String × List Ty × String) => w.2.1) [] g.sig.2
          | none => []
        let result := if made.isEmpty then result else .call (.mem (.id "rt") "made") (result :: made.map fun (path, l) => .arr [.str (".".intercalate path), .str (markOf env st l)])
        let text ← ofExcept (funcText s!"{exp}function {f.name}({psH}): {retH}" ⟨f.name, fn.params, checks ++ [.ret result]⟩)
        out := out ++ above (starDoc (← fnDoc st roots f)) ++ text ++ "\n\n"
    else
      let text ← ofExcept (funcText s!"{exp}function {f.name}({psC}): {retC}" g)
      look text
      out := out ++ above (starDoc (← fnDoc st roots f)) ++ text ++ "\n\n"
  for (t, n) in checkersB do
    let some b := checkBody cfg.D checkersB t | throwError "leanto can't check that something is a {t.key}"
    let text ← ofExcept (funcText s!"function {n}(_v: any): boolean" ⟨n, ["_v"], b⟩)
    out := out ++ above (starDoc [s!"Whether `_v` is {inWords st 4 t}."]) ++ text ++ "\n\n"
  return ((if (out.splitOn "rt.").length > 1 then s!"import * as rt from \"{runtime}\";\n\n" else "") ++ out,
    (st.fns.toList.filter isExp).map fun f => (f.name, f.name, List.replicate f.sig.1.length "value"))

/-! ## The theorem of each exported function, from Lean to TypeScript -/

def qTy (t : Ty) : Expr := toExpr t

/-- What a language's theorems say of the host's functions: they are an `ty`, which `fits` the oracle; and where a function
takes none, there are none, which fit. (`fits`: the oracle, the functions' types, and the functions.) -/
structure HostPart where
  ty : Expr
  fits : Expr → Expr → Expr → Expr
  none : Expr × Expr
/-- What a theorem about the function `f` is made of: the oracle, the types of the host's functions, those and that they fit it, the arguments `vs`
and the result `v` in the core, and proofs of what `f`'s code and signature are, and that the core gives `v`. -/
structure RootPart where
  (f : Fn) (o types host fits vs v hf hS hv : Expr)

def noTypes : Expr := mkLambda `k .default (mkConst ``Nat) (mkConst ``Ty.nat)
/-- A theorem of each root, by `make`, which may have none; checked by the kernel, and with no axioms but Lean's. -/
def proveRoots (what : String) (name : Name → Name) (base : Name) (st : St) (roots : List Name) (host : HostPart) (make : RootPart → MetaM (Option Expr)) : MetaM (List Name) := do
  let P := mkConst (base ++ `prog)
  let tSig := mkApp2 (mkConst ``Prod [0, 0]) (mkApp (mkConst ``List [0]) (mkConst ``Ty)) (mkConst ``Ty)
  let seen ← IO.mkRef ({} : NameHashSet)
  let mut out := []
  for f in st.fns, i in [0:st.fns.size] do
    let some (l, _) := st.plain.toList.find? fun (l, n) => n == f.name && roots.contains l | continue
    let f0 ← IO.monoMsNow
    let (ts, r) := f.sig
    let pf ← withCurrHeartbeats <| lambdaTelescope f.lean fun xs app => do
      let hf := mkConst (foundName base i)
      let hS := rflOf (mkApp (mkConst ``Option [0]) tSig) <| mkApp2 (mkConst ``Option.some [0]) tSig (mkApp4 (mkConst ``Prod.mk [0, 0]) (mkApp (mkConst ``List [0]) (mkConst ``Ty)) (mkConst ``Ty) (toExpr ts) (toExpr r))
      let noO := mkApp (mkConst ``Oracle.mk) (mkLambda `k .default (mkConst ``Nat) (mkLambda `vs .default (mkApp (mkConst ``List [0]) (mkConst ``V)) (mkApp (mkConst ``Option.none [0]) (mkConst ``V))))
      let thm := mkConst (base ++ f.name.toName)
      -- the oracle is a parameter of the theorem, as are the host functions' numbers and that the oracle agrees with them
      let hasCb ← xs.anyM isCb
      let v ← mkEnc app
      if !hasCb then
        let vs := mkL (mkConst ``V) (← xs.toList.mapM mkEnc)
        return ← (← make { f, o := noO, types := noTypes, host := host.none.1, fits := host.none.2, vs, v, hf, hS, hv := mkAppN thm (#[noO] ++ xs) }).mapM (mkLambdaFVars xs ·)
      withLocalDeclD `o (mkConst ``Oracle) fun o => do
      let c : PCtx := { o, P, fns := #[], thms := {} }
      withCbs c xs fun c extra => do
      withLocalDeclD `jty (mkForall `k .default (mkConst ``Nat) (mkConst ``Ty)) fun jty => do
      withLocalDeclD `jext host.ty fun j => do
      withLocalDeclD `hh (host.fits o jty j) fun hh => do
        let vs := mkL (mkConst ``V) (← xs.toList.mapM (encC c))
        (← make { f, o, types := jty, host := j, fits := hh, vs, v, hf, hS, hv := mkAppN thm (#[o] ++ xs ++ extra) }).mapM (mkLambdaFVars (#[o] ++ xs ++ extra ++ #[jty, j, hh]) ·)
    let some pf := pf | continue
    let n := name l
    withOptions (Elab.async.set · false) do
      withCurrHeartbeats do Kernel.addThm { name := n, levelParams := [], type := ← inferType pf, value := pf }
    if let some a ← Kernel.badAxiom seen n then throwError "{n} depends on {a}"
    smallLog s!"{what}: {f.name} in {(← IO.monoMsNow) - f0} ms"
    out := out ++ [n]
  return out

/-- The configuration and the types' search tree, under `kb`, once: what the theorems are about. -/
def declareCfg (cfg : Cfg) (kb : Name) : MetaM Unit := do
  if (← getEnv).contains (kb ++ `cfg) then return
  let D := mkConst (kb ++ `types); let S := mkConst (kb ++ `sigs); let C := mkConst (kb ++ `cfg)
  let tyNames := Name.num (kb ++ `types) 0
  addDecl <| .defnDecl { name := kb ++ `types, levelParams := [], type := mkConst ``Types, value := toExpr cfg.D, hints := .abbrev, safety := .safe }
  addDecl <| .defnDecl { name := kb ++ `sigs, levelParams := [], type := mkConst ``Sigs, value := toExpr cfg.S, hints := .abbrev, safety := .safe }
  addDecl <| .defnDecl { name := kb ++ `cfg, levelParams := [], type := mkConst ``Cfg, value := mkApp6 (mkConst ``Cfg.mk) D S (toExpr cfg.forms) (toExpr cfg.whole) (toExpr cfg.sigT) (toExpr cfg.tyT), hints := .abbrev, safety := .safe }
  -- the search tree of the types holds the types: each entry, at its place in the list
  let tDef := mkConst ``TyDef
  addNames tyNames tDef D (cfg.D.map (·.1))
  let at_ : Std.HashMap String Nat := .ofList (cfg.D.map (·.1)).zipIdx
  let and2 (a b : Expr) : MetaM Expr := do return mkApp4 (mkConst ``And.intro) (← inferType a) (← inferType b) a b
  let rec holds : Names.Tree TyDef → MetaM Expr
    | .leaf => return mkConst ``True.intro
    | .node l k x d r => do
      let some i := at_[x]? | throwError "{x} is not a type of the program"
      let hk := rflOf (mkConst ``Nat) (mkRawNatLit k)
      let hk := mkExpectedPropHint hk (mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkApp (mkConst ``Names.key) (mkStrLit x)) (mkRawNatLit k))
      and2 (← and2 hk (lookupAt tyNames tDef D i x (toExpr d))) (← and2 (← holds l) (← holds r))
  withOptions (Elab.async.set · false) do
    Kernel.addThm { name := tyNames.str "ok", levelParams := [], type := mkApp (mkConst ``Cfg.TypesOK) C, value := ← holds cfg.tyT }

/-- For each root `f`: on arguments that hold `f`'s arguments, its code in the language `lang` returns `f`'s
value. `ok` proves the language's operations; `as` ends the theorem's name. The configuration, and
that the whole program translates (`hasJS`, which the kernel works out), are declared under
`base ++ key`, once: languages with one configuration share them. -/
def proveLang (lang ok as : Name) (cfg : Cfg) (base : Name) (st : St) (roots : List Name) (key : Name := .anonymous) : MetaM (List Name) := do
  let kb := base ++ key
  let D := mkConst (kb ++ `types); let S := mkConst (kb ++ `sigs); let P := mkConst (base ++ `prog)
  let C := mkConst (kb ++ `cfg)
  let tyNames := Name.num (kb ++ `types) 0
  declareCfg cfg kb
  unless (← getEnv).contains (kb ++ `hasJS) do
    let isSome := mkApp2 (mkConst ``Option.isSome [0]) (mkConst ``JProg) (mkApp2 (mkConst ``toJS) C P)
    let tt := mkConst ``Bool.true
    let refl := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) tt
    let h0 ← IO.monoMsNow
    -- one kernel check per function, each with a cache of its own (toJS_isSome_of)
    let lem := mkApp2 (mkConst ``toJS_isSome_of) C P
    let .forallE _ tD (.forallE _ _ _ _) _ ← whnfD (← inferType lem) | throwError "toJS_isSome_of: unexpected type"
    let fnOK := mkApp (mkConst ``fnOK) C
    let tElem := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``String) (mkApp2 (mkConst ``Prod [0, 0]) (mkApp (mkConst ``List [0]) (mkConst ``String)) (mkConst ``E))
    let some (.defnInfo pv) := (← getEnv).find? (base ++ `prog) | throwError "no {base ++ `prog}"
    let mut elems := #[]
    let mut l := pv.value
    while l.isAppOfArity ``List.cons 3 do
      elems := elems.push (l.appFn!.appArg!, l.appArg!); l := l.appArg!
    unless l.isAppOfArity ``List.nil 1 do throwError "{base ++ `prog} is not a list literal"
    -- chunks of functions: a chunk shares the kernel's cache, which goes when it ends. On billing
    -- (331 functions) the whole program at once peaked at 10 GB; chunks of 40 at 5.7 GB, 10 s slower;
    -- one at a time at 3 GB, but 4× slower (measured 2026-12-17)
    let chunk := 40
    let allOf (t : Expr) := mkApp3 (mkConst ``allOf) tElem fnOK t
    let tail (i : Nat) : Expr := if h : i < elems.size then mkApp3 (mkConst ``List.cons [0]) tElem elems[i].1 elems[i].2 else l
    withOptions (Elab.async.set · false) do
      Kernel.addThm { name := kb ++ `shapes, levelParams := [], type := tD, value := refl }
      -- from the last chunk back: allOf of the tail at i, from the chunk at i and allOf of the tail after it
      let mut pf := mkConst ``True.intro
      let starts := (List.range ((elems.size + chunk - 1) / chunk)).map (· * chunk)
      for i in starts.reverse do
        progress s!"{as}: hasJS chunk {i / chunk + 1}/{starts.length} ({elems.size} functions)..."
        let k := min chunk (elems.size - i)
        let okk := mkApp3 (mkConst ``okUpTo) C (toExpr k) (tail i)
        let n := kb ++ (`chunk).appendIndexAfter i
        Kernel.addThm { name := n, levelParams := [], type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) okk tt, value := refl }
        pf := mkAppN (mkConst ``allOf_of_okUpTo) #[C, toExpr k, tail i, mkConst n, pf]
      Kernel.addThm { name := kb ++ `hasJS, levelParams := [], type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) isSome tt, value := mkApp2 lem (mkConst (kb ++ `shapes)) pf }
    smallLog s!"{as}: the whole program translates (hasJS, {elems.size} functions) in {(← IO.monoMsNow) - h0} ms"
  let tJExt := mkForall `k .default (mkConst ``Nat) (mkForall `τ .default (mkConst ``Ty) (mkForall `ws .default (mkApp (mkConst ``List [0]) (mkConst ``J)) (mkApp (mkConst ``Option [0]) (mkConst ``J))))
  let noJ := mkLambda `k .default (mkConst ``Nat) (mkLambda `τ .default (mkConst ``Ty) (mkLambda `ws .default (mkApp (mkConst ``List [0]) (mkConst ``J)) (mkApp (mkConst ``Option.none [0]) (mkConst ``J))))
  proveRoots s!"{as}" (· ++ as) base st roots
    { ty := tJExt
      fits := fun o t j => mkAppN (mkConst ``HostOK) #[mkConst lang, mkApp2 (mkConst ``JHost.mk) t j, o, D]
      none := (noJ, mkAppN (mkConst ``HostOK.none) #[mkConst lang, mkApp2 (mkConst ``JHost.mk) noTypes noJ, D]) }
    fun x => return some <| let jh := mkApp2 (mkConst ``JHost.mk) x.types x.host; mkAppN (mkConst ``ts_ok) #[mkConst lang, jh, mkApp (mkConst ok) jh, C, P, x.o, mkConst (tyNames.str "ok"), x.fits, mkConst (kb ++ `hasJS),
      mkStrLit x.f.name, toExpr x.f.params, qE x.f.code, toExpr x.f.sig.1, toExpr x.f.sig.2, x.vs, x.v, x.hf, x.hS, x.hv]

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
  let (text, _) ← moduleText st roots "./rt.ts"
  let t2 ← IO.monoMsNow
  proveAll base st false
  let t3 ← IO.monoMsNow
  let thms ← proveLang ``jsLang ``jsOK `typescript (cfgOf st) base st all
  let t4 ← IO.monoMsNow
  trace[small.time] "translate {t1 - t0} ms, TypeScript {t2 - t1} ms, prove {t3 - t2} ms, prove TypeScript {t4 - t3} ms"
  let path : System.FilePath := file.getString
  if let some d := path.parent then IO.FS.createDirAll d
  IO.FS.writeFile path text
  logInfo m!"proved from Lean to TypeScript, {st.fns.size} functions: {thms}\n{← inferType (mkConst thms.head!)}"

end Leanto.Backend.TypeScript
