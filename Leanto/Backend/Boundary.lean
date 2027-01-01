import Leanto.Backend.Types
/-! # Host-shaped boundaries

Exported functions whose signatures mention `List` (directly or through a record) get host signatures: lists are arrays,
records are mirrored with host field types. The core function keeps the core types under a `<Name>Core` type / `<name>Core`
function. The conversion is Lean (Leanto/Frontend/HostTwin.lean), and proved as the rest is: the function that the host
calls is a call of the twin.
 -/
namespace Leanto.Backend
open Lean Meta Leanto.Frontend Leanto.Verification Leanto.Core Leanto.Verification.ToJS

/-- The names `xs` in `what`, a type or one of its constructors, are all different. -/
def distinct (what : String) (xs : List String) : MetaM Unit := do
  for x in xs do if xs.count x > 1 then throwError "{what}: two of its parts are called {x} in the generated code: rename one of them in Lean"

/-- Each type's names in the generated code are its own. `ds`: the Lean name of each, and what it is called. -/
def distinctTypes (ds : List (Name × List String)) : MetaM Unit := do
  for (c, ns) in ds do for n in ns do
    if let some (d, _) := ds.find? fun (d, ms) => d != c && ms.contains n then
      throwError "{c} and {d} would both be called {n} in the generated code: rename one"
  distinct "types" (ds.flatMap (·.2))

/-- Why the host can't be given the function `f`, if it can't: its lists have no twin. -/
def untwinned (st : St) (converted : List String) : List String :=
  converted.filter fun f => !st.omitFns.contains f && (st.twins.lookup f).isNone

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

partial def mentionsListB (st : St) (all : List Ty) (mirrors : List String) (t : Ty) : Bool :=
  let rec go (seen : List String) (t : Ty) : Bool :=
    match t with
    | .arr α => go seen α
    | .data l =>
      if (l.splitOn "<").head? == some "List" || mirrors.contains l then true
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
    | .data l => if l == "Bool" || (l.splitOn "<").length > 1 then none else some l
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

/-- The exported functions' signature types that keep a printed conversion: those of the
functions without a host twin (a twin's wrapper converts nothing). -/
def untwinnedSigTys (st : St) (isExp : Fn → Bool) : List Ty :=
  (st.fns.toList.filter fun f => isExp f && (st.twins.lookup f.name).isNone).flatMap fun f => f.sig.1 ++ [f.sig.2]

def isExported (st : St) (roots : List Name) (f : Fn) : Bool := st.plain.toList.any fun (l, n) => n == f.name && roots.contains l
/-- The exported functions whose signatures hold lists. -/
def converted (st : St) (roots : List Name) : List String :=
  let expSigTys : List Ty := st.fns.toList.filter (isExported st roots) |>.flatMap fun f => f.sig.1 ++ [f.sig.2]
  let allTysB := walkTysB st expSigTys
  let mirrorsB := mirrorLabelsB st allTysB expSigTys
  (st.fns.toList.filter fun f => isExported st roots f && (f.sig.1 ++ [f.sig.2]).any (needsConvB st allTysB mirrorsB)).map (·.name)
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

end Leanto.Backend
