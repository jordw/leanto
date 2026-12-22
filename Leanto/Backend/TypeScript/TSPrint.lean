import Leanto.Backend.TypeScript.TSCheck
import Leanto.Frontend.Translate
import Leanto.Verification.ToJSProof
import Leanto.Verification.JSOps
/-!
# JavaScript trees to TypeScript text, and modules

A function's body becomes a tree of TypeScript's syntax (`expr`, `stmts`), which TSSyntax.lean writes as text and reads
back: a gen fails if the text doesn't read as that tree. That the tree is the JavaScript that Leanto/Verification/JS.lean
gives the meaning of (`opX`: that `jop` gives) is trusted. Types are only for `tsc`: JavaScript ignores them.
-/
namespace Leanto.Backend.TypeScript
open Lean Meta Leanto.Frontend Leanto.Verification Leanto.Core Leanto.Verification.ToJS

/-- `rt.f`, or a function's own name. -/
def path (f : String) : X := match f.splitOn "." with | x :: fs => fs.foldl .mem (.id x) | [] => .id f

/-- An operation at its arguments. -/
def opX (o : Op) (as : List X) : X :=
  let a := as[0]?.getD (.id "")
  let b := as[1]?.getD (.id "")
  let global (f : String) (a : X) : X := .call (.id f) [a]
  let w (f : String) (n : Nat) : X := .call (.mem (.id "rt") s!"{f}{n}") as
  match o with
  | .natAdd | .intAdd | .strAppend => .bin "+" a b
  | .natMul | .intMul => .bin "*" a b
  | .intSub => .bin "-" a b
  | .natLt | .intLt => .bin "<" a b
  | .natLe | .intLe => .bin "<=" a b
  | .natEq | .intEq | .strEq => .bin "===" a b
  | .intOfNat | .uToNat 64 => a
  | .charToNat | .uToNat _ => global "BigInt" a
  | .natRepr => .call (.mem a "toString") []
  | .arrEmpty _ => .arr []
  | .arrSize => global "BigInt" (.mem a "length")
  | .arrGet => .bang (.idx a (global "Number" b))
  | .arrAppend => .arr [.dots a, .dots b]
  | .arrSlice => .call (.mem a "slice") [global "Number" b, global "Number" (as[2]?.getD (.id ""))]
  | .arrPush => .arr [.dots a, b]
  | .uOfNat n => w "uOfNat" n | .uAdd n => w "uAdd" n | .uSub n => w "uSub" n | .uMul n => w "uMul" n
  | .uXor n => w "uXor" n | .uShr n => w "uShr" n
  | o => .call (.mem (.id "rt") (opName o)) as

partial def expr (e : JE) : X :=
  match e with
  | .var x => .id x
  | .big i _ => if i < 0 then .neg (.big i.natAbs) else .big i.natAbs
  | .num n char => .num n char
  | .ncmp o a b => .bin (match o with | .lt => "<" | .le => "<=" | .eq => "===") (expr a) (expr b)
  | .str s => .str s
  | .bool b => .bool b
  | .null => .null
  | .obj fs es => .obj (fs.zipWith (fun f e => (some f, expr e)) es)
  | .arr es => .arr (es.map expr)
  | .spread b fs es => .obj ((none, expr b) :: fs.zipWith (fun f e => (some f, expr e)) es)
  | .mem e f => .mem (expr e) f
  | .idx e i => .idx (expr e) (.num i false)
  | .isNull e => .bin "===" (expr e) .null
  | .eqs e s => .bin "===" (expr e) (.str s)
  | .not (.isNull e) => .bin "!==" (expr e) .null
  | .not (.eqs e s) => .bin "!==" (expr e) (.str s)
  | .not (.ncmp .eq a b) | .not (.prim .natEq [a, b]) | .not (.prim .intEq [a, b]) | .not (.prim .strEq [a, b]) => .bin "!==" (expr a) (expr b)
  -- of BigInts and whole numbers, `<` and `>=` are each other's opposite
  | .not (.ncmp .lt a b) | .not (.prim .natLt [a, b]) | .not (.prim .intLt [a, b]) => .bin ">=" (expr a) (expr b)
  | .not (.ncmp .le a b) | .not (.prim .natLe [a, b]) | .not (.prim .intLe [a, b]) => .bin ">" (expr a) (expr b)
  | .not e => .not (expr e)
  | .and a b => .bin "&&" (expr a) (expr b)
  | .or a b => .bin "||" (expr a) (expr b)
  | .cond c a b => .cond (expr c) (expr a) (expr b)
  | .call f es => .call (path f) (es.map expr)
  | .host f es => .call (expr f) (es.map expr)
  | .prim o es => opX o (es.map expr)

/-- Without `as const` TypeScript forgets that a pair has two parts, and which tag a value has. -/
partial def needsConst : JE → Bool
  | .arr _ | .str _ => true
  | .obj _ es | .spread _ _ es => es.any needsConst
  | _ => false

/-- An expression that is given a name: the types of its parts are kept as they are written. -/
partial def named (e : JE) : X :=
  match e with
  | .obj .. | .arr _ | .spread .. => if needsConst e then .as (expr e) "const" else expr e
  | .cond c a b => .cond (expr c) (named a) (named b)
  | e => expr e

/-- `b` always returns, or goes round the loop. -/
partial def leaves (b : List JS) : Bool :=
  match b.getLast? with
  | some (.ret _) | some .cont => true
  | some (.ifS _ a []) => leaves a && false
  | some (.ifS _ a b) => leaves a && leaves b
  | some (.switch _ cs d) => cs.all (fun c => leaves c.2) && leaves d
  | some (.block b) => leaves b
  | _ => false

/-- What `e` says of its value's constructor is less than its type does: TypeScript would take it for the whole type. -/
partial def written : JE → Bool
  | .null | .arr _ | .str _ | .obj .. | .spread .. => true
  | .cond _ a b => written a || written b
  | _ => false
/-- `e`, given a name. `T`: the text of a type that has several constructors somewhere, if it does. -/
def value (T : Ty → Option String) (t : Option Ty) (e : JE) : X :=
  match t.bind T with
  | some ty => if written e then .as (expr e) ty else expr e
  | none => named e

/-- What the code before has found: `key`, a constructor's name, is `name`, or isn't. TypeScript knows it too, and refuses to
test it again. -/
structure Fact where
  key : String
  name : String
  is : Bool
def told (F : List Fact) (key n : String) : Option Bool :=
  F.findSome? fun f => if f.key != key then none else if f.name == n then some f.is else if f.is then some false else none
/-- The variables that a statement gives a value. -/
partial def sets : JS → List String
  | .set x _ | .const x _ _ | .decl x _ => [x]
  | .block b => b.flatMap sets
  | .ifS _ a b => (a ++ b).flatMap sets
  | .switch _ cs d => (cs.flatMap (·.2) ++ d).flatMap sets
  | _ => []
def forget (s : JS) (F : List Fact) : List Fact :=
  let xs := sets s
  F.filter fun f => !xs.any fun x => f.key == x || f.key.startsWith (x ++ ".") || f.key.startsWith (x ++ "[")

mutual
/-- Some statements, as they are written. `last`: they are the end of the loop's body, where `continue` says nothing. -/
partial def stmts (T : Ty → Option String) (Γ : List (String × Ty)) (F : List Fact) (last : Bool) : List JS → List S
  | [] => []
  | [s] => stmtS T Γ F last s
  | s :: r => stmtS T Γ F false s ++ stmts T (match s with | .const x t _ | .decl x t => (x, t) :: Γ | _ => Γ) (forget s F) last r
partial def stmtS (T : Ty → Option String) (Γ : List (String × Ty)) (F : List Fact) (last : Bool) (s : JS) : List S :=
  let orElse (F : List Fact) (b : List JS) : Option (List S) := if b.isEmpty then none else some (stmts T Γ F false b)
  match s with
  | .const x t e => [.const x (value T (some t) e)]
  | .decl x _ => [.decl x]
  | .set x e => [.set x (value T (Γ.lookup x) e)]
  | .ret e => [.ret (expr e)]
  | .cont => if last then [] else [.cont]
  | .block b =>
    let names := b.any fun | .const .. | .decl .. => true | _ => false
    if names then [.block (stmts T Γ F false b)] else stmts T Γ F false b
  | .ifS (.eqs k n) a b =>
    let key := (expr k).text.1
    match told F key n with
    | some true => stmtS T Γ F last (.block a)
    | some false => stmtS T Γ F last (.block b)
    | none => [.ifS (expr (.eqs k n)) (stmts T Γ (⟨key, n, true⟩ :: F) false a) (orElse (⟨key, n, false⟩ :: F) b)]
  | .ifS c a b => [.ifS (expr c) (stmts T Γ F false a) (orElse F b)]
  | .switch k cs d =>
    let key := (expr k).text.1
    let dl := stmts T Γ (cs.map (fun (n, _) => ⟨key, n, false⟩) ++ F) false d
    let cs := cs.filter fun (n, _) => told F key n != some false
    -- cases that do what the default does are the default; cases that do the same are written together
    let cs := (cs.map fun (n, b) => (n, stmts T Γ (⟨key, n, true⟩ :: F) false b, leaves b)).filter (·.2.1 != dl)
    match cs with
    | [] => dl
    | [(n, b, out)] =>
      let c := X.bin "===" (expr k) (.str n)
      if out then .ifS c b none :: dl else [.ifS c b (some dl)]
    | _ =>
      let groups := cs.foldl (init := ([] : List (List String × List S))) fun gs (n, b, out) =>
        let b := if out then b else b ++ [.brk]
        if gs.any (·.2 == b) then gs.map fun g => if g.2 == b then (g.1 ++ [n], b) else g else gs ++ [([n], b)]
      [.switch (expr k) groups dl]
end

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
partial def userTypes (t : Expr) (seen : Array Name) : MetaM (Array Name) := do
  let t ← whnfR (noId t)
  let mut seen := seen
  for a in ← typeArgs t do seen ← userTypes a seen
  let some c := t.getAppFn.constName? | return seen
  if c.getRoot ∈ [`Nat, `Int, `String, `Bool, `List, `Array, `Option, `Prod, `Char, `UInt8, `UInt16, `UInt32, `UInt64] ||
    c == ``Map || c == ``Set || seen.contains c then return seen
  let some (.inductInfo iv) := (← getEnv).find? c | return seen
  for cn in iv.ctors do
    seen ← forallTelescope (← inferType (← mkConstWithFreshMVarLevels cn)) fun ys _ => do
      let mut s := seen
      for y in ys do
        let yt ← inferType y
        unless yt.isAppOf c || (← isProp yt) do s ← userTypes yt s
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
  -- the JSON codec internals (Leanto.Core.Json.* are types, not API):
  -- other helpers are already unexported functions, types should be too
  let isJson := (c.toString.splitOn ".").take 3 == ["Leanto", "Core", "Json"]
  let exp := if isJson then "" else "export "
  match shapeOf ti with
  | .enum => return s!"{exp}type {n} = {" | ".intercalate (ctors.map (quote ·.1))};\n"
  | .struct => return s!"{exp}interface {n} \{\n" ++ String.join (ctors.head!.2.map (s!"  {·};\n")) ++ "}\n"
  | _ =>
    let cs := ctors.map fun (c, fs) => s!"  | \{ {"; ".intercalate (s!"readonly tag: {quote c}" :: fs)} }"
    return s!"{exp}type {n} =\n{"\n".intercalate cs};\n"

def cfgOf (st : St) (wrapped : List String := []) : Cfg where
  D := st.types.toList.map fun t =>
    -- an option of a type that has `null` itself is `null` or a box
    let boxed := t.lean.isAppOf ``Option && match t.ctors with
      | [_, (_, [(_, .data l)])] => st.types.any fun t' => t'.label == l && (shapeOf t' matches .opt | .nul)
      | _ => false
    (t.label, ⟨if boxed then .nul else shapeOf t, t.ctors⟩)
  S := st.fns.toList.map fun f => ((if wrapped.contains f.name then f.name ++ "Core" else f.name), f.sig)
  forms := st.forms

deriving instance ToExpr for Shape
deriving instance ToExpr for TyDef


/-! ## Host-shaped boundaries (fallback route for 0.8)

Exported functions whose signatures mention `List` (directly or through
a record) get host signatures: lists are arrays, records are mirrored
with host field types. The core function keeps the core types under a
`<Name>Core` type / `<name>Core` function, and a printed wrapper
converts. The conversions are printed runtime code, not part of the
proved core (see "What is trusted" in the guide). -/


/-- Rename calls to wrapped ("Core") functions in generated bodies:
core bodies call the core function, never the boundary wrapper. -/
partial def renameCallsJE (renames : List (String × String)) : JE → JE
  | .call f es => .call ((renames.lookup f).getD f) (es.map (renameCallsJE renames))
  | .obj fs es => .obj fs (es.map (renameCallsJE renames))
  | .arr es => .arr (es.map (renameCallsJE renames))
  | .spread e fs es => .spread (renameCallsJE renames e) fs (es.map (renameCallsJE renames))
  | .mem e f => .mem (renameCallsJE renames e) f
  | .idx e i => .idx (renameCallsJE renames e) i
  | .isNull e => .isNull (renameCallsJE renames e)
  | .eqs e s => .eqs (renameCallsJE renames e) s
  | .not e => .not (renameCallsJE renames e)
  | .and a b => .and (renameCallsJE renames a) (renameCallsJE renames b)
  | .or a b => .or (renameCallsJE renames a) (renameCallsJE renames b)
  | .cond c a b => .cond (renameCallsJE renames c) (renameCallsJE renames a) (renameCallsJE renames b)
  | .prim o es => .prim o (es.map (renameCallsJE renames))
  | .host f es => .host (renameCallsJE renames f) (es.map (renameCallsJE renames))
  | .ncmp o a b => .ncmp o (renameCallsJE renames a) (renameCallsJE renames b)
  | e => e

/-- The runtime function that checks what a host function returned, for each result type that can go wrong. -/
def hostCheckB : Ty → Option String
  | .nat => some "rt.hostNat" | .int => some "rt.hostInt" | .str => some "rt.hostStr" | .char => some "rt.hostChar"
  | .u w => some s!"rt.hostU{w}" | .data "Bool" => some "rt.hostBool" | _ => none

/-- Every call of a host function in `e`, wrapped in the check of its result: `cbs` are the parameters that hold one. -/
partial def checkHostsJE (cbs : List (String × Ty)) : JE → JE
  | .host f es =>
    let call := JE.host (checkHostsJE cbs f) (es.map (checkHostsJE cbs))
    match f with
    | .var x => match (cbs.lookup x).bind (hostCheckB ·.uncurry.2) with
      | some c => .call c [call]
      | none => call
    | _ => call
  | .call f es => .call f (es.map (checkHostsJE cbs))
  | .obj fs es => .obj fs (es.map (checkHostsJE cbs))
  | .arr es => .arr (es.map (checkHostsJE cbs))
  | .spread e fs es => .spread (checkHostsJE cbs e) fs (es.map (checkHostsJE cbs))
  | .mem e f => .mem (checkHostsJE cbs e) f
  | .idx e i => .idx (checkHostsJE cbs e) i
  | .isNull e => .isNull (checkHostsJE cbs e)
  | .eqs e s => .eqs (checkHostsJE cbs e) s
  | .not e => .not (checkHostsJE cbs e)
  | .and a b => .and (checkHostsJE cbs a) (checkHostsJE cbs b)
  | .or a b => .or (checkHostsJE cbs a) (checkHostsJE cbs b)
  | .cond c a b => .cond (checkHostsJE cbs c) (checkHostsJE cbs a) (checkHostsJE cbs b)
  | .prim o es => .prim o (es.map (checkHostsJE cbs))
  | .ncmp o a b => .ncmp o (checkHostsJE cbs a) (checkHostsJE cbs b)
  | e => e

partial def checkHostsJS (cbs : List (String × Ty)) : JS → JS
  | .const x t e => .const x t (checkHostsJE cbs e)
  | .set x e => .set x (checkHostsJE cbs e)
  | .ret e => .ret (checkHostsJE cbs e)
  | .block b => .block (b.map (checkHostsJS cbs))
  | .ifS c a b => .ifS (checkHostsJE cbs c) (a.map (checkHostsJS cbs)) (b.map (checkHostsJS cbs))
  | .switch k cs d => .switch (checkHostsJE cbs k) (cs.map fun (s, b) => (s, b.map (checkHostsJS cbs))) (d.map (checkHostsJS cbs))
  | s => s

partial def renameCallsJS (renames : List (String × String)) : JS → JS
  | .const x t e => .const x t (renameCallsJE renames e)
  | .set x e => .set x (renameCallsJE renames e)
  | .ret e => .ret (renameCallsJE renames e)
  | .block b => .block (b.map (renameCallsJS renames))
  | .ifS c a b => .ifS (renameCallsJE renames c) (a.map (renameCallsJS renames)) (b.map (renameCallsJS renames))
  | .switch k cs d => .switch (renameCallsJE renames k) (cs.map fun (s, b) => (s, b.map (renameCallsJS renames))) (d.map (renameCallsJS renames))
  | s => s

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

def elemTyB (st : St) (all : List Ty) (l : String) (i : Nat) : Ty :=
  match labelArgsB l with
  | args =>
    match (args[i]?).bind fun k => all.find? (·.key == k) with
    | some t => t
    | none => ((subTysB st (.data l))[i]?).getD .nat

def nullableTyB (t : Ty) : Bool :=
  match t with
  | .data l => ["Option", "List", "Map"].contains (headOfB l)
  | _ => false

partial def mentionsListB (st : St) (_all : List Ty) (mirrors : List String) (t : Ty) : Bool :=
  let rec go (seen : List String) (t : Ty) : Bool :=
    match t with
    | .arr α => go seen α
    | .data l =>
      if headOfB l == "List" || mirrors.contains l then true
      else
        let ftys := ((tyInfoOfB st l).map fun ti => ti.ctors.flatMap fun (_, fs) => fs.map (·.2)).getD []
        ftys.any fun ft => !(seen.contains l) && go (l :: seen) ft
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
  let reach := (walkTysB st sigs).filterMap fun t => match t with
    | .data l => if (headOfB l ∈ ["List", "Option", "Pair", "Map", "Set", "Bool"]) || (l.splitOn "<").length > 1 then none else some l
    | _ => none
  let rec fix (fuel : Nat) (mirrors : List String) : List String :=
    if fuel == 0 then mirrors
    else
      let add := reach.filter fun l =>
        if mirrors.contains l then false
        else
          let ftys := ((tyInfoOfB st l).map fun ti => ti.ctors.flatMap fun (_, fs) => fs.map (·.2)).getD []
          ftys.any (mentionsListB st all mirrors)
      if add.isEmpty then mirrors else fix (fuel - 1) (mirrors ++ add)
  fix (reach.length + 1) []

partial def coreTyStrB (st : St) (all : List Ty) (mirrors : List String) (t : Ty) : String :=
  let paren (s : String) : String := if (s.splitOn " ").length > 1 && !s.startsWith "{" then s!"({s})" else s
  match t with
  | .nat | .int | .u 64 => "bigint"
  | .u _ | .char => "number"
  | .str => "string"
  | .arr α => s!"readonly {paren (coreTyStrB st all mirrors α)}[]"
  | .fn .. =>
    let (as, r) := t.uncurry
    s!"({", ".intercalate (as.zipIdx.map fun (a, i) => s!"a{i}: {coreTyStrB st all mirrors a}")}) => {coreTyStrB st all mirrors r}"
  | .data l =>
    if headOfB l == "List" then s!"rt.List<{coreTyStrB st all mirrors (elemTyB st all l 0)}>"
    else if headOfB l == "Option" then
      let α := elemTyB st all l 0
      if nullableTyB α then s!"rt.Boxed<{coreTyStrB st all mirrors α}>" else s!"{coreTyStrB st all mirrors α} | null"
    else if headOfB l == "Pair" then
      s!"readonly [{coreTyStrB st all mirrors (elemTyB st all l 0)}, {coreTyStrB st all mirrors (elemTyB st all l 1)}]"
    else if headOfB l == "Map" then
      s!"rt.Map<{coreTyStrB st all mirrors (elemTyB st all l 0)}, {coreTyStrB st all mirrors (elemTyB st all l 1)}>"
    else if headOfB l == "Set" then s!"rt.Set<{coreTyStrB st all mirrors (elemTyB st all l 0)}>"
    else if headOfB l == "Except" then
      s!"Except<{coreTyStrB st all mirrors (elemTyB st all l 0)}, {coreTyStrB st all mirrors (elemTyB st all l 1)}>"
    else if headOfB l == "Bool" then "boolean"
    else
      let nm := shortOfB l ++ (if mirrors.contains l || mirrors.contains ((l.splitOn "<").headD l) then "Core" else "")
      match labelArgsB l with
      | [] => nm
      | args => s!"{nm}<{", ".intercalate (args.zipIdx.map fun (_, i) => coreTyStrB st all mirrors (elemTyB st all l i))}>"

partial def hostTyStrB (st : St) (all : List Ty) (mirrors : List String) (t : Ty) : String :=
  let paren (s : String) : String := if (s.splitOn " ").length > 1 && !s.startsWith "{" then s!"({s})" else s
  match t with
  | .arr α => s!"readonly {paren (hostTyStrB st all mirrors α)}[]"
  | .data l =>
    if headOfB l == "List" then s!"readonly {paren (hostTyStrB st all mirrors (elemTyB st all l 0))}[]"
    else if headOfB l == "Option" then
      let α := elemTyB st all l 0
      if (match α with | .data k => ["Option", "Map"].contains (headOfB k) | _ => false) then
        s!"rt.Boxed<{hostTyStrB st all mirrors α}>"
      else s!"{hostTyStrB st all mirrors α} | null"
    else if headOfB l == "Pair" then
      s!"readonly [{hostTyStrB st all mirrors (elemTyB st all l 0)}, {hostTyStrB st all mirrors (elemTyB st all l 1)}]"
    else if headOfB l == "Except" then
      s!"Except<{hostTyStrB st all mirrors (elemTyB st all l 0)}, {hostTyStrB st all mirrors (elemTyB st all l 1)}>"
    else
      match labelArgsB l with
      | [] => if mirrors.contains l then shortOfB l else coreTyStrB st all mirrors t
      | args => s!"{shortOfB l}<{", ".intercalate (args.zipIdx.map fun (_, i) => hostTyStrB st all mirrors (elemTyB st all l i))}>" 
  | _ => coreTyStrB st all mirrors t

def convKeyB (t : Ty) : String :=
  "__" ++ String.ofList (t.key.toList.map fun c => if c.isAlpha || c.isDigit then c else '_')

partial def toCoreEB (st : St) (all : List Ty) (mirrors : List String) (t : Ty) (v : String) : String :=
  match t with
  | .arr α => if needsConvB st all mirrors α then s!"{v}.map((a) => {toCoreEB st all mirrors α "a"})" else v
  | .data l =>
    if headOfB l == "List" then
      let α := elemTyB st all l 0
      s!"rt.listOfArray({v}, (a) => {toCoreEB st all mirrors α "a"})"
    else if headOfB l == "Option" then
      let α := elemTyB st all l 0
      if nullableTyB α then s!"({v} === null ? null : \{ val: {toCoreEB st all mirrors α v} })"
      else s!"({v} === null ? null : {toCoreEB st all mirrors α v})"
    else if headOfB l == "Pair" then
      s!"[{toCoreEB st all mirrors (elemTyB st all l 0) (v ++ "[0]")}, {toCoreEB st all mirrors (elemTyB st all l 1) (v ++ "[1]")}]"
    else if headOfB l == "Except" then
      s!"({v}.tag === \"ok\" ? \{ tag: \"ok\", a: {toCoreEB st all mirrors (elemTyB st all l 1) (v ++ ".a")} } : \{ tag: \"error\", a: {toCoreEB st all mirrors (elemTyB st all l 0) (v ++ ".a")} })"
    else if mirrors.contains l then s!"__{shortOfB l}FromHost({v})"
    else if needsConvB st all mirrors t then
      match tyInfoOfB st l with
      | some ti => if shapeOf ti matches .struct | .union then s!"__toCore{convKeyB t}({v})" else v
      | none => v
    else v
  | _ => v

partial def toHostEB (st : St) (all : List Ty) (mirrors : List String) (t : Ty) (v : String) : String :=
  match t with
  | .arr α => if needsConvB st all mirrors α then s!"{v}.map((a) => {toHostEB st all mirrors α "a"})" else v
  | .data l =>
    if headOfB l == "List" then
      let α := elemTyB st all l 0
      s!"rt.arrayOfList({v}, (a) => {toHostEB st all mirrors α "a"})"
    else if headOfB l == "Option" then
      let α := elemTyB st all l 0
      if nullableTyB α then s!"({v} === null ? null : {toHostEB st all mirrors α (v ++ ".val")})"
      else s!"({v} === null ? null : {toHostEB st all mirrors α v})"
    else if headOfB l == "Pair" then
      s!"[{toHostEB st all mirrors (elemTyB st all l 0) (v ++ "[0]")}, {toHostEB st all mirrors (elemTyB st all l 1) (v ++ "[1]")}]"
    else if headOfB l == "Except" then
      s!"({v}.tag === \"ok\" ? \{ tag: \"ok\", a: {toHostEB st all mirrors (elemTyB st all l 1) (v ++ ".a")} } : \{ tag: \"error\", a: {toHostEB st all mirrors (elemTyB st all l 0) (v ++ ".a")} })"
    else if mirrors.contains l then s!"__{shortOfB l}ToHost({v})"
    else if needsConvB st all mirrors t then
      match tyInfoOfB st l with
      | some ti => if shapeOf ti matches .struct | .union then s!"__toHost{convKeyB t}({v})" else v
      | none => v
    else v
  | _ => v

def convOneB (st : St) (all : List Ty) (mirrors : List String) (t : Ty) : List (String × String) :=
  let k := convKeyB t
  let core1 := s!"function __toCore{k}(v: {hostTyStrB st all mirrors t}): {coreTyStrB st all mirrors t} \{ return {toCoreEB st all mirrors t "v"}; }\n"
  let host1 := s!"function __toHost{k}(v: {coreTyStrB st all mirrors t}): {hostTyStrB st all mirrors t} \{ return {toHostEB st all mirrors t "v"}; }\n"
  match t with
  | .data l =>
    match tyInfoOfB st l with
    | some ti =>
      if !(mirrors.contains l) && (shapeOf ti matches .struct | .union) then
        match shapeOf ti with
        | .struct =>
          let fs := ti.ctors.head!.2
          let fh := ", ".intercalate (fs.map fun (f, ft) => s!"{f}: {toCoreEB st all mirrors ft (s!"v.{f}")}")
          let fc := ", ".intercalate (fs.map fun (f, ft) => s!"{f}: {toHostEB st all mirrors ft (s!"v.{f}")}")
          [(s!"__toCore{k}", s!"function __toCore{k}(v: {hostTyStrB st all mirrors t}): {coreTyStrB st all mirrors t} \{ return \{ {fh} }; }\n"),
           (s!"__toHost{k}", s!"function __toHost{k}(v: {coreTyStrB st all mirrors t}): {hostTyStrB st all mirrors t} \{ return \{ {fc} }; }\n")]
        | .union =>
          let fh := "\n".intercalate (ti.ctors.map fun (cn, fs) =>
            s!"    case {quote cn}: return \{ tag: {quote cn}{if fs.isEmpty then "" else ", " ++ ", ".intercalate (fs.map fun (f, ft) => s!"{f}: {toCoreEB st all mirrors ft (s!"v.{f}")}")} };")
          let fc := "\n".intercalate (ti.ctors.map fun (cn, fs) =>
            s!"    case {quote cn}: return \{ tag: {quote cn}{if fs.isEmpty then "" else ", " ++ ", ".intercalate (fs.map fun (f, ft) => s!"{f}: {toHostEB st all mirrors ft (s!"v.{f}")}")} };")
          [(s!"__toCore{k}", s!"function __toCore{k}(v: {hostTyStrB st all mirrors t}): {coreTyStrB st all mirrors t} \{\n  switch (v.tag) \{\n{fh}\n    default: throw new Error(\"bad tag\");\n  }\n}\n"),
           (s!"__toHost{k}", s!"function __toHost{k}(v: {coreTyStrB st all mirrors t}): {hostTyStrB st all mirrors t} \{\n  switch (v.tag) \{\n{fc}\n    default: throw new Error(\"bad tag\");\n  }\n}\n")]
        | _ => [(s!"__toCore{k}", core1), (s!"__toHost{k}", host1)]
      else [(s!"__toCore{k}", core1), (s!"__toHost{k}", host1)]
    | none => [(s!"__toCore{k}", core1), (s!"__toHost{k}", host1)]
  | _ => [(s!"__toCore{k}", core1), (s!"__toHost{k}", host1)]

def convDeclsB (st : St) (all : List Ty) (mirrors : List String) (boundary : List Ty) : List (String × String) :=
  let needs := (walkTysB st boundary).filter fun t =>
    needsConvB st all mirrors t &&
    !(match t with | .data l => mirrors.contains l | _ => false)
  (needs.foldl (fun (seen, out) t =>
    let es := convOneB st all mirrors t
    let fresh := es.filter (fun e => !seen.contains e.1)
    (fresh.map (·.1) ++ seen, out ++ fresh)) ([], [])).2

def mirrorConvDeclB (st : St) (all : List Ty) (mirrors : List String) (l : String) : List (String × String) :=
  match tyInfoOfB st l with
  | none => []
  | some ti =>
    let nm := shortOfB l
    match shapeOf ti with
    | .struct =>
      let fs := ti.ctors.head!.2
      let fh := ", ".intercalate (fs.map fun (f, ft) => s!"{f}: {toCoreEB st all mirrors ft (s!"v.{f}")}")
      let fc := ", ".intercalate (fs.map fun (f, ft) => s!"{f}: {toHostEB st all mirrors ft (s!"v.{f}")}")
      [(s!"__{nm}FromHost", s!"function __{nm}FromHost(v: {nm}): {nm}Core \{ return \{ {fh} }; }\n"),
       (s!"__{nm}ToHost", s!"function __{nm}ToHost(v: {nm}Core): {nm} \{ return \{ {fc} }; }\n")]
    | .union =>
      let fh := "\n".intercalate (ti.ctors.map fun (cn, fs) =>
        s!"    case {quote cn}: return \{ tag: {quote cn}{if fs.isEmpty then "" else ", " ++ ", ".intercalate (fs.map fun (f, ft) => s!"{f}: {toCoreEB st all mirrors ft (s!"v.{f}")}")} };")
      let fc := "\n".intercalate (ti.ctors.map fun (cn, fs) =>
        s!"    case {quote cn}: return \{ tag: {quote cn}{if fs.isEmpty then "" else ", " ++ ", ".intercalate (fs.map fun (f, ft) => s!"{f}: {toHostEB st all mirrors ft (s!"v.{f}")}")} };")
      [(s!"__{nm}FromHost", s!"function __{nm}FromHost(v: {nm}): {nm}Core \{\n  switch (v.tag) \{\n{fh}\n    default: throw new Error(\"bad tag\");\n  }\n}\n"),
       (s!"__{nm}ToHost", s!"function __{nm}ToHost(v: {nm}Core): {nm} \{\n  switch (v.tag) \{\n{fc}\n    default: throw new Error(\"bad tag\");\n  }\n}\n")]
    | _ => []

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

def mirrorConvDeclsB (st : St) (all : List Ty) (mirrors : List String) : List (String × String) :=
  mirrors.flatMap (mirrorConvDeclB st all mirrors)

def mirrorDeclB (st : St) (all : List Ty) (mirrors : List String) (ti : TyInfo) : String :=
  let nm := shortOfB ti.label
  match shapeOf ti with
  | .struct =>
    s!"export interface {nm} \{\n" ++ String.join (ti.ctors.head!.2.map fun (f, ft) => s!"  readonly {f}: {hostTyStrB st all mirrors ft};\n") ++ "}\n"
  | .union =>
    let cs := ti.ctors.map fun (cn, fs) => s!"  | \{ tag: {quote cn}{if fs.isEmpty then "" else "; " ++ "; ".intercalate (fs.map fun (f, ft) => s!"readonly {f}: {hostTyStrB st all mirrors ft}")} }"
    s!"export type {nm} =\n{"\n".intercalate cs};\n"
  | _ => ""

/-- The TypeScript of a translated program, and each exported function's public name (here
the core name itself: the wrapper, when there is one, is printed under it). `Gen`'s schema
uses the same list. `look` sees each function's text. -/
def moduleText (st : St) (roots : List Name) (runtime : String) (look : Check.Look := Check.insist "TypeScript" Check.check) : MetaM (String × List (String × String × List String)) := do
  -- host-shaped boundaries: which records mirror, which exported
  -- functions get wrappers (see the boundary section above)
  let isExp (f : Fn) : Bool := st.plain.toList.any fun (l, n) => n == f.name && roots.contains l
  let expSigTys : List Ty := st.fns.toList.filter isExp |>.flatMap fun f => f.sig.1 ++ [f.sig.2]
  let allTysB := walkTysB st expSigTys
  let mirrorsB0 := mirrorLabelsB st allTysB expSigTys
  let mirrorsB := mirrorsB0 ++ (mirrorBaseConstsB st allTysB mirrorsB0 (untwinnedSigTys st isExp)).map (·.toString)
  let mirrorNamesB : List Name := mirrorsB.filterMap fun l =>
    ((tyInfoOfB st l).bind fun ti => ti.lean.getAppFn.constName?) <|>
    ((st.types.find? fun ti => ti.lean.getAppFn.constName?.map (·.toString) == some l).bind fun ti => ti.lean.getAppFn.constName?)
  -- a type with a host twin prints as `<Name>Core`, its twin under its name
  let mirrorNamesB := mirrorNamesB ++ st.twinTypes.filter (!mirrorNamesB.contains ·)
  let wrappedB : List String := (st.fns.toList.filter fun f =>
    isExp f && (f.sig.1 ++ [f.sig.2]).any (needsConvB st allTysB mirrorsB)).map (·.name)
  let coreRenamesB : List (String × String) := wrappedB.foldl (fun acc w =>
    let taken := acc.map (·.2) ++ (st.fns.toList.map (·.name)).filter (· != w)
    let go (cand : String) : String := (List.range 10).foldl (fun c _ => if taken.contains c then c ++ "Core" else c) cand
    acc ++ [(w, go (w ++ "Core"))]) []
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
  let convEntriesB := convDeclsB st allTysB mirrorsB (untwinnedSigTys st isExp) ++ mirrorConvDeclsB st allTysB (untwinnedMirrors st mirrorsB)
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
  let world : Check.World := {
    types := ("Bool", ⟨.bool, .bool, "Bool", "", boolDef.ctors⟩) :: cfg.D.map fun (l, d) => (l, ⟨.user, d.shape, l, "", d.ctors⟩)
    sigs := cfg.S, field := id
    typed := fun s => (texts.find? fun (_, t) => t.replace " " "" == s).map fun (l, _) => .data l
    fns := st.fns.toList.map fun f => (f.name, if wrappedB.contains f.name then coreNameOf f.name else f.name) }
  for (f, (_, fn)) in (st.fns.toList.zip js).filter (fun (f, _) => !st.omitFns.contains f.name) do
    for p in fn.params do if prog.any (·.1 == p) then throwError "{f.name}: the parameter {p} has a function's name"
    let sig ← lambdaTelescope f.lean fun xs b => do
      let ps ← (fn.params.zip xs.toList).mapM fun (p, x) => return s!"{p}: {← tsType (← inferType x) mirrorNamesB}"
      let ph ← (fn.params.zip xs.toList).mapM fun (p, x) => return s!"{p}: {← tsHostType (← inferType x) mirrorNamesB}"
      return (", ".intercalate ps, ← tsType (← inferType b) mirrorNamesB, ", ".intercalate ph, ← tsHostType (← inferType b) mirrorNamesB)
    let ⟨psC, retC, psH, retH⟩ := sig
    let Γ := fn.params.zip ((cfg.S.lookup f.name).map (·.1) |>.getD [])
    let body := stmts several Γ [] fn.loop (fn.body.map (fun s => checkHostsJS Γ (renameCallsJS coreRenamesB s)))
    let body := (if fn.loop then [S.loop body] else body).map S.clear
    let exp := if isExp f then "export " else ""
    if wrappedB.contains f.name then
      let text ← ofExcept (funcText s!"{exp}function {coreNameOf f.name}({psC}): {retC}" ⟨coreNameOf f.name, fn.params, body⟩)
      look world f.name fn text
      out := out ++ above (starDoc (← fnDoc st roots f)) ++ text ++ "\n\n"
      let toCoreName (ty : Ty) : String := match ty with
        | .data l => if mirrorsB.contains l then s!"__{shortOfB l}FromHost" else s!"__toCore{convKeyB ty}"
        | _ => s!"__toCore{convKeyB ty}"
      let toHostName (ty : Ty) : String := match ty with
        | .data l => if mirrorsB.contains l then s!"__{shortOfB l}ToHost" else s!"__toHost{convKeyB ty}"
        | _ => s!"__toHost{convKeyB ty}"
      let wargs := (fn.params.zip f.sig.1).map fun (p, ty) =>
        if needsConvB st allTysB mirrorsB ty then s!"{toCoreName ty}({p})" else p
      let call := s!"{coreNameOf f.name}({", ".intercalate wargs})"
      let ret := if needsConvB st allTysB mirrorsB f.sig.2 then s!"{toHostName f.sig.2}({call})" else call
      -- with a host twin (proved, over arrays), the wrapper is a call of it
      let ret := match st.twins.lookup f.name with
        | some tw => s!"{tw}({", ".intercalate fn.params})"
        | none => ret
      out := out ++ s!"{exp}function {f.name}({psH}): {retH} \{ return {ret}; }\n\n"
    else
      let text ← ofExcept (funcText s!"{exp}function {f.name}({psC}): {retC}" ⟨f.name, fn.params, body⟩)
      look world f.name fn text
      out := out ++ above (starDoc (← fnDoc st roots f)) ++ text ++ "\n\n"
  -- prune converters nothing references (tsc's noUnusedLocals rejects them)
  let used0B := (convEntriesB.map (·.1)).filter fun n => (out.splitOn (n ++ "(")).length > 1
  let usedB := (List.range (convEntriesB.length + 1)).foldl (fun used _ =>
    let keptText := "\n".intercalate ((convEntriesB.filter (fun e => used.contains e.1)).map (·.2))
    used ++ (convEntriesB.map (·.1)).filter fun n => !used.contains n && (keptText.splitOn (n ++ "(")).length > 1) used0B
  out := out ++ "".intercalate ((convEntriesB.filter (fun e => usedB.contains e.1)).map (·.2))
  return ((if (out.splitOn "rt.").length > 1 then s!"import * as rt from \"{runtime}\";\n\n" else "") ++ out,
    (st.fns.toList.filter isExp).map fun f => (f.name, f.name, List.replicate f.sig.1.length "value"))

/-! ## The theorem of each exported function, from Lean to TypeScript -/

def qTy (t : Ty) : Expr := toExpr t

/-- For each root `f`: on arguments that hold `f`'s arguments, its code in the language `lang` returns `f`'s
value. `ok` proves the language's operations; `as` ends the theorem's name. The configuration, and
that the whole program translates (`hasJS`, which the kernel works out), are declared under
`base ++ key`, once: languages with one configuration share them. -/
def proveLang (lang ok as : Name) (cfg : Cfg) (base : Name) (st : St) (roots : List Name) (key : Name := .anonymous) : MetaM (List Name) := do
  let kb := base ++ key
  let D := mkConst (kb ++ `types); let S := mkConst (kb ++ `sigs); let P := mkConst (base ++ `prog)
  let tSig := mkApp2 (mkConst ``Prod [0, 0]) (mkApp (mkConst ``List [0]) (mkConst ``Ty)) (mkConst ``Ty)
  let C := mkConst (kb ++ `cfg)
  let tyNames := Name.num (kb ++ `types) 0
  unless (← getEnv).contains (kb ++ `hasJS) do
    addDecl <| .defnDecl { name := kb ++ `types, levelParams := [], type := mkConst ``Types, value := toExpr cfg.D, hints := .abbrev, safety := .safe }
    addDecl <| .defnDecl { name := kb ++ `sigs, levelParams := [], type := mkConst ``Sigs, value := toExpr cfg.S, hints := .abbrev, safety := .safe }
    addDecl <| .defnDecl { name := kb ++ `cfg, levelParams := [], type := mkConst ``Cfg, value := mkApp5 (mkConst ``Cfg.mk) D S (toExpr cfg.forms) (toExpr cfg.sigT) (toExpr cfg.tyT), hints := .abbrev, safety := .safe }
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
  let seen ← IO.mkRef ({} : NameHashSet)
  let mut out := []
  for f in st.fns, i in [0:st.fns.size] do
    let some (l, _) := st.plain.toList.find? fun (l, n) => n == f.name && roots.contains l | continue
    let f0 ← IO.monoMsNow
    let (ts, r) := f.sig
    let pf ← withCurrHeartbeats <| lambdaTelescope f.lean fun xs app => do
      let hf := mkConst (foundName base i)
      let hS := rflOf (mkApp (mkConst ``Option [0]) tSig) <| mkApp2 (mkConst ``Option.some [0]) tSig (mkApp4 (mkConst ``Prod.mk [0, 0]) (mkApp (mkConst ``List [0]) (mkConst ``Ty)) (mkConst ``Ty) (toExpr ts) (toExpr r))
      let tJExt := mkForall `k .default (mkConst ``Nat) (mkForall `τ .default (mkConst ``Ty) (mkForall `ws .default (mkApp (mkConst ``List [0]) (mkConst ``J)) (mkApp (mkConst ``Option [0]) (mkConst ``J))))
      let noJ := mkLambda `k .default (mkConst ``Nat) (mkLambda `τ .default (mkConst ``Ty) (mkLambda `ws .default (mkApp (mkConst ``List [0]) (mkConst ``J)) (mkApp (mkConst ``Option.none [0]) (mkConst ``J))))
      let noO := mkApp (mkConst ``Oracle.mk) (mkLambda `k .default (mkConst ``Nat) (mkLambda `vs .default (mkApp (mkConst ``List [0]) (mkConst ``V)) (mkApp (mkConst ``Option.none [0]) (mkConst ``V))))
      let thm := mkConst (base ++ f.name.toName)
      -- the oracle is a parameter of the theorem, as are the host functions' numbers and that the oracle agrees with them
      let hasCb ← xs.anyM isCb
      let ea ← mkEnc app
      let finish (o jh hh : Expr) (vs hv : Expr) : Expr :=
        mkAppN (mkConst ``ts_ok) #[mkConst lang, jh, mkApp (mkConst ok) jh, C, P, o, mkConst (tyNames.str "ok"), hh, mkConst (kb ++ `hasJS), mkStrLit f.name, toExpr f.params, qE f.code, toExpr ts, toExpr r,
          vs, ea, hf, hS, hv]
      if !hasCb then
        let vs := mkL (mkConst ``V) (← xs.toList.mapM mkEnc)
        let jh := mkApp2 (mkConst ``JHost.mk) (mkLambda `k .default (mkConst ``Nat) (mkConst ``Ty.nat)) noJ
        let hh := mkAppN (mkConst ``HostOK.none) #[mkConst lang, jh, D]
        return ← mkLambdaFVars xs (finish noO jh hh vs (mkAppN thm (#[noO] ++ xs)))
      withLocalDeclD `o (mkConst ``Oracle) fun o => do
      let c : PCtx := { o, P, fns := #[], thms := {} }
      withCbs c xs fun c extra => do
      withLocalDeclD `jty (mkForall `k .default (mkConst ``Nat) (mkConst ``Ty)) fun jty => do
      withLocalDeclD `jext tJExt fun jext => do
      let jh := mkApp2 (mkConst ``JHost.mk) jty jext
      withLocalDeclD `hh (mkAppN (mkConst ``HostOK) #[mkConst lang, jh, o, D]) fun hh => do
        let vs := mkL (mkConst ``V) (← xs.toList.mapM (encC c))
        mkLambdaFVars (#[o] ++ xs ++ extra ++ #[jty, jext, hh]) (finish o jh hh vs (mkAppN thm (#[o] ++ xs ++ extra)))
    let n := l ++ as
    withOptions (Elab.async.set · false) do
      withCurrHeartbeats do Kernel.addThm { name := n, levelParams := [], type := ← inferType pf, value := pf }
    if let some a ← Kernel.badAxiom seen n then throwError "{n} depends on {a}"
    smallLog s!"{as}: {f.name} in {(← IO.monoMsNow) - f0} ms"
    out := out ++ [n]
  return out

initialize registerTraceClass `small.time
/-- Off: code without `c ? a : b` and `{ ...e, f: v }`, as for a target that has neither. -/
register_option small.forms : Bool := { defValue := true }

open Elab Command in
/-- `#small_ts "file.ts" f g`: prove `f`, `g` and what they call, Lean to TypeScript, and write the TypeScript. -/
elab "#small_ts " file:str ids:ident+ : command => liftTermElabM <| (withTheReader Core.Context ({ · with maxHeartbeats := 2000000 * 1000 }) : TermElabM Unit → TermElabM Unit) do
  let roots ← ids.toList.mapM fun i => realizeGlobalConstNoOverloadWithInfo i.raw
  let t0 ← IO.monoMsNow
  let st ← translateAll roots (small.forms.get (← getOptions))
  let t1 ← IO.monoMsNow
  let base := roots.head! ++ `module
  let (text, _) ← moduleText st roots "./rt.ts"
  let t2 ← IO.monoMsNow
  proveAll base st false
  let t3 ← IO.monoMsNow
  let thms ← proveLang ``jsLang ``jsOK `typescript (cfgOf st) base st roots
  let t4 ← IO.monoMsNow
  trace[small.time] "translate {t1 - t0} ms, TypeScript {t2 - t1} ms, prove {t3 - t2} ms, prove TypeScript {t4 - t3} ms"
  let path : System.FilePath := file.getString
  if let some d := path.parent then IO.FS.createDirAll d
  IO.FS.writeFile path text
  logInfo m!"proved from Lean to TypeScript, {st.fns.size} functions: {thms}\n{← inferType (mkConst thms.head!)}"

end Leanto.Backend.TypeScript
