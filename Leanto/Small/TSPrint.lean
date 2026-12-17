import Leanto.Small.Translate
import Leanto.Small.ToJSProof
import Leanto.Small.JSOps
/-!
# JavaScript trees to TypeScript text, and modules

The text of each form is trusted to be the JavaScript that Leanto/Small/JS.lean gives the meaning of
(`opText`: that `jop` gives). Types are only for `tsc`: JavaScript ignores them.
-/
namespace Leanto.Small.TS
open Lean Meta Leanto.Small Leanto.Small.ToJS

def paren (want : Nat) (x : String × Nat) : String := if x.2 < want then s!"({x.1})" else x.1
def quote (s : String) : String := (Json.str s).compress

/-- An operation at printed arguments, and how tightly it binds. -/
def opText (o : Op) (as : List (String × Nat)) : String × Nat :=
  let a := as[0]?.getD ("", 9)
  let b := as[1]?.getD ("", 9)
  let inf (s : String) (p : Nat) : String × Nat := (s!"{paren p a} {s} {paren (p + 1) b}", p)
  let call (f : String) : String × Nat := (s!"rt.{f}({", ".intercalate (as.map (·.1))})", 9)
  let w (f : String) (n : Nat) : String × Nat := call s!"{f}{n}"
  match o with
  | .natAdd | .intAdd => inf "+" 5
  | .natMul | .intMul => inf "*" 6
  | .intSub => inf "-" 5
  | .strAppend => inf "+" 5
  | .natLt | .intLt => inf "<" 4
  | .natLe | .intLe => inf "<=" 4
  | .natEq | .intEq | .strEq => inf "===" 3
  | .intOfNat | .charToNat | .uToNat 64 => match o with | .charToNat => (s!"BigInt({a.1})", 9) | _ => a
  | .uToNat _ => (s!"BigInt({a.1})", 9)
  | .natRepr => (s!"{paren 9 a}.toString()", 9)
  | .arrEmpty _ => ("[]", 9)
  | .arrSize => (s!"BigInt({paren 9 a}.length)", 9)
  | .arrGet => (s!"{paren 9 a}[Number({b.1})]!", 9)
  | .arrAppend => (s!"[...{a.1}, ...{b.1}]", 9)
  | .arrSlice => (s!"{paren 9 a}.slice(Number({b.1}), Number({(as[2]?.getD ("", 9)).1}))", 9)
  | .arrPush => (s!"[...{a.1}, {b.1}]", 9)
  | .uOfNat n => w "uOfNat" n | .uAdd n => w "uAdd" n | .uSub n => w "uSub" n | .uMul n => w "uMul" n
  | .uXor n => w "uXor" n | .uShr n => w "uShr" n
  | o => call (opName o)


/-- How tightly: 0 `?:`, 1 `||`, 2 `&&`, 3 `===`, 4 `<`, 5 `+`, 6 `*`, 8 `!`, 9 anything closed. -/
partial def expr (e : JE) : String × Nat :=
  let list (es : List JE) : String := ", ".intercalate (es.map (expr · |>.1))
  let field (f : String) (e : JE) : String := let v := (expr e).1; if f == v then f else s!"{f}: {v}"
  match e with
  | .var x => (x, 9)
  | .big i _ => (s!"{i}n", if i < 0 then 8 else 9)
  | .num n char => (if char && 32 ≤ n && n < 127 then s!"{n} /* '{Char.ofNat n}' */" else toString n, 9)
  | .ncmp o a b =>
    let (s, p) := match o with | .lt => ("<", 4) | .le => ("<=", 4) | .eq => ("===", 3)
    (s!"{paren p (expr a)} {s} {paren (p + 1) (expr b)}", p)
  | .str s => (quote s, 9)
  | .bool b => (toString b, 9)
  | .null => ("null", 9)
  | .obj fs es => if fs.isEmpty then ("{}", 9) else (s!"\{ {", ".intercalate (fs.zipWith field es)} }", 9)
  | .arr es => (s!"[{list es}]", 9)
  | .spread b fs es => (s!"\{ ...{paren 9 (expr b)}{String.join (fs.zipWith (fun f e => ", " ++ field f e) es)} }", 9)
  | .mem e f => (s!"{paren 9 (expr e)}.{f}", 9)
  | .idx e i => (s!"{paren 9 (expr e)}[{i}]", 9)
  | .isNull e => (s!"{paren 4 (expr e)} === null", 3)
  | .eqs e s => (s!"{paren 4 (expr e)} === {quote s}", 3)
  | .not (.isNull e) => (s!"{paren 4 (expr e)} !== null", 3)
  | .not (.eqs e s) => (s!"{paren 4 (expr e)} !== {quote s}", 3)
  | .not (.ncmp .eq a b) | .not (.prim .natEq [a, b]) | .not (.prim .intEq [a, b]) | .not (.prim .strEq [a, b]) =>
    (s!"{paren 3 (expr a)} !== {paren 4 (expr b)}", 3)
  -- of BigInts and whole numbers, `<` and `>=` are each other's opposite
  | .not (.ncmp .lt a b) | .not (.prim .natLt [a, b]) | .not (.prim .intLt [a, b]) => (s!"{paren 4 (expr a)} >= {paren 5 (expr b)}", 4)
  | .not (.ncmp .le a b) | .not (.prim .natLe [a, b]) | .not (.prim .intLe [a, b]) => (s!"{paren 4 (expr a)} > {paren 5 (expr b)}", 4)
  | .not e => (s!"!{paren 8 (expr e)}", 8)
  | .and a b => (s!"{paren 2 (expr a)} && {paren 3 (expr b)}", 2)
  | .or a b => (s!"{paren 1 (expr a)} || {paren 2 (expr b)}", 1)
  | .cond c a b => (s!"{paren 1 (expr c)} ? {paren 0 (expr a)} : {paren 0 (expr b)}", 0)
  | .call f es => (s!"{f}({list es})", 9)
  | .prim o es => opText o (es.map expr)

/-- Without `as const` TypeScript forgets that a pair has two parts, and which tag a value has. -/
partial def needsConst : JE → Bool
  | .arr _ | .str _ => true
  | .obj _ es | .spread _ _ es => es.any needsConst
  | _ => false

/-- An expression that is given a name: the types of its parts are kept as they are written. -/
partial def named (e : JE) : String × Nat :=
  match e with
  | .obj .. | .arr _ | .spread .. => if needsConst e then (s!"{(expr e).1} as const", 4) else expr e
  | .cond c a b => (s!"{paren 1 (expr c)} ? {paren 0 (named a)} : {paren 0 (named b)}", 0)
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
def value (T : Ty → Option String) (t : Option Ty) (e : JE) : String :=
  match t.bind T with
  | some ty => if written e then s!"{paren 4 (expr e)} as {ty}" else (expr e).1
  | none => (named e).1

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
/-- The lines of some statements. `loop`: they are the end of the loop's body, where `continue` says nothing. -/
partial def stmts (T : Ty → Option String) (Γ : List (String × Ty)) (F : List Fact) (last : Bool) : List JS → List String
  | [] => []
  | [s] => stmt T Γ F last s
  | s :: r => stmt T Γ F false s ++ stmts T (match s with | .const x t _ | .decl x t => (x, t) :: Γ | _ => Γ) (forget s F) last r
partial def stmt (T : Ty → Option String) (Γ : List (String × Ty)) (F : List Fact) (last : Bool) (s : JS) : List String :=
  let inner (b : List String) : List String := b.map ("  " ++ ·)
  match s with
  | .const x t e => [s!"const {x} = {value T (some t) e};"]
  | .decl x _ => [s!"let {x};"]
  | .set x e => [s!"{x} = {value T (Γ.lookup x) e};"]
  | .ret e => [s!"return {(expr e).1};"]
  | .cont => if last then [] else ["continue;"]
  | .block b =>
    let names := b.any fun | .const .. | .decl .. => true | _ => false
    if names then ["{"] ++ inner (stmts T Γ F false b) ++ ["}"] else stmts T Γ F false b
  | .ifS (.eqs k n) a b =>
    let key := (expr k).1
    match told F key n with
    | some true => stmt T Γ F last (.block a)
    | some false => stmt T Γ F last (.block b)
    | none =>
      [s!"if ({(expr (.eqs k n)).1}) \{"] ++ inner (stmts T Γ (⟨key, n, true⟩ :: F) false a) ++
        (if b.isEmpty then [] else ["} else {"] ++ inner (stmts T Γ (⟨key, n, false⟩ :: F) false b)) ++ ["}"]
  | .ifS c a b =>
    [s!"if ({(expr c).1}) \{"] ++ inner (stmts T Γ F false a) ++ (if b.isEmpty then [] else ["} else {"] ++ inner (stmts T Γ F false b)) ++ ["}"]
  | .switch k cs d =>
    let end_ (b : List JS) : List String := if leaves b then [] else ["break;"]
    let key := (expr k).1
    let dl := stmts T Γ (cs.map (fun (n, _) => ⟨key, n, false⟩) ++ F) false d
    let cs := cs.filter fun (n, _) => told F key n != some false
    -- cases that do what the default does are the default; cases that do the same are written together
    let cs := (cs.map fun (n, b) => (n, stmts T Γ (⟨key, n, true⟩ :: F) false b, end_ b)).filter (·.2.1 != dl)
    match cs with
    | [] => dl
    | [(n, b, e)] =>
      let c := s!"if ({(expr k).1} === {quote n}) \{"
      if e.isEmpty then [c] ++ inner b ++ ["}"] ++ dl else [c] ++ inner b ++ ["} else {"] ++ inner dl ++ ["}"]
    | _ =>
      let groups := cs.foldl (init := ([] : List (List String × List String × List String))) fun gs (n, b, e) =>
        if gs.any (·.2.1 == b) then gs.map fun g => if g.2.1 == b then (g.1 ++ [n], g.2) else g else gs ++ [([n], b, e)]
      [s!"switch ({(expr k).1}) \{"] ++
      inner (groups.flatMap fun (ns, b, e) =>
        (ns.dropLast.map fun n => s!"case {quote n}:") ++ [s!"case {quote ns.getLast!}: \{"] ++ inner (b ++ e) ++ ["}"]) ++
      inner (["default: {"] ++ inner dl ++ ["}"]) ++ ["}"]
end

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

partial def tsType (t : Expr) : MetaM String := do
  let t ← whnfR (noId t)
  let args := t.getAppArgs
  let paren (s : String) : String := if (s.splitOn " ").length > 1 && !s.startsWith "{" then s!"({s})" else s
  match t.getAppFn.constName? with
  | some ``Nat | some ``Int | some ``UInt64 => return "bigint"
  | some ``UInt8 | some ``UInt16 | some ``UInt32 | some ``Char => return "number"
  | some ``String => return "string"
  | some ``Bool => return "boolean"
  | some ``List => return s!"rt.List<{← tsType args[0]!}>"
  | some ``Array => return s!"readonly {paren (← tsType args[0]!)}[]"
  | some ``Option =>
    if ← nullable args[0]! then return s!"rt.Boxed<{← tsType args[0]!}>" else return s!"{← tsType args[0]!} | null"
  | some ``Prod => return s!"readonly [{← tsType args[0]!}, {← tsType args[1]!}]"
  | some ``Map => return s!"rt.Map<{← tsType args[0]!}, {← tsType args[1]!}>"
  | some ``Set => return s!"rt.Set<{← tsType args[0]!}>"
  | some c =>
    let args ← typeArgs t
    if args.isEmpty then return dataTypeName c
    return s!"{dataTypeName c}<{", ".intercalate (← args.mapM tsType)}>"
  | none =>
    if t.isFVar then return tyVar (← t.fvarId!.getUserName)
    throwError "no TypeScript type for{indentExpr t}"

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

def declType (st : St) (c : Name) : MetaM String := do
  let some (.inductInfo iv) := (← getEnv).find? c | throwError "{c}"
  let some ti := st.types.find? (·.lean.isAppOf c) | return ""
  let params ← forallBoundedTelescope iv.type iv.numParams fun xs _ => do
    (← xs.toList.filterM fun x => return (← inferType x).isSort).mapM fun x => return tyVar (← x.fvarId!.getUserName)
  let n := if params.isEmpty then dataTypeName c else s!"{dataTypeName c}<{", ".intercalate params}>"
  let ctors ← iv.ctors.zip ti.ctors |>.mapM fun (cn, (name, fs)) => do
    forallTelescope (← inferType (← mkConstWithFreshMVarLevels cn)) fun ys _ => do
      let ts ← (← dataOf cn (ys.toList.drop iv.numParams)).mapM fun y => do tsType (← inferType y)
      return (name, (fs.zip ts).map fun ((f, _), t) => s!"readonly {f}: {t}")
  -- the JSON codec internals (Leanto.Small.Json.* are types, not API):
  -- other helpers are already unexported functions, types should be too
  let exp := if (c.toString.splitOn ".").take 3 == ["Leanto", "Small", "Json"] then "" else "export "
  match shapeOf ti with
  | .enum => return s!"{exp}type {n} = {" | ".intercalate (ctors.map (quote ·.1))};\n"
  | .struct => return s!"{exp}interface {n} \{\n" ++ String.join (ctors.head!.2.map (s!"  {·};\n")) ++ "}\n"
  | _ =>
    let cs := ctors.map fun (c, fs) => s!"  | \{ {"; ".intercalate (s!"readonly tag: {quote c}" :: fs)} }"
    return s!"{exp}type {n} =\n{"\n".intercalate cs};\n"

def cfgOf (st : St) : Cfg where
  D := st.types.toList.map fun t =>
    -- an option of a type that has `null` itself is `null` or a box
    let boxed := t.lean.isAppOf ``Option && match t.ctors with
      | [_, (_, [(_, .data l)])] => st.types.any fun t' => t'.label == l && (shapeOf t' matches .opt | .nul)
      | _ => false
    (t.label, ⟨if boxed then .nul else shapeOf t, t.ctors⟩)
  S := st.fns.toList.map fun f => (f.name, f.sig)
  forms := st.forms

deriving instance ToExpr for Shape
deriving instance ToExpr for TyDef

/-- The TypeScript of a translated program. -/
def moduleText (st : St) (roots : List Name) (runtime : String) : MetaM String := do
  let prog : Prog := st.fns.toList.map fun f => (f.name, f.params, f.code)
  let cfg := cfgOf st
  let some js := toJS cfg prog |
    let bad := prog.find? fun (f, ps, e) => (fnJS cfg 200 (prog.map (·.1)) f ps e).isNone
    let badT := cfg.D.filter fun (_, d) => !okShape cfg.D d
    throwError "no JavaScript for {bad.map (·.1)}; types {repr badT}"
  let mut types := #[]
  for f in st.fns do
    let (ts, r) ← lambdaTelescope f.lean fun xs b => return (← xs.mapM inferType, ← inferType b)
    for t in ts.push r do types ← userTypes t types
  -- and those that only a body mentions
  for t in st.types do types ← userTypes t.lean types
  let mut out := ""
  for c in types do
    let d ← declType st c
    unless d.isEmpty do out := out ++ above (starDoc (← docOf c)) ++ d ++ "\n"
  let texts ← st.types.toList.mapM fun t => return (t.label, ← tsType t.lean)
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
  for (f, (_, fn)) in st.fns.toList.zip js do
    for p in fn.params do if prog.any (·.1 == p) then throwError "{f.name}: the parameter {p} has a function's name"
    let sig ← lambdaTelescope f.lean fun xs b => do
      let ps ← (fn.params.zip xs.toList).mapM fun (p, x) => return s!"{p}: {← tsType (← inferType x)}"
      return (", ".intercalate ps, ← tsType (← inferType b))
    let Γ := fn.params.zip ((cfg.S.lookup f.name).map (·.1) |>.getD [])
    let body := stmts several Γ [] fn.loop fn.body
    let body := if fn.loop then ["while (true) {"] ++ body.map ("  " ++ ·) ++ ["}"] else body
    let exp := if st.plain.toList.any fun (l, n) => n == f.name && roots.contains l then "export " else ""
    out := out ++ above (starDoc (← fnDoc st roots f)) ++ s!"{exp}function {f.name}({sig.1}): {sig.2} \{\n{"\n".intercalate (body.map ("  " ++ ·))}\n}\n\n"
  return (if (out.splitOn "rt.").length > 1 then s!"import * as rt from \"{runtime}\";\n\n" else "") ++ out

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
  unless (← getEnv).contains (kb ++ `hasJS) do
    addDecl <| .defnDecl { name := kb ++ `types, levelParams := [], type := mkConst ``Types, value := toExpr cfg.D, hints := .abbrev, safety := .safe }
    addDecl <| .defnDecl { name := kb ++ `sigs, levelParams := [], type := mkConst ``Sigs, value := toExpr cfg.S, hints := .abbrev, safety := .safe }
    addDecl <| .defnDecl { name := kb ++ `cfg, levelParams := [], type := mkConst ``Cfg, value := mkApp3 (mkConst ``Cfg.mk) D S (toExpr cfg.forms), hints := .abbrev, safety := .safe }
    let isSome := mkApp2 (mkConst ``Option.isSome [0]) (mkConst ``JProg) (mkApp2 (mkConst ``toJS) C P)
    let tt := mkConst ``Bool.true
    let refl := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) tt
    let h0 ← IO.monoMsNow
    -- one kernel check per function, each with a cache of its own (toJS_isSome_of)
    let lem := mkApp2 (mkConst ``toJS_isSome_of) C P
    let .forallE _ tD (.forallE _ _ _ _) _ ← whnfD (← inferType lem) | throwError "toJS_isSome_of: unexpected type"
    let fnOK := mkApp2 (mkConst ``fnOK) C (mkApp (mkConst ``fnNames) P)
    let tElem := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``String) (mkApp2 (mkConst ``Prod [0, 0]) (mkApp (mkConst ``List [0]) (mkConst ``String)) (mkConst ``E))
    let some (.defnInfo pv) := (← getEnv).find? (base ++ `prog) | throwError "no {base ++ `prog}"
    let mut elems := #[]
    let mut l := pv.value
    while l.isAppOfArity ``List.cons 3 do
      elems := elems.push (l.appFn!.appArg!, l.appArg!); l := l.appArg!
    unless l.isAppOfArity ``List.nil 1 do throwError "{base ++ `prog} is not a list literal"
    -- chunks of functions: a chunk shares the kernel's cache, which goes when it ends. On billing
    -- (331 functions) the whole program at once peaked at 10 GB; chunks of 40 at 5.7 GB, 10 s slower;
    -- one at a time at 3 GB, but 4× slower (docs/findings.md, 2026-12-17)
    let chunk := 40
    let names := mkApp (mkConst ``fnNames) P
    let allOf (t : Expr) := mkApp3 (mkConst ``allOf) tElem fnOK t
    let tail (i : Nat) : Expr := if h : i < elems.size then mkApp3 (mkConst ``List.cons [0]) tElem elems[i].1 elems[i].2 else l
    withOptions (Elab.async.set · false) do
      addDecl <| .thmDecl { name := kb ++ `shapes, levelParams := [], type := tD, value := refl }
      -- from the last chunk back: allOf of the tail at i, from the chunk at i and allOf of the tail after it
      let mut pf := mkConst ``True.intro
      let starts := (List.range ((elems.size + chunk - 1) / chunk)).map (· * chunk)
      for i in starts.reverse do
        progress s!"{as}: hasJS chunk {i / chunk + 1}/{starts.length} ({elems.size} functions)..."
        let k := min chunk (elems.size - i)
        let okk := mkApp4 (mkConst ``okUpTo) C names (toExpr k) (tail i)
        let n := kb ++ (`chunk).appendIndexAfter i
        addDecl <| .thmDecl { name := n, levelParams := [], type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) okk tt, value := refl }
        pf := mkAppN (mkConst ``allOf_of_okUpTo) #[C, names, toExpr k, tail i, mkConst n, pf]
      addDecl <| .thmDecl { name := kb ++ `hasJS, levelParams := [], type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) isSome tt
                            value := mkApp2 lem (mkConst (kb ++ `shapes)) pf }
    smallLog s!"{as}: the whole program translates (hasJS, {elems.size} functions) in {(← IO.monoMsNow) - h0} ms"
  let mut out := []
  for f in st.fns do
    let some (l, _) := st.plain.toList.find? fun (l, n) => n == f.name && roots.contains l | continue
    let f0 ← IO.monoMsNow
    let (ts, r) := f.sig
    let pf ← withCurrHeartbeats <| lambdaTelescope f.lean fun xs app => do
      let vs ← xs.toList.mapM mkEnc
      let someE (α v : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [0]) α) (mkApp2 (mkConst ``Option.some [0]) α v)
      let hf := someE tArm (qArm f.params (qE f.code))
      let hS := someE tSig (mkApp4 (mkConst ``Prod.mk [0, 0]) (mkApp (mkConst ``List [0]) (mkConst ``Ty)) (mkConst ``Ty) (toExpr ts) (toExpr r))
      let hv := mkAppN (mkConst (base ++ f.name.toName)) xs
      mkLambdaFVars xs (mkAppN (mkConst ``ts_ok) #[mkConst lang, mkConst ok, C, P, mkConst (kb ++ `hasJS), mkStrLit f.name, toExpr f.params, qE f.code, toExpr ts, toExpr r,
        mkL (mkConst ``V) vs, ← mkEnc app, hf, hS, hv])
    let n := l ++ as
    withOptions (Elab.async.set · false) do
      withCurrHeartbeats do addDecl <| .thmDecl { name := n, levelParams := [], type := ← inferType pf, value := pf }
    let axs ← collectAxioms n
    if let some a := axs.find? (![``propext, ``Classical.choice, ``Quot.sound].contains ·) then throwError "{n} depends on {a}"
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
  let text ← moduleText st roots "./rt.ts"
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

end Leanto.Small.TS
