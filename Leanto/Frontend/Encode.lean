import Leanto.Frontend.View
import Leanto.Frontend.State
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
/-! How a type's values are the core's: its `Enc` instance, made when a type is first met, and what printers are told of it. -/
namespace Leanto.Frontend
open Leanto.Core
open Lean Meta Elab Command

def mkEnc (e : Expr) : MetaM Expr := do
  let t := noId (← inferType e)
  mkAppOptM ``Leanto.Core.enc #[some t, none, some e]

/-- Whether a value of type `T` has values of `T` inside of other types' values. -/
def isNested (T : Expr) : MetaM Bool := do
  let some t := T.getAppFn.constName? | return false
  let some (.inductInfo iv) := (← getEnv).find? t | return false
  return (← recTypes T).size > iv.all.length

/-- The name of `T`'s encoding. -/
def encName (T : Expr) : MetaM Name := do
  let n := T.getAppFn.constName! ++ `small ++ `enc
  if T.isConst then return n else return n ++ Name.mkSimple (← tyOf T).key
/-- What constructor `cn` makes of the encodings of its fields. An array is that of the list that it is made of. -/
def conOf (cn : Name) (vs : List Expr) : MetaM Expr := do
  let some (.ctorInfo cv) := (← getEnv).find? cn | unreachable!
  if cn == ``Array.mk then return mkApp (mkConst ``V.ofList) vs[0]!
  return mkApp2 (mkConst ``V.con) (mkRawNatLit cv.cidx) (mkL (mkConst ``V) vs)
/-- `conOf` of equal parts: `a = b` for each of them, by `hs`. -/
def conCongr (cn : Name) (hs : List Expr) : MetaM Expr := do
  let some (.ctorInfo cv) := (← getEnv).find? cn | unreachable!
  let V := mkConst ``V
  let mut l ← mkEqRefl (mkApp (mkConst ``List.nil [0]) V)
  for h in hs.reverse do l ← mkCongr (← mkCongrArg (mkApp (mkConst ``List.cons [0]) V) h) l
  mkCongrArg (mkApp (mkConst ``V.con) (mkRawNatLit cv.cidx)) l

/-- The encoding of a structure or an inductive, at given type arguments, and of those that it is declared together with. By
recursion, where a type has fields of its own. Of a value that has others of its type inside of a list (or another type) this isn't by
definition the list's encoding: a theorem for each constructor says that it is (`conEq`). -/
def encInstance (T : Expr) : MetaM Unit := do
  let .const t us := T.getAppFn | throwError "not a type with constructors{indentExpr T}"
  let some (.inductInfo iv) := (← getEnv).find? t | throwError "not a type with constructors{indentExpr T}"
  if iv.numIndices > 0 then throwError "a type with an index is not supported yet: {t}"
  let types ← recTypes T
  for X in types.extract iv.all.length types.size do
    let some (.recInfo r) := (← getEnv).find? (mkRecName (X.getAppFn.constName?.getD .anonymous)) | throwError "no encoding for{indentExpr X}"
    if r.numMotives != 1 then throwPlain m!"a type made of itself inside of another one that is, too, isn't supported yet:{indentExpr X}"
  let own (y : Expr) : MetaM (Option Nat) := do oneOf? types (← inferType y)
  let some (.recInfo rv) := (← getEnv).find? (mkRecName t) | unreachable!
  -- each constructor's part of the recursion: its fields, and then the encodings of those that recursion goes on with
  let motives ← types.mapM fun X => withLocalDeclD `x X fun x => mkLambdaFVars #[x] (mkConst ``V)
  let ctorsOf (X : Expr) : MetaM (List (Name × Expr)) := do
    let .const c vs := X.getAppFn | throwError "not a type with constructors{indentExpr X}"
    let some (.inductInfo iv) := (← getEnv).find? c | throwError "no encoding for{indentExpr X}"
    iv.ctors.mapM fun cn => return (cn, mkAppN (mkConst cn vs) X.getAppArgs)
  let minors ← types.flatMapM fun X => do
    (← ctorsOf X).toArray.mapM fun (cn, k) => do
      forallTelescope (← inferType k) fun ys _ => do
        let rs ← ys.filterM fun y => return (← own y).isSome
        withLocalDeclsDND (rs.map fun _ => (`e, mkConst ``V)) fun es => do
          let part (y : Expr) : MetaM Expr := match rs.idxOf? y with | some i => pure es[i]! | none => mkEnc y
          mkLambdaFVars (ys ++ es) (← conOf cn (← (← dataOf cn ys.toList).mapM part))
  let recOf (i : Nat) : Expr :=
    let n := match iv.all[i]? with | some a => mkRecName a | none => .str iv.all.head! s!"rec_{i - iv.all.length + 1}"
    mkAppN (mkConst n (1 :: us)) (T.getAppArgs ++ motives ++ minors)
  let _ := rv
  let block := iv.all.length
  for i in [0:block] do
    let X := types[i]!
    let n ← encName X
    addDecl <| .defnDecl { name := n, levelParams := [], type := mkApp (mkConst ``Enc) X
                           value := mkApp2 (mkConst ``Enc.mk) X (← withLocalDeclD `x X fun x => mkLambdaFVars #[x] (mkApp (recOf i) x))
                           hints := .abbrev, safety := .safe }
    setReducibilityStatus n .reducible
    addInstance n .global 1000
/-- That the encodings that a recursion makes are the types' own: for each of `types` after the block's, and then each constructor. -/
def encEqs (ensure : Expr → MetaM Unit) (T : Expr) : MetaM Unit := do
  let t := T.getAppFn.constName!
  let some (.inductInfo iv) := (← getEnv).find? t | unreachable!
  let types ← recTypes T
  let block := iv.all.length
  if types.size == block then return
  let base ← encName types[0]!
  let recAt (i : Nat) (x : Expr) : MetaM Expr := do
    let some f ← unfoldDefinition? (← mkAppOptM ``enc #[some types[0]!, none, some (← mkFreshExprMVar types[0]!)]) | unreachable!
    let r ← withTransparency .instances (whnf f)
    let .const _ ls := r.getAppFn | throwError "no recursion for{indentExpr T}"
    let n := match iv.all[i]? with | some a => mkRecName a | none => .str iv.all.head! s!"rec_{i - block + 1}"
    return mkApp (mkAppN (mkConst n ls) r.getAppArgs.pop) x
  let eqName (i : Nat) : Name := base ++ .mkSimple s!"eq_{i}"
  let own (y : Expr) : MetaM (Option Nat) := do oneOf? types (← inferType y)
  -- `the recursion's = the type's own`, of a field
  let part (self : Option (Nat × Expr)) (y : Expr) : MetaM Expr := do
    match ← own y with
    | none => mkEqRefl (← mkEnc y)
    | some i =>
      if i < block then return ← mkEqRefl (← mkEnc y)
      if let some (j, h) := self then if i == j then return h
      return mkApp (mkConst (eqName i)) y
  let made (cn : Name) (hs : List Expr) : MetaM Expr :=
    if cn == ``Array.mk then mkAppM ``V.ofList_eq #[hs[0]!] else conCongr cn hs
  for i in [block:types.size] do ensure types[i]!
  -- those inside first
  let mut left := (List.range types.size).drop block
  while !left.isEmpty do
    let mut next := []
    let mut err := m!""
    for i in left do
      try
        let X := types[i]!
        let .const c vs := X.getAppFn | unreachable!
        let some (.inductInfo jv) := (← getEnv).find? c | unreachable!
        let some (.recInfo jr) := (← getEnv).find? (mkRecName c) | unreachable!
        unless jr.numMotives == 1 do unreachable!
        let motive ← withLocalDeclD `x X fun x => do mkLambdaFVars #[x] (← mkEq (← recAt i x) (← mkEnc x))
        let minors ← jv.ctors.toArray.mapM fun cn => do
          let k := mkAppN (mkConst cn vs) X.getAppArgs
          forallTelescope (← inferType k) fun ys _ => do
            let rs ← ys.filterM fun y => return (← oneOf? #[X] (← inferType y)).isSome
            withLocalDeclsDND (← rs.mapM fun y => return (`ih, motive.beta #[y])) fun hs => do
              let es ← (← dataOf cn ys.toList).mapM fun y => part ((rs.idxOf? y).map fun k => (i, hs[k]!)) y
              mkLambdaFVars (ys ++ hs) (← made cn es)
        let value ← withLocalDeclD `x X fun x => mkLambdaFVars #[x] (mkAppN (mkConst (mkRecName c) (0 :: vs)) (X.getAppArgs ++ #[motive] ++ minors ++ #[x]))
        let type ← withLocalDeclD `x X fun x => mkForallFVars #[x] (motive.beta #[x])
        Kernel.addThm { name := eqName i, levelParams := [], type, value }
      catch e => next := next ++ [i]; err := e.toMessageData
    if next.length == left.length then throwError err
    left := next
  for X in types.extract 0 block do
    let .const c vs := X.getAppFn | unreachable!
    let some (.inductInfo jv) := (← getEnv).find? c | unreachable!
    let n ← encName X
    for cn in jv.ctors do
      let k := mkAppN (mkConst cn vs) X.getAppArgs
      let (type, value) ← forallTelescope (← inferType k) fun ys _ => do
        let fs ← dataOf cn ys.toList
        return (← mkForallFVars ys (← mkEq (← mkEnc (mkAppN k ys)) (← conOf cn (← fs.mapM mkEnc))), ← mkLambdaFVars ys (← conCongr cn (← fs.mapM (part none))))
      Kernel.addThm { name := n ++ .mkSimple cn.getString!, levelParams := [], type, value }
    -- of a structure, by its fields
    if let [cn] := jv.ctors then
      let some (.ctorInfo cv) := (← getEnv).find? cn | unreachable!
      let (type, value) ← withLocalDeclD `x X fun x => do
        let motive ← withLocalDeclD `x X fun x => do
          mkLambdaFVars #[x] (← mkEq (← mkEnc x) (← conOf cn (← (← dataOf cn (List.range cv.numFields)).mapM fun j => mkEnc (mkProj c j x))))
        let minor := mkAppN (mkConst (n ++ .mkSimple cn.getString!)) #[]
        let value := mkAppN (mkConst (mkCasesOnName c) (0 :: vs)) (X.getAppArgs ++ #[motive, x, minor])
        return (← mkForallFVars #[x] (motive.beta #[x]), ← mkLambdaFVars #[x] value)
      Kernel.addThm { name := n ++ `parts, levelParams := [], type, value }

/-- `enc (k …) = .con i [enc …]`, where that isn't so by definition. -/
def conEq? (e : Expr) : MetaM (Option Expr) := do
  let .const k _ := e.getAppFn | return none
  let some (.ctorInfo cv) := (← getEnv).find? k | return none
  let T ← whnf (← inferType e)
  unless T.getAppFn.isConst do return none
  let n := (← encName T) ++ .mkSimple k.getString!
  unless (← getEnv).contains n do return none
  return some (mkAppN (mkConst n) (e.getAppArgs.extract cv.numParams e.getAppNumArgs))

/-- `enc_instance T`: the encoding of `T`. -/
elab "enc_instance " id:ident : command => liftTermElabM do encInstance (mkConst (← realizeGlobalConstNoOverloadWithInfo id))

/-- The encodings of the types of `t` that have none, inner types first. -/
partial def ensureEnc (t : Expr) : MetaM Unit := do
  let t ← whnf t
  if (← synthInstance? (mkApp (mkConst ``Enc) t)).isSome then return
  let .const c us := t.getAppFn | throwError "no encoding for{indentExpr t}"
  let some (.inductInfo iv) := (← getEnv).find? c | throwError "no encoding for{indentExpr t}"
  -- (`Vector α n`, `Fin n`, a position in a text: no type of the languages depends on a value)
  for x in (collectFVars {} t).fvarIds do
    unless (← whnf (← x.getType)).isSort do
      throwError "the type{indentExpr t}\ndepends on a value, `{mkFVar x}`, which is known only when the code runs: no such type is supported"
  let types ← recTypes t
  for a in ← typeArgs t do ensureEnc a
  if [``List, ``Option, ``Prod, ``Array].contains c then return
  -- (those of its block and those that have one inside: `encInstance`)
  for X in types do
    let .const d vs := X.getAppFn | continue
    let some (.inductInfo jv) := (← getEnv).find? d | continue
    for cn in jv.ctors do
      forallTelescope (← inferType (mkAppN (mkConst cn vs) X.getAppArgs)) fun ys _ => do
        for y in ← dataOf cn ys.toList do
          unless (← oneOf? types (← inferType y)).isSome do ensureEnc (← inferType y)
  let _ := (us, iv)
  encInstance t
  encEqs ensureEnc t

def ensureIfAny (t : Expr) : MetaM Unit := do
  let s ← saveState
  try ensureEnc t catch _ => s.restore

/-- Record `t`, and the types its values are made of. -/
partial def regTy (t : Expr) : M Unit := do
  let t ← whnf t
  if let .forallE _ a b _ := t then
    regTy a; regTy b; return
  let .const c _ := t.getAppFn | return
  if c == ``Array then return ← regTy t.appArg!
  let .data l ← tyOf t | return
  if l == "Bool" then return
  if let some ti := (← get).types.find? (·.label == l) then
    unless ti.lean.getAppFn.constName? == some c do throwError "leanto can't tell the types `{c}` and `{ti.lean.getAppFn}` apart: rename one"
    return
  let some (.inductInfo iv) := (← getEnv).find? c | throwError "not a type with constructors{indentExpr t}"
  ensureEnc t
  modify fun s => { s with types := s.types.push { label := l, lean := t, ctors := [] } }
  let ctors ← iv.ctors.mapM fun cn => do
    let ct ← instantiateForall (← inferType (mkConst cn t.getAppFn.constLevels!)) (t.getAppArgs.extract 0 iv.numParams)
    forallTelescope ct fun ys _ => do
      let mut fs := []
      for y in ← dataOf cn ys.toList do
        let n := clean (← y.fvarId!.getUserName)
        let n := free (fun x => x == `tag || fs.any fun (p : String × Ty) => p.1.toName == x) n
        let yt ← inferType y
        regTy yt
        fs := fs ++ [(n, ← tyOf yt)]
      return (cn.getString!, fs)
  modify fun s => { s with types := s.types.map fun ti => if ti.label == l then { ti with ctors } else ti }
  -- a parameter that no field has a value of: the host's code names that type too, so it is declared (one that can't be is left out)
  for a in ← typeArgs t do
    let s ← get
    try regTy a catch _ => set s

def label (t : Expr) : M String := do
  regTy t
  match ← tyOf t with
  | .data l => return l
  | .arr _ => throwError "a `match` on the constructor of an array (`⟨xs⟩`) isn't supported: match on `a.toList`, or read it with `a.size` and `a[i]!`, `a[i]?` or `a.getD`"
  | _ => throwError "here the code would take apart a value of a type that the languages have as their own, as a function of Lean's that leanto has no rule for does:{indentExpr t}\nuse another function of Lean's, or write your own"


end Leanto.Frontend
