import Leanto.Backend.Ruby.RbPrint
import Leanto.Backend.Python.PyChecks
import Leanto.Backend.Python.PyFile
import Leanto.Backend.Python.PySyntax
import Leanto.Backend.Check.World
import Leanto.Backend.Links
/-!
# The Python file of a module

What an expression or a statement becomes is decided in PyTree.lean, and what a check asks in PyChecks.lean, which the proofs are about; here
is the file around them (`PyFile`, PySyntax.lean), which gen has compared with the same trees (PyText.lean).

* `null` is `None`; a list that is not empty is the pair `(head, tail)`; an object of fields is an
  instance of a class with those fields;
* an object with a `tag` (`Shape.union`) is an instance of its constructor's class, and a test of the
  tag is a test of the class; a constructor's name (`Shape.enum`) is a string;
* `{ ...e, f: v }` calls the class with every field;
* what other code passes in is checked: an object's fields when it is made, and a public function's
  arguments; a value that holds one of Lean's passes as it is.

A function has one scope: each of its variables has a name of its own.
-/
namespace Leanto.Backend.Python
open Lean Meta Leanto.Frontend Leanto.Verification Leanto.Core Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind freeName)
open Leanto.Backend.Ruby (snake constant called)
open Check.Code (X S Fun mapX mapS)

/-! ## Names -/

/-- Names that generated code uses, and words that are Python's in some places. -/
def reserved : List String := keywords.filter (!["True", "False", "None"].contains ·) ++ ["match", "case", "type", "self", "cls"] ++
  ["rt", "int", "str", "bool", "tuple", "len", "isinstance", "Literal", "annotations"]
def typeName (s : String) : String := let s := constant s; if reserved.contains s || ["True", "False", "None", "Final", "Any"].contains s then s ++ "_" else s
def safe (s : String) : String := let s := snake s; if reserved.contains s then s ++ "_" else s
/-- The class of constructor `k` of a type that has several. -/
def classOf (d : Data) (k : String) : String := d.base ++ constant k
def rtTy (n : String) (as : List PyTy) : PyTy := .name ("rt." ++ n) as

/-- The Python of a type. `args`: what the types are of, by their labels. -/
partial def typeOf (types : List (String × Data)) (args : List (String × List PyTy)) (t : Ty) : PyTy :=
  let go := typeOf types args
  match t with
  | .nat | .int | .char | .u _ => .simple "int" | .str => .simple "str"
  | .arr t => .many (go t)
  | t@(.fn ..) => let (as, r) := t.uncurry; .fn (as.map go) (go r)
  | .data l => if l == "Bool" then .simple "bool" else
    let of_ := (args.lookup l).getD []
    match types.lookup l with
    | none => .simple "object"
    | some d => match d.kind, d.shape, d.ctors with
      | .list, _, [_, (_, (_, t) :: _)] => rtTy "List" [go t]
      | _, .opt, [_, (_, [(_, t)])] => (go t).orNone
      | .opt, .nul, [_, (_, [(_, t)])] => (rtTy "Some" [go t]).orNone
      | _, .pair, [(_, fs)] => .name "tuple" (fs.map (go ·.2))
      | .map, _, _ => rtTy "Map" of_
      | _, _, _ => .name d.base of_

/-! ## What a type checker is told of variables

The tree that the proofs are about says no variable's type: that some are declared with one is all that the file has besides. -/

/-- What a variable is called for: one that is a part of another (PyParts.lean), its field. -/
def wanted (x : String) : String := match x.splitOn ":" with
  | [_] => snake x
  | k :: _ => match (k.splitOn ".").getLast? with | some f => if (f.toList.head?.map Char.isDigit).getD true then "part" else safe f | none => "part"
  | [] => "part"
def localsOf := Dyn.Layout.localsOf Tree.how wanted

/-- The last part of a name. -/
def last (x : String) : String := ((x.splitOn ".").getLast?).getD x
/-- `t` is a type of ours at types of ours, which can be enumerations. -/
def ofOurs (t : PyTy) : Bool := t.kids.any (PyTy.has fun | .name n _ => !n.startsWith "rt." && (last n).front.isUpper | _ => false)
/-- A type checker would not see that a variable with this value is to be a `t`. -/
partial def vague (t : PyTy) : X → Bool
  | .id "None" | .tup (_ :: _) => true
  | .str _ => t != .simple "str"
  -- (mypy asks for the type of `() if q else ()`)
  | .cond _ (.tup []) (.tup []) => true
  | .cond _ a b => vague t a || vague t b
  -- (pyright takes a tuple made of one of our enumerations' values to be of any strings)
  | .call (.id "rt.array") _ => !["int", "str", "bool"].any fun n => t == .many (.simple n)
  -- (of a class at one of our enumerations, pyright makes one at any strings)
  | .call (.id c) _ => (last c).front.isUpper && (!(t matches .name ..) || (match t with | .name n _ => n != c | _ => true) || ofOurs t)
  | _ => false

/-- What a type checker is to be told of the variables' types: a type in a `decl` whose first value doesn't say it, and none of the others. One name can
be that of variables of several types, in branches of their own (`all`), and a type checker takes the first value's for it: it is of any of them,
then. (On a line of its own: mypy doesn't look at which of them a first value is.) A name is declared once. -/
partial def annotated (all : List (String × List PyTy)) : List S → StateM (List String) (List S)
  | [] => return []
  | s :: rest => do
    let several (x : String) : Option String := let ts := (all.lookup x).getD []; if ts.length > 1 then some (PyTy.union ts).text else none
    let old (x : String) : StateM (List String) Bool := modifyGet fun seen => (seen.contains x, x :: seen)
    let value (x : String) (t : Option PyTy) (e : X) : StateM (List String) (List S) := do
      if ← old x then return [.set x e]
      match several x with
        | none => return [match t with | some t => if vague t e then .decl x t.text (some e) else .set x e | none => .set x e]
        | some t => return [.decl x t none, .set x e]
    let now ← match s with
      | .decl x t none => do
        if ← old x then pure [] else pure [.decl x ((several x).getD t) none]
      | .decl x t (some e) => value x (((all.lookup x).getD []).find? (·.text == t)) e
      | .set x e => value x none e
      | .loop b => return .loop (← annotated all b) :: (← annotated all rest)
      | .ifS q a b => return .ifS q (← annotated all a) (← annotated all b) :: (← annotated all rest)
      | s => pure [s]
    return now ++ (← annotated all rest)

/-! ## Types -/

/-- What a box holds. -/
def boxOf (t : PyTy) : PyTy := rtTy "Some" [t]
/-- A user's type, as the file calls it: with `core`, that which the functions have among themselves. -/
def userName (L : Links) (c : Name) (core : Bool) : String := L.named c (typeName c.getString! ++ if core then "Core" else "")

partial def pyType (L : Links) (t : Expr) (mirrors : List Name := []) : MetaM PyTy := do
  let t ← whnfR (noId t)
  let sub := pyType L (mirrors := mirrors)
  if t.isForall then
    return ← forallTelescope t fun xs b => do return .fn (← xs.toList.mapM fun x => do sub (← inferType x)) (← sub b)
  let args := t.getAppArgs
  match t.getAppFn.constName? with
  | some ``Nat | some ``Int | some ``UInt64 | some ``UInt8 | some ``UInt16 | some ``UInt32 | some ``Char => return .simple "int"
  | some ``String => return .simple "str"
  | some ``Bool => return .simple "bool"
  | some ``List => return rtTy "List" [← sub args[0]!]
  | some ``Array => return .many (← sub args[0]!)
  | some ``Option => if ← nullable args[0]! then return (boxOf (← sub args[0]!)).orNone else return (← TypeParams.contentOf .blank .simple sub boxOf args[0]!).orNone
  | some ``Prod => return .name "tuple" [← sub args[0]!, ← sub args[1]!]
  | some ``Map => return rtTy "Map" [← sub args[0]!, ← sub args[1]!]
  | some ``Set => return rtTy "Set" [← sub args[0]!]
  | some c => return .name (userName L c (mirrors.contains c)) (← TypeParams.argsOf .blank .simple sub boxOf t)
  | none =>
    if let .fvar x := t then return .simple (← TypeParams.name .blank x)
    throwError "no Python type for{indentExpr t}"

/-- What is known of a type, and the types that it is of. -/
def dataOf (L : Links) (t : TyInfo) (s : Shape) (mirrors : List Name := []) : MetaM (Data × List PyTy) := do
  let e ← whnfR (noId t.lean)
  let targs ← if e.isAppOf ``Map || e.isAppOf ``Set then (e.getAppArgs.toList.take (if e.isAppOf ``Map then 2 else 1)).mapM (pyType L · mirrors)
    else TypeParams.argsOf .blank .simple (pyType L · mirrors) boxOf e
  let (base, kind) : String × Kind := match e.getAppFn.constName? with
    | some ``List => ("", .list) | some ``Map => ("rt.Node", .map) | some ``Set => ("rt.Set", .set)
    | some ``Option => ("rt.Some", .opt) | some ``Prod => ("", .pair)
    | some c => (userName L c (mirrors.contains c), .user) | none => ("?", .user)
  return ({ kind, shape := s, base, args := ", ".intercalate (targs.map PyTy.text), ctors := t.ctors }, targs)

/-! ## Checks -/

/-- What a `t` is, in words, as `Tree.bad` asks it. -/
partial def whatIs (types : List (String × Data)) (I : Data → List String) (deep : Bool) (t : Ty) : String :=
  -- (a type of another file goes by its own name)
  let shown (d : Data) : String := if d.base.startsWith "rt." then d.base else last d.base
  let fields (d : Data) (fs : List (String × Ty)) : List String := (fs.filter ((I d).contains ·.1)).map fun (f, t) => s!"{safe f}: {whatIs types I true t}"
  match t with
  | .fn .. => "a function"
  | .arr t => if !deep then "a tuple" else if t == .nat then "a tuple of ints, not negative" else
    let simple : Option Data := match t with | .data l => (types.lookup l).filter fun d => d.kind == .user && d.shape == .struct && d.made.isEmpty | _ => none
    match simple with | some d => s!"a tuple of {shown d}" | none => s!"a tuple of: {whatIs types Data.made true t}"
  | .data l =>
    if l == "Bool" then Tree.whatOne t else
    match types.lookup l with
    | none => l
    | some d => match d.kind, d.shape, d.ctors with
      | .list, _, [_, (_, (_, t) :: _)] => if deep then s!"a list of: {whatIs types Data.made true t}" else "a list"
      | _, .opt, [_, (_, [(_, t)])] => s!"{whatIs types I deep t}, or None"
      | .map, _, [_, (_, fs)] =>
        let of (f : String) := ((fs.lookup f).map (whatIs types Data.made true)).getD ""
        if deep then s!"a map, each key {of "key"}; each value {of "val"}" else s!"{d.base}, or None"
      | _, .nul, [_, (_, [(f, t)])] => s!"{d.base}, or None; {safe f}: {whatIs types I deep t}"
      | _, .pair, [(_, fs)] => s!"a tuple of: {"; ".intercalate (fs.map (whatIs types I deep ·.2))}"
      | _, .enum, cs => s!"one of {", ".intercalate (cs.map (·.1))}"
      | _, shape, cs => "; ".intercalate ((if shape == .union then Leanto.withArticle (shown d) else shown d) :: if deep then cs.flatMap (fields d ·.2) else [])
  | t => Tree.whatOne t

/-- The names of classes that a check is given: `Tree.bad` has them as strings. -/
def classes : X → X := mapX fun | .call (.id "rt.bad_types") [x, .str c] => .call (.id "rt.bad_types") [x, .id c] | e => e
/-- If `q`, `x` isn't `what` it should be. -/
def refuse (place : String) (x q : X) (what : String) : S :=
  .ifS (classes q) [.run (.call (.id "raise") [Tree.rt "refused" [.str place, .str what, x]])] []

/-- The Python declaration of a user's type, and the names it declares. `W`: the file's types; `data`: the same, for the words. -/
def declType (L : Links) (st : St) (W : Dyn.W) (data : List (String × Data)) (deep : Bool) (c : Name) (mirrors : List Name := []) : MetaM (List PyItem × List String) := do
  let some (.inductInfo iv) := (← getEnv).find? c | throwError "{c}"
  let some ti := st.types.find? (·.lean.isAppOf c) | return ([], [])
  let params ← TypeParams.params .blank c iv
  let n := userName L c (mirrors.contains c)
  -- a type with parameters is written once: a field is checked if every use of the type asks the same, here and in the files that import it
  let all := st.types.toList.filter (·.lean.isAppOf c)
  let usesSay ← Dyn.Tree.usesSay c
  let checked (k i : Nat) (f : String) (ty : PyTy) : Option (X × String) :=
    if usesSay k i then none else
    let self : X := .mem (.id "self") f
    let ask (x : X) (t : Ty) := Tree.bad W Data.made 100 false deep x t
    let cs := all.map fun t => do
      let (_, fs) ← t.ctors[k]?; let (_, t) ← fs[i]?
      -- a field of one of the type's parameters is what the uses say it is
      let one : Ty := match t with
        | .data l => match data.lookup l with | some { shape := .opt, ctors := [_, (_, [(_, u)])], .. } => u | _ => t
        | t => t
      -- a check that looks into a value whose type has a parameter in it is not one that a type checker can follow
      let mentions := ty.has fun | .name n _ => params.contains n | _ => false
      let looks := mentions && (ask self t).any (X.has fun | .mem e _ | .idx e _ | .call (.id "len") [e] => e == self | _ => false)
      let param := params.any fun p => ty == .simple p || ty == (PyTy.simple p).orNone
      return (← ask (if looks || param && (one matches .nat | .u _ | .char) then Tree.rt "untyped" [self] else self) t, whatIs data Data.made deep t)
    match cs with | a :: r => if r.all (· == a) then a else none | [] => none
  let body (doc : List String) (k : Nat) (n : String) (cn : Name) : MetaM PyItem := do
    forallTelescope (← inferType (← mkConstWithFreshMVarLevels cn)) fun ys _ => do
      let ts ← (← Leanto.Frontend.dataOf cn (ys.toList.drop iv.numParams)).mapM fun y => do pyType L (← inferType y) mirrors
      let fs := (((ti.ctors[k]?.map (·.2)).getD []).map (·.1)).map safe
      distinct n fs
      let cs := (fs.zip ts).zipIdx.filterMap fun ((f, ty), i) => (checked k i f ty).map fun (q, w) => refuse s!"{n}.{f}" (.mem (.id "self") f) q w
      return .record doc n params (fs.zip ts) cs
  let doc ← docOf c
  match shapeOf ti with
  | .enum => return ([.alias doc n [] (.lits (ti.ctors.map (·.1)))], [n])
  | .struct => return ([← body doc 0 n iv.ctors.head!], [n])
  | _ =>
    let cs := ti.ctors.map fun (k, _) => n ++ constant k
    let ds ← (iv.ctors.zip cs).zipIdx.mapM fun ((cn, k), i) => body (if i == 0 then doc else []) i k cn
    return (ds ++ [.alias [] n params (.union (cs.map (.name · (params.map .simple))))], n :: cs)

/-! ## Host-shaped boundaries (see Backend/Boundary.lean) -/

partial def pyHostType (L : Links) (t : Expr) (mirrors : List Name) : MetaM PyTy := do
  let t ← whnfR (noId t)
  let sub := pyHostType L (mirrors := mirrors)
  if t.isForall then
    return ← forallTelescope t fun xs b => do return .fn (← xs.toList.mapM fun x => do sub (← inferType x)) (← sub b)
  let args := t.getAppArgs
  match t.getAppFn.constName? with
  | some ``List | some ``Array => return .many (← sub args[0]!)
  | some ``Option => return (← TypeParams.contentOf .blank .simple sub id args[0]!).orNone
  | some ``Prod => return .name "tuple" [← sub args[0]!, ← sub args[1]!]
  | some c =>
    if [``Nat, ``Int, ``UInt64, ``UInt8, ``UInt16, ``UInt32, ``Char, ``String, ``Bool, ``Map, ``Set].contains c then return ← pyType L t mirrors
    let targs ← TypeParams.argsOf .blank .simple sub boxOf t TypeParams.hostNull
    return .name (userName L c false) (if mirrors.contains c && c != ``Except then [] else targs)
  | none => pyType L t mirrors

/-- The module's file, and each exported function's public name with how each parameter is passed. `look` sees each function,
without the checks of what other code passes in. -/
def moduleText (st : St) (roots : List Name) (rt : String := ".") (look : Check.World → String → JFn → PyItem → MetaM Unit := fun _ _ _ _ => pure ()) (L : Links := {}) :
    MetaM (PyFile × List (String × String × List String)) := do
  -- Except is not mirrored: its generic classes hold host values as well as core ones
  let plan ← plan st roots (cfgOf st) (generic := (· != ``Except))
  let allTysB := plan.tys; let mirrorNamesB := plan.mirrorNames; let wrappedB := plan.wrapped; let cfg := plan.cfg; let js := plan.js
  for c in plan.bases do
    let uses := (allTysB.filterMap fun t => match t with
      | .data l => if (l.splitOn "<").headD l == c.toString then some l else none
      | _ => none).eraseDups
    if uses.length > 1 then
      throwError "{c}: exported functions use it at {uses.length} types ({", ".intercalate uses}); Python's host records are written for one"
  let types ← usedTypes st
  let known ← st.types.toList.zip cfg.D |>.mapM fun (t, (l, d)) => return (l, ← dataOf L t d.shape mirrorNamesB)
  let args := known.map fun (l, _, as) => (l, as)
  let (_, data, deep) ← Dyn.Tree.lookInside st (known.map fun (l, d, _) => (l, d))
  let types' := ("Bool", ({ kind := .bool, shape := .bool, base := "bool", args := "", ctors := boolDef.ctors } : Data)) :: data
  let typesT := Dyn.Tree.optional types'
  let W : Dyn.W := ⟨.of typesT, safe, constant, id, .of [], .of cfg.S⟩
  let ds ← types.toList.mapM fun c => declType L st W types' (deep c) c mirrorNamesB
  let typeNames := ds.flatMap (·.2)
  -- (those of a type that the host has as its twin: none of the public functions takes or gives one)
  let coreNames := (types.toList.zip ds).flatMap fun (c, _, ns) => if mirrorNamesB.contains c then ns else []
  distinctTypes (types.toList.zip (ds.map (·.2)))
  let isRoot := isRoot st roots
  let aliases := L.imports.map (·.1)
  let words := reserved ++ aliases
  let mut fns : List (String × String) := []
  for f in st.fns.toList.filter isRoot ++ st.fns.toList.filter (!isRoot ·) do
    let base := if wrappedB.contains f.name then "_" ++ snake f.name ++ "_core" else if isRoot f then safe f.name else "_" ++ snake f.name
    fns := fns ++ [(f.name, (L.fns.lookup f.name).getD (freeName (words ++ typeNames ++ fns.map (·.2)) base))]
  let calls := js.flatMap fun (_, fn) => fn.body.flatMap called
  let pubPlain := (st.fns.toList.filter fun f => isRoot f && !wrappedB.contains f.name).map fun f => (f.name, (fns.lookup f.name).get!)
  let pubB := (st.fns.toList.filter fun f => wrappedB.contains f.name).foldl (fun acc f =>
    acc ++ [(f.name, freeName (words ++ typeNames ++ fns.map (·.2) ++ acc.map (·.2) ++ pubPlain.map (·.2)) (safe f.name))]) []
  let pub := pubPlain ++ pubB
  let shared := pubPlain.filter fun (f, _) => calls.contains f
  fns := fns.map fun (f, n) => if (shared.lookup f).isSome then (f, freeName (words ++ fns.map (·.2)) ("_" ++ n ++ "_unchecked")) else (f, n)
  let world : Check.World := { types := types', sigs := cfg.S, fns, field := safe, used := aliases }
  let cx : Dyn.Tree.Cx := { types := .of typesT, sigs := .of cfg.S, fns := .of fns, field := safe, variant := constant, word := fun x => x, free := fun _ x => x }
  let used := words ++ (fns ++ pub).map (·.2)
  let ofTy := typeOf types' args
  let how : Dyn.Tree.How := { Tree.how with declares := true, typed := some fun t => (ofTy t).text }
  let mut out : List PyItem := ds.flatMap (·.1)
  let mut notes : List PyTy := []
  for (f, (_, fn)) in (st.fns.toList.zip js).filter (fun (f, _) => !st.omitFns.contains f.name) do
    let some (ts, r) := cfg.S.lookup f.name | throwError f.name
    -- the public signature: with a host twin, the twin's (its types print under the public names)
    let sigOf (lean : Expr) (ty : Expr → MetaM PyTy) : MetaM (List PyTy × PyTy) :=
      lambdaTelescope lean fun xs b => do
        return (← xs.toList.mapM fun x => do ty (← inferType x), ← ty (← inferType b))
    let sigH ← match (st.twins.lookup f.name).bind fun tw => st.fns.toList.find? (·.name == tw) with
      | some tf => sigOf tf.lean (pyType L · mirrorNamesB)
      | none => sigOf f.lean (pyHostType L · mirrorNamesB)
    let doc ← fnDoc st roots f
    let some n := fns.lookup f.name | throwError f.name
    -- (the tree that the proofs are about, and what the file says of types)
    let locals := localsOf typesT cx used fn ts
    let some tree := Dyn.Tree.fn Tree.wr how 1000 { cx with free := Dyn.Tree.naming .empty locals } n fn ts r | throwError "{f.name}: leanto has no Python for a part of it"
    let all := (Dyn.Tree.scan Tree.how typesT { cx with vars := (fn.params.zip ts).map fun (x, t) => (x, x, t) } fn.body).map fun (x, t) => ((match locals.lookup x with | some (y, _) => y | none => x), ofTy t)
    let all := (all.map (·.1)).eraseDups.map fun x => (x, ((all.filter (·.1 == x)).map (·.2)).eraseDups)
    let body : List S := Id.run <| (annotated all (flat tree.body)).run' (tree.params.map (·.1))
    let noted := body.flatMap (Check.Code.S.all (fun | .decl _ t _ => [t] | _ => []) fun _ => [])
    notes := (notes ++ (all.flatMap fun (_, ts) => if ts.length > 1 then .union ts :: ts else ts).filter fun t => noted.contains t.text).eraseDups
    let ps := tree.params.map (·.1)
    let func (doc : List String) (n : String) (body : List S) : PyItem := .func doc ⟨n, tree.params, body⟩ (ts.map ofTy) (ofTy r)
    let place (p : String) : String := s!"{(pub.lookup f.name).getD ""}: {p}"
    let checks (ts : List Ty) : List S := (ps.zip ts).filterMap fun (p, t) => (Tree.bad W Data.inside 100 false true (.id p) t).map fun q => refuse (place p) (.id p) q (whatIs types' Data.inside true t)
    look world f.name fn (func [] n body)
    let new : MetaM (List PyItem) := do match shared.lookup f.name with
      | some shownAs => return [func [] n body, func doc shownAs (checks ts ++ [.ret (.call (.id n) (ps.map .id))])]
      | none =>
        if wrappedB.contains f.name then do
          -- the wrapper checks the arguments as those of the host twin (proved, over tuples), and calls it
          let some (twN, twTs) := (st.twins.lookup f.name).bind fun tw => return (← fns.lookup tw, (← st.fns.toList.find? (·.name == tw)).sig.1) | throwError f.name
          return [func [] n body, .func doc ⟨(pub.lookup f.name).getD n, tree.params, checks twTs ++ [.ret (.call (.id twN) (ps.map .id))]⟩ sigH.1 sigH.2]
        else return [if isRoot f then func doc n (checks ts ++ body) else func [] n body]
    out := out ++ (← new)
  let file : PyFile := { rt, items := out, all := typeNames.filter (!coreNames.contains ·) ++ pub.map (·.2), notes }
  let imports := L.imports.filter fun (g, _) => file.names? g
  return ({ file with imports := imports.map fun (g, p) => let ps := p.splitOn "."; let dir := ".".intercalate ps.dropLast; (g, if dir.all (· == '.') then dir ++ "." else dir, ps.getLastD p) },
    pub.map fun (n, p) => (n, p, List.replicate (((st.fns.toList.find? (·.name == n)).map (·.sig.1.length)).getD 0) "value"))

open Elab Command in
/-- `#small_py "file.py" f g`: prove `f`, `g` and what they call, Lean to Python, and write the Python. -/
elab "#small_py " file:str ids:ident+ : command => liftTermElabM <| (withTheReader Core.Context ({ · with maxHeartbeats := 2000000 * 1000 }) : TermElabM Unit → TermElabM Unit) do
  let roots ← ids.toList.mapM fun i => realizeGlobalConstNoOverloadWithInfo i.raw
  let base := roots.head! ++ `pyModule
  let (st, all) ← HostTwin.translateWith base roots true
  let path : System.FilePath := file.getString
  let (text, _) ← moduleText st roots
  proveAll base st false
  let thms ← proveLang ``pyLang ``pyOK `python (cfgOf st) base st all
  if let some d := path.parent then IO.FS.createDirAll d
  IO.FS.writeFile path text.text
  logInfo m!"proved from Lean to Python, {st.fns.size} functions: {thms}"

end Leanto.Backend.Python
