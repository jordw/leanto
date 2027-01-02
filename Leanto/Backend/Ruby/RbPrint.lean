import Leanto.Backend.Go.GoPrint
import Leanto.Backend.Module
import Leanto.Backend.Ruby.RbTree
import Leanto.Backend.Dyn.Inside
import Leanto.Backend.Dyn.Layout
import Leanto.ContractText
import Leanto.Backend.Ruby.RbChecks
import Leanto.Backend.Ruby.RbSyntax
import Leanto.Backend.Check.World
import Leanto.Backend.Links
/-!
# The Ruby file of a module

What an expression or a statement becomes is decided in RbTree.lean, and what a check asks in RbChecks.lean, which the proofs are about; here
is the file around them (`RbFile`, RbSyntax.lean), which gen has compared with the same trees (RbText.lean).

* `null` is `nil`; an object of fields is an instance of a class with a reader for each field;
* an object with a `tag` (`Shape.union`) is an instance of its constructor's class, and a test of the
  tag is a test of the class; a constructor's name (`Shape.enum`) is a symbol;
* what other code passes in is checked: an object's fields when it is made, and a public method's
  arguments; a value that holds one of Lean's passes as it is;
* `{ ...e, f: v }` is `e.with(f: v)`, a method that each such class has.

A Ruby method has one scope, so no two of its variables have one name.
-/
namespace Leanto.Backend.Ruby
open Lean Meta Leanto.Frontend Leanto.Verification Leanto.Core Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind P tyOf try? freeName cap uncap camel labelOf arrOf)
open Check.Code (X S Fun)

/-! ## Names -/

/-- `aBc` as `a_bc`. -/
def snake (s : String) : String :=
  let cs := s.toList
  let go := cs.foldl (init := (([] : List Char), false)) fun (out, low) c =>
    if c.isUpper then (c.toLower :: (if low then '_' :: out else out), false) else (c :: out, c.isLower || c.isDigit)
  let parts := ((String.ofList go.1.reverse).splitOn "_").filter (· ≠ "")
  let s := "_".intercalate parts
  if s.isEmpty then "x" else if s.front.isDigit then "x" ++ s else s
def constant (s : String) : String := let s := cap (camel s); if s.front.isUpper then s else "X" ++ s
/-- The class of a constructor. It stands in its type's module, where a class `Rt` would hide the runtime. -/
def ctorName (s : String) : String := let s := constant s; if s == "Rt" then "Rt_" else s

/-- A type's name: `Rt` is the runtime's. -/
def reservedTypeNames : List String :=
  ["Array", "Class", "Comparable", "Date", "Encoding", "Enumerable", "FalseClass", "Float", "Hash", "Integer",
   "MatchData", "Module", "NilClass", "Numeric", "Object", "Range", "Regexp", "String", "Struct", "Symbol", "Time", "TrueClass"]
/-- A type's name: `Rt` is the runtime's, and a built-in class name gets
`_` (`Date` would shadow Ruby's own inside the module). -/
def typeName (s : String) : String := let s := constant s; if s == "Rt" || reservedTypeNames.contains s then s ++ "_" else s

def fieldName (s : String) : String := let s := snake s; if reserved.contains s then s ++ "_" else s

/-! ## Types of expressions -/

/-- The type of what is held where a `t` is: an option that is `nil` or the value itself holds the value. -/
partial def held (c : Go.Ctx) (t : Ty) : Ty :=
  match t with
  | .data l => match c.types.lookup l with
    | some { shape := .opt, ctors := [_, (_, [(_, t)])], .. } => held c t
    | _ => t
  | t => t

/-- A type that has nothing, so that what needs to know the type fails. -/
def unknown : Ty := .data "?"

/-- The type of `e`, if it is known. -/
partial def typeOf (c : Go.Ctx) (e : JE) : P Ty := do
  let t ← match e with
    | .cond q a b => do
      let t ← typeOf (c.learn true q) a
      if t == unknown then typeOf (c.learn false q) b else pure t
    | .spread e _ _ => typeOf c e
    | .str _ | .obj .. | .arr _ | .null => pure unknown
    | .mem e f => do
      let .data l ← typeOf c e | pure unknown
      let some d := c.types.lookup l | pure unknown
      let ts : List (String × Ty) := d.ctors.filterMap fun (k, fs) => (fs.lookup f).map (k, ·)
      let ts : List (String × Ty) := match c.known d e with | some k => ts.filter (·.1 == k.ctor) | none => ts
      match ts with
      | (_, t) :: r => pure (if r.all (·.2 == t) then t else unknown)
      | [] => pure unknown
    | .idx e i => do
      let .data l ← typeOf c e | pure unknown
      match (c.types.lookup l).map (·.ctors) with
      | some [(_, fs)] => pure ((fs[i]?.map (·.2)).getD unknown)
      | _ => pure unknown
    | .prim .arrGet (a :: _) => do match ← typeOf c a with | .arr t => pure t | _ => pure unknown
    | .prim .arrSet (a :: _) | .prim .arrPush (a :: _) | .prim .arrAppend (a :: _) | .prim .arrSlice (a :: _) | .prim .listRevAppend (a :: _) => typeOf c a
    | .prim .arrOfList (a :: _) => do
      let .data l ← typeOf c a | pure unknown
      pure (.arr (← c.elem l))
    | .prim .arrToList (a :: _) => do match ← typeOf c a with | .arr t => Go.listL c t | _ => pure unknown
    | e => pure ((← try? c e).getD unknown)
  return held c t

/-- Names that no variable has: those of Ruby, and of the methods. -/
def notVars (fns : List String) : List String := keywords ++ ["p"] ++ fns
def localsOf := Dyn.Layout.localsOf Tree.how snake

/-! ## Modules -/

/-- A user's type, as the file calls it: with `core`, that which the functions have among themselves. -/
def userName (L : Links) (c : Name) (core : Bool) : MetaM String := do
  let n := typeName c.getString! ++ if core then "Core" else ""
  return match L.types.lookup c with | some g => g ++ "::" ++ n | none => n
def dataOf (L : Links) (t : TyInfo) (s : Shape) (mirrors : List Name := []) : MetaM Data := do
  let e ← whnfR (noId t.lean)
  let (base, kind) : String × Kind ← match e.getAppFn.constName? with
    | some ``List => pure ("Rt::Cons", .list) | some ``Map => pure ("Rt::Node", .map) | some ``Set => pure ("Rt::Set", .set)
    | some ``Option => pure ("Rt::Some", .opt) | some ``Prod => pure ("", .pair)
    | some c => pure (← userName L c (mirrors.contains c), .user) | none => pure ("?", .user)
  return { kind, shape := s, base, args := "", ctors := t.ctors }

/-- The Ruby declaration of a user's type, and its name. `W`: what the names in the trees are; `data`: the file's types. -/
def declType (L : Links) (st : St) (modules : List String) (W : List (String × Data) → Dyn.W) (data : List (String × Data)) (deep : Bool) (c : Name) (mirrors : List Name := []) :
    MetaM (List RbItem × List String) := do
  let some ti := st.types.find? (·.lean.isAppOf c) | return ([], [])
  let n ← userName L c (mirrors.contains c)
  -- inside the module of a type, a constructor hides a type of the same name
  let hidden := if shapeOf ti == .union then ti.ctors.map (ctorName ·.1) else []
  let W := W (data.map fun (l, d) => (l, if hidden.contains d.base then { d with base := s!"::{"::".intercalate modules}::{d.base}" } else d))
  -- a type with parameters is written once: a field is checked if every use of the type asks the same, here and in the files that import it
  let all := st.types.toList.filter (·.lean.isAppOf c)
  let usesSay ← Dyn.Tree.usesSay c
  let checked (k : Nat) (i : Nat) (place f : String) : X :=
    if usesSay k i then .id f else
    let cs := all.map fun t => do let (_, fs) ← t.ctors[k]?; let (_, t) ← fs[i]?; Tree.chk W Data.made place 100 deep (.id f) t
    match cs with | some a :: r => if r.all (· == some a) then a else .id f | _ => .id f
  let body (k : Nat) (n : String) (of : Option String) (copies : Bool) : MetaM RbClass := do
    let fs := (((ti.ctors[k]?.map (·.2)).getD []).map (·.1)).map fieldName
    distinct n fs
    return { name := n, of, fields := fs, inits := fs.zipIdx.map fun (f, i) => checked k i s!"{n}#{f}" f, copies := copies && !fs.isEmpty }
  let doc ← docOf c
  match shapeOf ti with
  | .enum =>
    let cs := ti.ctors.map (snake ·.1)
    distinct n cs
    return ([.enum doc n cs], [n])
  | .struct => return ([.cls { ← body 0 n none true with doc }], [n])
  | _ =>
    let cs := ti.ctors.map (ctorName ·.1)
    distinct n (n :: cs)
    return ([.union doc n (← cs.zipIdx.mapM fun (k, i) => body i k (some n) false)], [n])

mutual
/-- The functions that an expression, or a statement, calls. -/
partial def calledE : JE → List String
  | .call f es => f :: es.flatMap calledE
  | .host f _ es => calledE f ++ es.flatMap calledE
  | .obj _ es | .arr es | .prim _ es => es.flatMap calledE
  | .spread e _ es => calledE e ++ es.flatMap calledE
  | .mem e _ | .idx e _ | .isNull e | .eqs e _ | .not e => calledE e
  | .and a b | .or a b | .ncmp _ a b => calledE a ++ calledE b
  | .cond c a b => calledE c ++ calledE a ++ calledE b
  | _ => []
partial def called : JS → List String
  | .const _ _ e | .set _ e | .ret e => calledE e
  | .block b => b.flatMap called
  | .ifS c a b => calledE c ++ (a ++ b).flatMap called
  | .switch k cs d => calledE k ++ (cs.flatMap (·.2) ++ d).flatMap called
  | _ => []
end

/-! ## Modules -/

/-- The module's file, and the public methods in it: each function that others can call, with the name that it has there. `modules`: the
Ruby modules that it is in. `look` sees each method, without the checks of what other code passes in. -/
def moduleText (st : St) (roots : List Name) (modules : List String) (rt : String := "rt") (look : Check.World → String → JFn → Fun → MetaM Unit := fun _ _ _ _ => pure ()) (L : Links := {}) :
    MetaM (RbFile × List (Fn × String)) := do
  let plan ← plan st roots (cfgOf st)
  let mirrorNamesB := plan.mirrorNames; let wrappedB := plan.wrapped; let cfg := plan.cfg; let js := plan.js
  let types ← usedTypes st
  let data ← st.types.toList.zip cfg.D |>.mapM fun (t, (l, d)) => return (l, ← dataOf L t d.shape mirrorNamesB)
  let (made, data, deep) ← Dyn.Tree.lookInside st data
  let whole (data : List (String × Data)) : List (String × Data) := ("Bool", { kind := .bool, shape := .bool, base := "", args := "", ctors := boolDef.ctors }) :: data
  let variant (k : String) : String := "::" ++ ctorName k
  let W (data : List (String × Data)) : Dyn.W := ⟨.of (Dyn.Tree.optional (whole data)), fieldName, variant, snake, .of [], .of cfg.S⟩
  let ds ← types.toList.mapM fun c => declType L st modules W made (deep c) c mirrorNamesB
  distinctTypes ((`Rt, ["Rt"]) :: types.toList.zip (ds.map (·.2)))
  let isRoot := isRoot st roots
  let mut fns : List (String × String) := []
  -- the names that others use are chosen first
  for f in st.fns.toList.filter isRoot ++ st.fns.toList.filter (!isRoot ·) do
    let base := if wrappedB.contains f.name then "unchecked_" ++ fieldName f.name else fieldName f.name
    fns := fns ++ [(f.name, (L.fns.lookup f.name).getD (freeName (reserved ++ fns.map (·.2)) base))]
  -- a method that others use too: what they call does not check
  let calls := js.flatMap fun (_, fn) => fn.body.flatMap called
  let shared := (st.fns.toList.filter fun f => isRoot f && !wrappedB.contains f.name && calls.contains f.name).map fun f => (f.name, (fns.lookup f.name).get!)
  let pubB := (st.fns.toList.filter fun f => wrappedB.contains f.name).foldl (fun acc f =>
    acc ++ [(f.name, freeName (reserved ++ fns.map (·.2) ++ acc.map (·.2)) (fieldName f.name))]) []
  fns := fns.map fun (f, n) => if (shared.lookup f).isSome then (f, freeName (reserved ++ fns.map (·.2)) ("unchecked_" ++ n)) else (f, n)
  let mut shown : List (List String × Fun) := []
  let mut hidden : List Fun := []
  let world : Check.World := { types := whole data, sigs := cfg.S, fns, field := fieldName, variant }
  let types' := Dyn.Tree.optional world.types
  let cx : Dyn.Tree.Cx := { types := .of types', sigs := .of cfg.S, fns := .of fns, field := fieldName, variant, word := snake, free := fun _ x => x }
  let used := notVars ((fns ++ shared ++ pubB).map (·.2))
  for (f, (_, fn)) in (st.fns.toList.zip js).filter (fun (f, _) => !st.omitFns.contains f.name) do
    let some (ts, r) := cfg.S.lookup f.name | throwError f.name
    let some n := fns.lookup f.name | throwError f.name
    -- (the tree that the proofs are about)
    let some tree := Dyn.Tree.fn Tree.wr Tree.how 1000 { cx with free := Dyn.Tree.naming .empty (localsOf types' cx used fn ts) } n fn ts r | throwError "{f.name}: leanto has no Ruby for a part of it"
    let ps := tree.params.map (·.1)
    let checks (ts : List Ty) : List S := (ps.zip ts).filterMap fun (p, t) => (Tree.chk (W data) Data.inside p 100 true (.id p) t).map .run
    let call (n : String) : List S := [.ret (.call (.id n) (ps.map .id))]
    look world f.name fn tree
    let doc ← fnDoc st roots f
    let pubN := ((pubB.lookup f.name) <|> (shared.lookup f.name)).getD ""
    let docUnchecked := doc.map fun l => if l == "  " ++ Contract.checksLine then "  " ++ Contract.uncheckedLine pubN else l
    match shared.lookup f.name with
    | some shownAs => shown := shown ++ [(docUnchecked, tree), (doc, { tree with name := shownAs, body := checks ts ++ call n })]
    | none =>
      if wrappedB.contains f.name then
        -- the wrapper checks the arguments as those of the host twin (proved, over arrays), and calls it
        let some (twN, twTs) := (st.twins.lookup f.name).bind fun tw => return (← fns.lookup tw, (← st.fns.toList.find? (·.name == tw)).sig.1) | throwError f.name
        shown := shown ++ [(docUnchecked, tree), (doc, { tree with name := (pubB.lookup f.name).getD n, body := checks twTs ++ call twN })]
      else if isRoot f then shown := shown ++ [(doc, { tree with body := checks ts ++ tree.body })]
      else hidden := hidden ++ [tree]
  let pub := st.fns.toList.filter isRoot |>.map fun f => (f, ((pubB.lookup f.name) <|> (shared.lookup f.name) <|> (fns.lookup f.name)).get!)
  let file : RbFile := { modules, rt, items := ds.flatMap (·.1), fns := shown, hidden }
  return ({ file with requires := L.imports.filter fun (m, _) => file.names? m }, pub)

end Leanto.Backend.Ruby
