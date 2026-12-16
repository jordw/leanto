import Small.Translate
/-!
# Core to TypeScript (trial, step 2; the printer is not proved yet)

Every form prints as an expression when it can. A branch prints as `c ? a : b`, `&&`, `||`, or, where
a value is returned, as `if` and `switch`. A function's call of itself in tail position is a loop.
-/
namespace Small.TS
open Lean Meta Small

/-- How a type's constructors are tested and read. -/
inductive Rep where
  | bool | opt | box | list | pair | tree
  | enum (names : List String)
  | struct (fields : List String)
  | union (ctors : List (String × List String))
  deriving Inhabited

def repOf (t : TyInfo) : Rep :=
  match t.label, t.ctors with
  | "Bool", _ => .bool | "Option", _ => .opt | "Option!", _ => .box | "List", _ => .list | "Map", _ => .tree | "Prod", _ => .pair
  | _, cs =>
    if cs.all (·.2.isEmpty) then .enum (cs.map (·.1))
    else match cs with
      | [(_, fs)] => .struct (fs.map (·.1))
      | _ => .union (cs.map fun (c, fs) => (c, fs.map (·.1)))

partial def tsType (t : Expr) : MetaM String := do
  let t ← whnfR t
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
  | some c => return c.getString!
  | none => throwError "no TypeScript type for{indentExpr t}"

structure Ctx where
  reps : List (String × Rep)
  fnNames : List String
  self : String := ""
  params : List String := []
  /-- only finding out whether a term prints as one expression -/
  probe : Bool := false

structure PS where
  lines : Array String := #[]
  taken : List String := []
abbrev PM := ReaderT Ctx (StateM PS)

def rep (ty : String) : PM Rep := return ((← read).reps.lookup ty).getD (.struct [])
def line (s : String) : PM Unit := modify fun st => { st with lines := st.lines.push s }
/-- The lines `x` prints, taken out, indented. -/
def block {α} (x : PM α) : PM (α × Array String) := do
  let old := (← get).lines
  modify fun st => { st with lines := #[] }
  let r ← x
  let new := (← get).lines
  modify fun st => { st with lines := old }
  return (r, new.map ("  " ++ ·))

/-- What `x` gives when it prints no line, leaving the state as it was. -/
def clean? {α} (x : PM α) : PM (Option α) := do
  let old ← get
  set { old with lines := #[] }
  let r ← withReader ({ · with probe := true }) x
  let ok := (← get).lines.isEmpty
  set old
  return if ok then some r else none

abbrev Sub := List (String × String)
partial def tmp (base : String) (k : Nat := 1) : PM String := do
  let n := if k == 1 then base else s!"{base}{k}"
  if (← get).taken.contains n || (← read).fnNames.contains n then tmp base (k + 1) else
    modify fun st => { st with taken := n :: st.taken }
    return n

def pr (want : Nat) (x : String × Nat) : String := if x.2 < want then s!"({x.1})" else x.1

/-- The name `p` occurs in the code `s`. -/
def mentions (p s : String) : Bool :=
  (s.splitToList fun c => !(c.isAlphanum || c == '_' || c == '$')).contains p

/-- The value is a path (`n.ballot`): reading it twice costs nothing. -/
def isPath (s : String) : Bool := s.all fun c => c.isAlphanum || c == '_' || c == '.' || c == '[' || c == ']' || c == '$'

def quote (s : String) : String := (Json.str s).compress

/-- The paths of constructor `i`'s fields. -/
def fieldPaths (r : Rep) (i : Nat) (x : String) : List String :=
  match r with
  | .opt => [x] | .box => [s!"{x}.val"] | .list => [s!"{x}.head", s!"{x}.tail"]
  | .tree => ["size", "key", "val", "left", "right"].map (s!"{x}.{·}")
  | .pair => [s!"{x}[0]", s!"{x}[1]"]
  | .struct fs => fs.map (s!"{x}.{·}")
  | .union cs => (cs[i]!).2.map (s!"{x}.{·}")
  | _ => []

/-- `x` is constructor `i`. -/
def test (r : Rep) (i : Nat) (x : String) : String × Nat :=
  match r, i with
  | .opt, 0 | .box, 0 | .list, 0 | .tree, 0 => (s!"{x} === null", 3)
  | .opt, _ | .box, _ | .list, _ | .tree, _ => (s!"{x} !== null", 3)
  | .enum ns, i => (s!"{x} === {quote ns[i]!}", 3)
  | .union cs, i => (s!"{x}.tag === {quote cs[i]!.1}", 3)
  | _, _ => (x, 9)

def neg (c : String × Nat) : String × Nat :=
  if c.1.endsWith " === null" && c.2 == 3 then (c.1.replace " === null" " !== null", 3) else ("!" ++ pr 8 c, 8)

def build (r : Rep) (i : Nat) (as : List (String × Nat)) : String × Nat :=
  let vs := as.map (·.1)
  let obj (pre : List String) (fs : List String) : String × Nat :=
    (s!"\{ {", ".intercalate (pre ++ (fs.zip vs).map fun (f, v) => if f == v then f else s!"{f}: {v}")} }", 9)
  match r with
  | .bool => (if i == 0 then "false" else "true", 9)
  | .opt => if i == 0 then ("null", 9) else as[0]!
  | .box => if i == 0 then ("null", 9) else (s!"\{ val: {vs[0]!} }", 9)
  | .list => if i == 0 then ("null", 9) else (s!"\{ head: {vs[0]!}, tail: {vs[1]!} }", 9)
  | .tree => if i == 0 then ("null", 9) else obj [] ["size", "key", "val", "left", "right"]
  | .pair => (s!"[{", ".intercalate vs}]", 9)
  | .enum ns => (quote ns[i]!, 9)
  | .struct fs => obj [] fs
  | .union cs => obj [s!"tag: {quote cs[i]!.1}"] cs[i]!.2

def op (o : Op) (as : List (String × Nat)) : String × Nat :=
  let a := as[0]?.getD ("", 9)
  let b := as[1]?.getD ("", 9)
  let inf (s : String) (p : Nat) : String × Nat := (s!"{pr p a} {s} {pr (p + 1) b}", p)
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
  | .natRepr => (s!"{pr 9 a}.toString()", 9)
  | .arrEmpty => ("[]", 9)
  | .arrSize => (s!"BigInt({pr 9 a}.length)", 9)
  | .arrGet => (s!"{pr 9 a}[Number({b.1})]!", 9)
  | .arrPush => (s!"[...{a.1}, {b.1}]", 9)
  | .uOfNat n => w "uOfNat" n | .uAdd n => w "uAdd" n | .uSub n => w "uSub" n | .uMul n => w "uMul" n
  | .uXor n => w "uXor" n | .uShr n => w "uShr" n
  | o => call (opName o)

def lit : V → String × Nat
  | .nat n => (s!"{n}n", 9)
  | .int i => (s!"{i}n", if i < 0 then 8 else 9)
  | .str s => (quote s, 9)
  | _ => ("null", 9)

/-- Where a statement's value goes. -/
inductive K where
  | ret | assign (x : String)

/-- Arms that print the same are one arm. -/
def isConst (b : Nat) : E → Bool
  | .con "Bool" t [] => t == b
  | _ => false

mutual
/-- `e` as an expression; what must run before it is printed first. -/
partial def expr (σ : Sub) (e : E) : PM (String × Nat) := do
  match e with
  | .var x => let s := (σ.lookup x).getD x; return (s, 9)
  | .lit v => return lit v
  | .con ty i es => do
    let r ← rep ty
    if let .struct fs := r then
      -- most fields read from one other value of this type: a copy of it with the rest changed
      let same (x : E) : List Bool := (es.zip (List.range es.length)).map fun (e, j) =>
        e matches .field _ _ _ && qE e == qE (E.field ty j x)
      for e in es do
        if let .field ty' _ x := e then
          let keep := same x
          let n := (keep.filter id).length
          if ty' == ty && n ≥ 2 && 2 * n ≥ es.length && n < es.length then
            let b ← expr σ x
            let ch ← ((fs.zip es).zip keep).filterMapM fun ((f, e), k) => do
              if k then return none
              let v := (← expr σ e).1
              return some (if f == v then f else s!"{f}: {v}")
            return (s!"\{ ...{pr 9 b}, {", ".intercalate ch} }", 9)
    return build r i (← es.mapM (expr σ))
  | .field ty i e => do
    let x ← expr σ e
    return ((fieldPaths (← rep ty) 0 (pr 9 x))[i]!, 9)
  | .prim o es => return op o (← es.mapM (expr σ))
  | .call f es => return (s!"{f}({", ".intercalate ((← es.mapM (expr σ)).map (·.1))})", 9)
  | .let_ x e b => do
    let σ' ← bind σ x e
    expr σ' b
  | .case ty s arms => do
    let r ← rep ty
    -- whether every arm prints as an expression does not depend on the scrutinee's name
    if arms.length ≥ 2 && !(← read).probe then
      let ok ← (List.range arms.length).allM fun i => do
        let (xs, b) := arms[i]!
        return (← clean? (expr ((xs.zip (fieldPaths r i "x")) ++ σ) b)).isSome
      if arms.length > 2 || !ok then
        let x ← tmp "r"
        line s!"let {x};"
        stmt σ (.assign x) e
        return (x, 9)
    let sx ← scrut σ s r
    let bodies ← (List.range arms.length).mapM fun i => do
      let (xs, b) := arms[i]!
      block (expr ((xs.zip (fieldPaths r i sx.1)) ++ σ) b)
    if bodies.length == 1 then
      bodies[0]!.2.forM fun l => line (l.drop 2).toString
      return bodies[0]!.1
    if bodies.length == 2 && bodies.all (·.2.isEmpty) then
      let (no, yes) := (bodies[0]!.1, bodies[1]!.1)
      if let .bool := r then
        if isConst 0 arms[0]!.2 && isConst 1 arms[1]!.2 then return sx
        if isConst 1 arms[0]!.2 && isConst 0 arms[1]!.2 then return neg sx
        if isConst 1 arms[1]!.2 then return (s!"{pr 1 sx} || {pr 2 no}", 1)
        if isConst 0 arms[0]!.2 then return (s!"{pr 2 sx} && {pr 3 yes}", 2)
        return (s!"{pr 1 sx} ? {pr 0 yes} : {pr 0 no}", 0)
      let t := test r 0 sx.1
      if isConst 0 arms[0]!.2 && isConst 1 arms[1]!.2 then return neg t
      if isConst 1 arms[0]!.2 && isConst 0 arms[1]!.2 then return t
      if isConst 0 arms[0]!.2 then return (s!"{pr 2 (neg t)} && {pr 3 yes}", 2)
      if isConst 1 arms[0]!.2 then return (s!"{pr 1 t} || {pr 2 yes}", 1)
      return (s!"{pr 1 t} ? {pr 0 no} : {pr 0 yes}", 0)
    line "not an expression"
    return ("", 9)

/-- The scrutinee, as a path (a Bool: as an expression). -/
partial def scrut (σ : Sub) (s : E) (r : Rep) : PM (String × Nat) := do
  let x ← expr σ s
  if let .bool := r then return x
  if isPath x.1 then return x
  let v ← tmp "m"
  line s!"const {v} = {x.1};"
  return (v, 9)

partial def bind (σ : Sub) (x : String) (e : E) : PM Sub := do
  let v ← expr σ e
  -- a name for a path, a literal or another name is that path
  if isPath v.1 then return (x, v.1) :: σ
  let y ← tmp x
  -- without it TypeScript forgets that a pair has two parts, and which tag a value has
  let lit := e matches .con _ _ _ && (v.1.startsWith "{" || v.1.startsWith "[") && (v.1.contains '[' || (v.1.splitOn "tag:").length > 1)
  line s!"const {y} = {v.1}{if lit then " as const" else ""};"
  return (x, y) :: σ

/-- `e` in tail position. -/
partial def stmt (σ : Sub) (k : K) (e : E) : PM Unit := do
  let done (v : String) : PM Unit := match k with
    | .ret => line s!"return {v};"
    | .assign x => line s!"{x} = {v};"
  let isRet := match k with | .ret => true | _ => false
  match e with
  | .let_ x e b => stmt (← bind σ x e) k b
  | .call f es =>
    if isRet && f == (← read).self then
      let vs ← es.mapM (expr σ)
      let ch : List (String × String) := ((← read).params.zip (vs.map fun (v : String × Nat) => v.1)).filter fun (p, v) => p != v
      -- a parameter still read by a later argument is set last
      let mut late : List (String × String) := []
      let mut rest := ch
      for (p, v) in ch do
        rest := rest.drop 1
        if rest.any fun (_, w) => mentions p w then
          let t ← tmp s!"{p}_"
          line s!"const {t} = {v};"
          late := late ++ [(p, t)]
        else line s!"{p} = {v};"
      late.forM fun (p, t) => line s!"{p} = {t};"
      line "continue;"
    else done (← expr σ e).1
  | .case ty s arms =>
    let r ← rep ty
    -- short branches of values print as one expression
    if arms.length == 2 && !(isRet && selfTail (← read).self e) then
      if let some v ← clean? (expr σ e) then if v.1.length ≤ 70 then return ← done v.1
    let sx ← scrut σ s r
    let arm (i : Nat) : PM (Array String) := do
      let (xs, b) := arms[i]!
      return (← block (stmt ((xs.zip (fieldPaths r i sx.1)) ++ σ) k b)).2
    let emit (ls : Array String) (inner : Bool) : PM Unit := ls.forM fun l => line (if inner then l else (l.drop 2).toString)
    match arms.length with
    | 1 => emit (← arm 0) false
    | 2 =>
      let (a0, a1) := (← arm 0, ← arm 1)
      -- the shorter arm first, then the rest without an else
      let t0 := if let .bool := r then neg sx else test r 0 sx.1
      let t1 := if let .bool := r then sx else if r matches .opt | .box | .list | .tree then neg (test r 0 sx.1) else test r 1 sx.1
      let (t, x, y) := if a1.size < a0.size || (a1.size == a0.size && (r matches .bool)) then (t1, a1, a0) else (t0, a0, a1)
      line s!"if ({t.1}) \{"; emit x true
      if isRet then line "}"; emit y false else line "} else {"; emit y true; line "}"
    | n =>
      let bodies ← (List.range n).mapM arm
      let key := match r with | .union _ => s!"{sx.1}.tag" | _ => sx.1
      let names : List String := match r with
        | .union cs => cs.map fun (c : String × List String) => c.1
        | .enum ns => ns
        | _ => []
      -- the body most constructors share is the default
      let count (b : Array String) : Nat := (bodies.filter (fun (c : Array String) => c == b)).length
      let dflt := bodies.foldl (fun m b => if count b > count m then b else m) bodies[n - 1]!
      let apart := (List.range n).filter fun i => bodies[i]! != dflt
      if let [i] := apart then
        line s!"if ({(test r i sx.1).1}) \{"; emit bodies[i]! true
        if isRet then line "}"; emit dflt false else line "} else {"; emit dflt true; line "}"
        return
      line s!"switch ({key}) \{"
      for i in List.range n do
        if bodies[i]! != dflt then
          -- constructors with the same body share it
          if (List.range i).any fun j => bodies[j]! == bodies[i]! then continue
          for j in List.range n do
            if j != i && bodies[j]! == bodies[i]! then line s!"  case {quote names[j]!}:"
          line s!"  case {quote names[i]!}: \{"
          bodies[i]!.forM fun l => line ("  " ++ l)
          unless isRet do line "    break;"
          line "  }"
      line "  default: {"
      dflt.forM fun l => line ("  " ++ l)
      line "  }"
      line "}"
  | _ => done (← expr σ e).1

/-- Some tail call of `e` is of `f`. -/
partial def selfTail (f : String) : E → Bool
  | .call g _ => f == g
  | .let_ _ _ b => selfTail f b
  | .case _ _ arms => arms.any fun (_, b) => selfTail f b
  | _ => false
end

partial def vars : E → List String
  | .var x => [x] | .lit _ => []
  | .con _ _ es | .prim _ es | .call _ es => es.flatMap vars
  | .field _ _ e => vars e
  | .let_ x e b => x :: vars e ++ vars b
  | .case _ s arms => vars s ++ arms.flatMap fun (xs, b) => xs ++ vars b

/-- The user types `t` mentions, after those they mention. -/
partial def userTypes (t : Expr) (seen : Array (Name × TyInfo)) : MetaM (Array (Name × TyInfo)) := do
  let t ← whnfR t
  let mut seen := seen
  for a in t.getAppArgs do seen ← userTypes a seen
  let some c := t.getAppFn.constName? | return seen
  if c.getRoot ∈ [`Nat, `Int, `String, `Bool, `List, `Array, `Option, `Prod, `Char, `UInt8, `UInt16, `UInt32, `UInt64, `Small] ||
    seen.any (·.1 == c) then return seen
  let (_, st) ← (label t).run {}
  let some info := st.types.find? (·.label == toString c) | return seen
  for (_, fs) in info.ctors do for (_, ft) in fs do seen ← userTypes ft seen
  return seen.push (c, info)

def declType (c : Name) (info : TyInfo) : MetaM String := do
  let n := c.getString!
  let fields (fs : List (String × Expr)) : MetaM (List String) := fs.mapM fun (f, t) => return s!"readonly {f}: {← tsType t}"
  match repOf info with
  | .enum ns => return s!"export type {n} = {" | ".intercalate (ns.map quote)};\n"
  | .struct _ => return s!"export interface {n} \{\n" ++ String.join ((← fields info.ctors.head!.2).map (s!"  {·};\n")) ++ "}\n"
  | _ =>
    let cs ← info.ctors.mapM fun (c, fs) => return s!"  | \{ {"; ".intercalate (s!"readonly tag: {quote c}" :: (← fields fs))} }"
    return s!"export type {n} =\n{"\n".intercalate cs};\n"

/-- The TypeScript module of some Lean functions and what they call. -/
def module (roots : List Name) (runtime : String) : MetaM String := do
  let st ← translateAll roots
  let mut types := #[]
  for f in st.fns do
    let (ts, r) ← lambdaTelescope f.lean fun xs b => return (← xs.mapM inferType, ← inferType b)
    for t in ts.push r do types ← userTypes t types
  let reps := st.types.toList.map fun t => (t.label, repOf t)
  let fnNames := st.fns.toList.map (·.name)
  let mut out := s!"import * as rt from \"{runtime}\";\n\n"
  for (c, i) in types do out := out ++ (← declType c i) ++ "\n"
  for f in st.fns do
    let sig ← lambdaTelescope f.lean fun xs b => do
      let ps ← (f.params.zip xs.toList).mapM fun (p, x) => return s!"{p}: {← tsType (← inferType x)}"
      return (", ".intercalate ps, ← tsType (← inferType b))
    let ctx : Ctx := { reps, fnNames, self := f.name, params := f.params }
    let ((), ps) := ((block (stmt [] .ret f.code) >>= fun (_, ls) => modify fun s => { s with lines := ls }).run ctx).run
      { taken := f.params }
    let loop := selfTail f.name f.code
    let ls := if ps.lines.back? == some "  continue;" then ps.lines.pop else ps.lines
    let body := if loop then #["  while (true) {"] ++ ls.map ("  " ++ ·) ++ #["  }"] else ps.lines
    let exp := if st.plain.toList.any fun (l, n) => n == f.name && roots.contains l then "export " else ""
    out := out ++ s!"{exp}function {f.name}({sig.1}): {sig.2} \{\n{"\n".intercalate body.toList}\n}\n\n"
  return out

open Elab Command in
/-- `#small_ts "file.ts" f g`: write the TypeScript of `f`, `g` and what they call. -/
elab "#small_ts " file:str ids:ident+ : command => liftTermElabM do
  let roots ← ids.toList.mapM fun i => realizeGlobalConstNoOverloadWithInfo i.raw
  IO.FS.writeFile file.getString (← module roots "./rt.ts")

end Small.TS
