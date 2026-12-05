import Leanto.IR

/-!
# Recursion without the host stack

Lean runs deep recursion fine; the hosts do not: Python stops at about a
thousand frames, JavaScript at about ten thousand. A function that recurses
once per list element (`luhnSum (d :: ds) = d + luhnSum ds`, `x :: f xs`)
crashed the generated code on inputs Lean handles (findings.md, "Deep
recursion"). Self tail calls are already loops; this pass turns the other
self calls into a loop with explicit stacks, so the depth of the recursion
costs heap, not host stack.

A **site** is a statement holding exactly one self call (`return E[f a]`,
`let r := E[f a]`, a join point `assign`). Its **continuation** is the site
with the call replaced by the result, followed by the rest of its block; the
continuation must end every path (no falling through past the block) and
must not call `f` again. Then

    var depth := 0; one stack per saved variable (and one of site numbers)
    loop {
      <the body, with
         a site:      push the variables its continuation uses (and the site
                      number); depth := depth + 1; params := args; continue
         `return v`:  var result := v
                      loop {
                        if depth == 0 { return result }
                        else { depth := depth - 1; pop a frame;
                               <its site's continuation, with `return w`
                                as `result := w; continue`> } }>
    }

Every base case gets its own copy of the unwinding loop (with fresh local
names), so `result` is always initialised where it is declared: the strict
checkers (tsc, javac, rustc) accept it without casts.

Each saved variable has its own stack, typed like the variable, so no tuple
types are needed. Stacks are ordinary locals built with the primitives
`stack_new`, `stack_push`, `stack_top` and `stack_pop`, which every runtime
implements as an in-place push and pop (the stack never escapes the
function, so mutating it is invisible). Functions this cannot handle (a self
call inside a lambda or under a lazy `&&`/`||`, a lambda capturing a
parameter, two self calls on one path, a continuation that falls through, or
one that already loops) are left as they were.
-/

namespace Leanto.IR

open Lean (Name)

mutual
/-- Self calls in `e`, not counting lambdas; `none` if one is in a lambda or
under a lazy operator (where moving it would change when it runs). -/
partial def selfCallsExpr (f : Name) : Expr → Option Nat
  | .call g as => do
    let n ← as.foldlM (fun n a => (n + ·) <$> selfCallsExpr f a) 0
    return if g == f then n + 1 else n
  | .prim op as =>
    if (op == "bool_and" || op == "bool_or") && as.any (fun a => selfCallsExpr f a != some 0) then none
    else as.foldlM (fun n a => (n + ·) <$> selfCallsExpr f a) 0
  | .apply g as => do
    let n ← selfCallsExpr f g
    as.foldlM (fun n a => (n + ·) <$> selfCallsExpr f a) n
  | .field e _ => selfCallsExpr f e
  | .construct _ _ as => as.foldlM (fun n (_, a) => (n + ·) <$> selfCallsExpr f a) 0
  | .lambda _ _ b => if (selfCallsBlock f b).getD 1 > 0 then none else some 0
  | _ => some 0

/-- Self calls in a block (any path), `none` as for expressions. -/
partial def selfCallsBlock (f : Name) (b : List Stmt) : Option Nat :=
  b.foldlM (fun n s => (n + ·) <$> selfCallsStmt f s) 0

partial def selfCallsStmt (f : Name) : Stmt → Option Nat
  | .let_ _ _ e | .var_ _ _ e | .return_ e => selfCallsExpr f e
  | .assign ts => ts.foldlM (fun n (_, e) => (n + ·) <$> selfCallsExpr f e) 0
  | .match_ s _ arms d => do
    let n ← selfCallsExpr f s
    let n ← arms.foldlM (fun n (.mk _ _ b) => (n + ·) <$> selfCallsBlock f b) n
    match d with | some b => (n + ·) <$> selfCallsBlock f b | none => pure n
  | .if_ c t e => do return (← selfCallsExpr f c) + (← selfCallsBlock f t) + (← selfCallsBlock f e)
  | .loop b => selfCallsBlock f b
  | _ => some 0
end

/-- `e` with its one self call replaced by `.var rv`, and that call's arguments. -/
partial def holeSelf (f : Name) (rv : String) : Expr → Expr × Option (List Expr)
  | .call g as =>
    if g == f then (.var rv, some as) else
    let (as, found) := holes as
    (.call g as, found)
  | .prim op as => let (as, found) := holes as; (.prim op as, found)
  | .apply g as =>
    let (g, f1) := holeSelf f rv g
    let (as, f2) := holes as
    (.apply g as, f1 <|> f2)
  | .field e x => let (e, found) := holeSelf f rv e; (.field e x, found)
  | .construct t c as =>
    let (es, found) := holes (as.map (·.2))
    (.construct t c (as.zip es |>.map fun ((n, _), e) => (n, e)), found)
  | e => (e, none)
where
  holes (as : List Expr) : List Expr × Option (List Expr) :=
    as.foldl (fun (out, found) a =>
      match found with
      | some _ => (out ++ [a], found)
      | none => let (a, found) := holeSelf f rv a; (out ++ [a], found)) ([], none)

mutual
/-- Every variable a block reads (lambdas included). -/
partial def usesBlock (acc : Std.HashSet String) (b : List Stmt) : Std.HashSet String :=
  b.foldl usesStmt acc

partial def usesStmt (acc : Std.HashSet String) : Stmt → Std.HashSet String
  | .let_ _ _ e | .var_ _ _ e | .return_ e => usesExpr acc e
  | .assign ts => ts.foldl (fun a (n, e) => usesExpr (a.insert n) e) acc
  | .match_ s _ arms d =>
    let acc := arms.foldl (fun a (.mk _ _ b) => usesBlock a b) (usesExpr acc s)
    match d with | some b => usesBlock acc b | none => acc
  | .if_ c t e => usesBlock (usesBlock (usesExpr acc c) t) e
  | .loop b => usesBlock acc b
  | _ => acc

partial def usesExpr (acc : Std.HashSet String) : Expr → Std.HashSet String
  | .var n => acc.insert n
  | .call _ as | .prim _ as => as.foldl usesExpr acc
  | .apply g as => as.foldl usesExpr (usesExpr acc g)
  | .field e _ => usesExpr acc e
  | .construct _ _ as => as.foldl (fun a (_, e) => usesExpr a e) acc
  | .lambda _ _ b => usesBlock acc b
  | _ => acc
end

/-- Every path of `b` ends in `return`, `continue` or `unreachable`. -/
partial def ends : List Stmt → Bool
  | [] => false
  | ss => match ss.getLast! with
    | .return_ _ | .continue_ | .unreachable_ => true
    | .if_ _ t e => ends t && ends e
    | .match_ _ _ arms d => arms.all (fun (.mk _ _ b) => ends b) && (d.map ends |>.getD true)
    | _ => false

/-- `return v` as `result := v; continue` (not inside lambdas, whose returns
are their own). -/
partial def returnsTo (result : String) (extra : List Stmt) : List Stmt → List Stmt
  | [] => []
  | s :: rest =>
    let s' : List Stmt := match s with
      | .return_ v => [.assign [(result, v)]] ++ extra ++ [.continue_]
      | .if_ c t e => [.if_ c (returnsTo result extra t) (returnsTo result extra e)]
      | .match_ sc ty arms d =>
        [.match_ sc ty (arms.map fun (.mk c bs b) => .mk c bs (returnsTo result extra b))
          (d.map (returnsTo result extra))]
      | s => [s]
    s' ++ returnsTo result extra rest

/-- Every `return v` in `b` (not inside lambdas) as a base case, to be
replaced by an unwinding loop (`atBases`). -/
partial def markBases : List Stmt → List Stmt
  | [] => []
  | s :: rest =>
    let s' : List Stmt := match s with
      | .return_ v => [.return_ (.prim "unwind·" [v])]
      | .if_ c t e => [.if_ c (markBases t) (markBases e)]
      | .match_ sc ty arms d =>
        [.match_ sc ty (arms.map fun (.mk c bs b) => .mk c bs (markBases b)) (d.map markBases)]
      | s => [s]
    s' ++ markBases rest

/-- One recursive call site, found while rewriting the body. -/
structure Site where
  /-- Variables its continuation reads that are bound before it. -/
  saved : List String
  /-- The continuation, reading the call's result as `rv`. -/
  cont : List Stmt
  rv : String

structure UState where
  sites : Array Site := #[]
  used : Std.HashSet String
  ok : Bool := true

abbrev UM := StateM UState

def freshName (base : String) : UM String := do
  let s ← get
  let mut n := base
  let mut k := 2
  while s.used.contains n do
    n := s!"{base}{k}"
    k := k + 1
  modify fun s => { s with used := s.used.insert n }
  return n

def nat (n : Nat) : Expr := .lit (.nat n)

/-- The statement holding a self call, if `s` is one (with its expression
and how to rebuild `s` around a new expression). -/
def siteExpr? (f : Name) : Stmt → Option (Expr × (Expr → Stmt))
  | .return_ e => if selfCallsExpr f e == some 1 then some (e, .return_) else none
  | .let_ n t e => if selfCallsExpr f e == some 1 then some (e, .let_ n t) else none
  | .var_ n t e => if selfCallsExpr f e == some 1 then some (e, .var_ n t) else none
  | .assign [(n, e)] => if selfCallsExpr f e == some 1 then some (e, fun e => .assign [(n, e)]) else none
  | _ => none

/-- Rewrite a block of the body (see the module doc). `bound` are the names
bound so far on this path, which a continuation may need saved. -/
partial def rewrite (f : Name) (params : List String) (depth : String)
    (bound : Std.HashSet String) : List Stmt → UM (List Stmt)
  | [] => return []
  | s :: rest => do
    match siteExpr? f s with
    | some (e, rebuild) =>
      let rv ← freshName "r"
      let (e', args?) := holeSelf f rv e
      let some args := args? | modify ({ · with ok := false }); return []
      let cont := rebuild e' :: rest
      -- the continuation must finish the function and not recurse again
      unless ends cont && selfCallsBlock f cont == some 0 do
        modify ({ · with ok := false }); return []
      -- parameters passed on unchanged need no assignment
      let moved := (params.zip args).filter fun (p, a) => match a with
        | .var q => q != p
        | _ => true
      let rebind := if moved.isEmpty then [] else [Stmt.assign moved]
      -- a tail call (`return f a`) saves nothing: the loop just goes on
      if let [.return_ (.var r)] := cont then
        if r == rv then return rebind ++ [.continue_]
      let saved := ((usesBlock {} cont).toList.filter fun v => bound.contains v && v != rv)
        |>.mergeSort (· < ·)
      let i := (← get).sites.size
      modify fun st => { st with sites := st.sites.push { saved, cont, rv } }
      let pushes := saved.map fun v => Stmt.assign [(s!"{v}·stack", .prim "stack_push" [.var s!"{v}·stack", .var v])]
      let site := [Stmt.assign [("site·stack", .prim "stack_push" [.var "site·stack", nat i])]]
      return pushes ++ site ++
        [.assign [(depth, .prim "nat_add" [.var depth, nat 1])]] ++ rebind ++ [.continue_]
    | none =>
      if selfCallsStmt f s != some 0 then
        match s with
        | .if_ c t e =>
          if selfCallsExpr f c != some 0 then modify ({ · with ok := false }); return []
          let t ← rewrite f params depth bound t
          let e ← rewrite f params depth bound e
          return [.if_ c t e] ++ (← rewrite f params depth bound rest)
        | .match_ sc ty arms d =>
          if selfCallsExpr f sc != some 0 then modify ({ · with ok := false }); return []
          let arms ← arms.mapM fun (.mk c bs b) => do
            let bound := bs.foldl (fun a (_, l) => a.insert l) bound
            return Arm.mk c bs (← rewrite f params depth bound b)
          let d ← d.mapM (rewrite f params depth bound)
          return [.match_ sc ty arms d] ++ (← rewrite f params depth bound rest)
        | _ => modify ({ · with ok := false }); return []
      else
        -- no self call in `s`: its `return`s (however deeply nested in ifs and
        -- matches) are base cases
        let s' : List Stmt := markBases [s]
        let bound := match s with
          | .let_ n .. | .var_ n .. | .declare n _ => bound.insert n
          | _ => bound
        -- statements after a base `return` are dead; keep walking for the rest
        return s' ++ (← rewrite f params depth bound rest)

/-- Replace each `return (unwind· v)` the rewrite left at a base case by
`mk v`, not looking into lambdas. -/
partial def atBases (mk : Expr → UM (List Stmt)) : List Stmt → UM (List Stmt)
  | [] => return []
  | s :: rest => do
    let s' ← match s with
      | .return_ (.prim "unwind·" [v]) => mk v
      -- `pure`, not `return`: inside this `match`, `return` would end `atBases`
      | .if_ c t e => pure [.if_ c (← atBases mk t) (← atBases mk e)]
      | .match_ sc ty arms d =>
        pure [.match_ sc ty (← arms.mapM fun (.mk c bs b) => do return .mk c bs (← atBases mk b))
          (← d.mapM (atBases mk))]
      | s => pure [s]
    return s' ++ (← atBases mk rest)

/-- Remove the site-number pushes (for a function with one site). -/
partial def dropSitePushes : List Stmt → List Stmt
  | [] => []
  | s :: rest =>
    let s' : List Stmt := match s with
      | .assign [("site·stack", _)] => []
      | .if_ c t e => [.if_ c (dropSitePushes t) (dropSitePushes e)]
      | .match_ sc ty arms d =>
        [.match_ sc ty (arms.map fun (.mk c bs b) => .mk c bs (dropSitePushes b)) (d.map dropSitePushes)]
      | s => [s]
    s' ++ dropSitePushes rest

/-- `f` without non-tail self recursion, or `none` if it has none or this
pass cannot handle it. `tys` gives the type of every local of `f`. -/
def unrecurse (f : FnDecl) (tys : Std.HashMap String Ty) : Option FnDecl := Id.run do
  if (selfCallsBlock f.name f.body).getD 0 == 0 then return none
  if f.body.any (· matches .loop _) then return none
  -- a loop rebinds the parameters, so a lambda that captures one would see
  -- later values (the rule `Lower` follows for tail-recursive loops)
  let captured := lambdaRefsBlock false {} f.body
  if f.params.any (captured.contains ·.1) then return none
  let used : Std.HashSet String :=
    (localsOfBlock (f.params.map (·.1)).toArray f.body).foldl (·.insert ·) {}
  let (depth, st) := (freshName "depth").run { used }
  let params := f.params.map (·.1)
  let bound := params.foldl (·.insert ·) {}
  let (body, st) := (rewrite f.name params depth bound f.body).run st
  if !st.ok || st.sites.isEmpty then return none
  let tyOf (v : String) : Option Ty := (f.params.lookup v) <|> tys[v]?
  let saved := (st.sites.toList.flatMap (·.saved)).eraseDups
  if saved.any (tyOf · |>.isNone) then return none
  -- one stack per saved variable, and the site of each frame
  let stacks := saved.map fun v => Stmt.var_ s!"{v}·stack" (.list (tyOf v).get!) (.prim "stack_new" [])
  let siteStack := Stmt.var_ "site·stack" (.list .nat) (.prim "stack_new" [])
  let single := st.sites.size == 1
  -- each base case unwinds the stacks itself, from its own `result` (so no
  -- variable is ever read before it is assigned); every copy of the
  -- continuations gets fresh local names
  let unwindFrom (v : Expr) : UM (List Stmt) := do
    let result ← freshName "result"
    let site ← freshName "site"
    let frames ← st.sites.toList.zipIdx.mapM fun ((s : Site), i) => do
      let fresh : List (String × String) ← s.saved.mapM fun v => do return (v, ← freshName v)
      let pops := fresh.flatMap fun (v, v') =>
        [Stmt.let_ v' (tyOf v).get! (.prim "stack_top" [.var s!"{v}·stack"]),
         .assign [(s!"{v}·stack", .prim "stack_pop" [.var s!"{v}·stack"])]]
      let block := [Stmt.let_ s.rv f.ret (.var result)] ++ returnsTo result [] s.cont
      let locals := (localsOfBlock #[] block).toList.eraseDups
      let renames ← locals.mapM fun n => do return (n, ← freshName n)
      let r (n : String) : String := (renames.lookup n <|> fresh.lookup n).getD n
      return (i, pops ++ renameBlock r block)
    let dispatch := frames.foldr (init := [Stmt.unreachable_]) fun (i, b) els =>
      if single then b else [.if_ (.prim "nat_eq" [.var site, nat i]) b els]
    let popSite := if single then [] else
      [Stmt.let_ site .nat (.prim "stack_top" [.var "site·stack"]),
       .assign [("site·stack", .prim "stack_pop" [.var "site·stack"])]]
    return [.var_ result f.ret v, .loop
      [.if_ (.prim "nat_eq" [.var depth, nat 0]) [.return_ (.var result)]
        ([.assign [(depth, .prim "nat_sub" [.var depth, nat 1])]] ++ popSite ++ dispatch)]]
  let (body, st) := (atBases unwindFrom body).run st
  -- with one site, frames need no site number
  let body := if single then dropSitePushes body else body
  let pre := stacks ++ (if single then [] else [siteStack]) ++ [.var_ depth .nat (nat 0)]
  let loop := Stmt.loop body
  -- walk list parameters by index, as for tail-recursive loops (`cursorize`),
  -- unless a frame saves one (it would save the cursor's whole array)
  let core := if saved.any (fun v => f.params.any (·.1 == v)) then [loop]
    else cursorize f.params st.used [loop]
  let body := pre ++ core
  -- the `·` names above are placeholders: give them real, unique names
  let placeholders := (localsOfBlock #[] body).toList.filter (·.contains '·') |>.eraseDups
  let (renames, _) := (placeholders.mapM fun (p : String) => do
      return (p, ← freshName (p.replace "·stack" "Stack")))
    |>.run { used := st.used }
  let r (n : String) : String := (renames.lookup n).getD n
  return some { f with body := renameBlock r body }

end Leanto.IR

/-! ## Tail calls into a loop, after lowering (Rust)

`Lower` keeps a tail-recursive function recursive when one of its closures
captures a parameter: a loop reassigns the parameters, and in TypeScript,
Python, Ruby, Java and Go a closure sees the variable, so it would see
later values. Rust's closures are `move` closures over a clone made when
the closure is built, so the loop is safe there: `tailLoop` turns such a
function into one (audit/rs R5: the recursion overflowed the stack at
100,000 iterations). -/

namespace Leanto.IR
namespace TailLoop

mutual
/-- `b` with each tail self call `return f(as)` replaced by assigning the
parameters and `continue`; `none` if a self call is anywhere else. -/
partial def block (f : Lean.Name) (ps : List String) (b : List Stmt) : Option (List Stmt) :=
  b.foldrM (init := []) fun s acc => (· ++ acc) <$> stmt f ps s

partial def stmt (f : Lean.Name) (ps : List String) (st : Stmt) : Option (List Stmt) :=
  let clean (e : Expr) : Bool := selfCallsExpr f e == some 0
  match st with
  | .return_ (.call g as) =>
    if !as.all clean then none
    else if g != f then some [st]
    else if as.length != ps.length then none
    else
      let ts := (ps.zip as).filter fun (p, a) => match a with
        | .var q => q != p
        | _ => true
      some ((if ts.isEmpty then [] else [Stmt.assign ts]) ++ [Stmt.continue_])
  | .if_ c t e =>
    if !clean c then none
    else (block f ps t).bind fun t => (block f ps e).map fun e => [Stmt.if_ c t e]
  | .match_ sc ty arms d =>
    if !clean sc then none
    else (arms.mapM fun (Arm.mk c bs b) => (block f ps b).map (Arm.mk c bs)).bind fun arms =>
      match d with
      | some b => (block f ps b).map fun b => [Stmt.match_ sc ty arms (some b)]
      | none => some [Stmt.match_ sc ty arms none]
  | s => if selfCallsStmt f s == some 0 then some [s] else none
end

end TailLoop

/-- `f` as a loop if all its self calls are tail calls and it has no loop
yet; `none` otherwise. -/
def tailLoop (f : FnDecl) : Option FnDecl :=
  if (selfCallsBlock f.name f.body).getD 0 == 0 || f.body.any (· matches .loop _) then none
  else (TailLoop.block f.name (f.params.map (·.1)) f.body).map fun b => { f with body := [.loop b] }

/-- `tailLoop` over every function of every module. -/
def tailLoops (mods : Array Module) : Array Module :=
  mods.map fun m => { m with fns := m.fns.map fun f => (tailLoop f).getD f }

end Leanto.IR
