import Leanto.IR

/-!
# Lists and strings built in place (garbage-collected targets)

Lean updates a value in place when nothing else holds it (its reference
count is 1); a host value has no such count, so a loop that builds a list
with `::` or a string with `push` and `++` copies it at every step and is
quadratic (docs/archive/findings-2026-11-27_2026-12-06.md). This pass finds the variables and fold
accumulators that are only built up that way, and otherwise only read in
ways that keep nothing, and makes builders of them: lists built by `::` for
TypeScript, Ruby, Java, Go and Python, strings for Java, Go, Ruby and Python
(JavaScript's strings are ropes; Rust counts references itself). Arrays are
Leanto/Own.lean's: it updates the arrays nothing else holds in place, in
variables, structure fields and across calls, and uses `ownedOp`, `toOwned`
and `borrows` from here. Maps need no pass: their runtimes keep versions
(design.md §3.4, "Map updates").

Everything else is left as it is, copying as before. -/

namespace Leanto.IR.InPlace

/-- Reads that return an element, a size or a test, never the array. -/
def borrows : List IR.Prim :=
  [.array_size, .list_length, .list_at, .list_done, .array_get, .array_get_d,
   .list_get_bang, .list_is_empty]

/-- Updates with an in-place form, and that form. -/
def ownedOp : IR.Prim → Option IR.Prim
  | .array_push => some .array_push_owned
  | .list_append => some .list_append_owned
  | .array_set => some .array_set_owned
  | _ => none

def isVar (v : String) : Expr → Bool
  | .var n => n == v
  | _ => false

def isSeq : Ty → Bool
  | .array _ | .list _ => true
  | _ => false

mutual
/-- Whether `v` occurs in `e`. -/
partial def uses (v : String) : Expr → Bool
  | .var n => n == v
  | .lit _ => false
  | .call _ as | .prim _ as => as.any (uses v)
  | .apply f as => uses v f || as.any (uses v)
  | .field e _ => uses v e
  | .construct _ _ as => as.any (uses v ·.2)
  | .lambda _ _ b => blockUses v b

partial def stmtUses (v : String) : Stmt → Bool
  | .let_ n _ e | .var_ n _ e => n == v || uses v e
  | .declare n _ => n == v
  | .assign ts => ts.any fun (n, e) => n == v || uses v e
  | .match_ sc _ arms d =>
    uses v sc || arms.any (fun | .mk _ bs b => bs.any (·.2 == v) || blockUses v b)
      || (d.map (blockUses v)).getD false
  | .if_ c t e => uses v c || blockUses v t || blockUses v e
  | .loop b => blockUses v b
  | .return_ e => uses v e
  | .continue_ | .unreachable_ => false

partial def blockUses (v : String) (b : List Stmt) : Bool := b.any (stmtUses v)
end

/-- Whether `v` occurs in a lambda inside `e`. -/
partial def inLambda (v : String) : Expr → Bool
  | .lambda _ _ b => blockUses v b
  | .call _ as | .prim _ as => as.any (inLambda v)
  | .apply f as => inLambda v f || as.any (inLambda v)
  | .field e _ => inLambda v e
  | .construct _ _ as => as.any (inLambda v ·.2)
  | _ => false

/-- Every occurrence of `v` in `e` is the first argument of a read in `bs`. -/
partial def borrowsOnlyIn (bs : List IR.Prim) (v : String) : Expr → Bool
  | .var n => n != v
  | .lit _ => true
  | .prim op as@(a :: rest) =>
    if isVar v a && bs.contains op then rest.all (borrowsOnlyIn bs v) else as.all (borrowsOnlyIn bs v)
  | .prim _ [] => true
  | .call _ as => as.all (borrowsOnlyIn bs v)
  | .apply f as => borrowsOnlyIn bs v f && as.all (borrowsOnlyIn bs v)
  | .field e _ => borrowsOnlyIn bs v e
  | .construct _ _ as => as.all (borrowsOnlyIn bs v ·.2)
  | .lambda _ _ b => !blockUses v b

/-- The in-place form of an update (`ownedOp`). Appending one element is a push. -/
partial def toOwned : Expr → Expr
  | .prim .list_append [a, .prim .list_cons [x, .prim .list_nil []]] => .prim .array_push_owned [a, x]
  | .prim .panic_unless [ok, msg, e] => .prim .panic_unless [ok, msg, toOwned e]
  | .prim op as => .prim ((ownedOp op).getD op) as
  | e => e

/-! ## Loop variables -/

/-- Whether every use of `v` in `b` is allowed for a loop variable, and
whether there is an update: each use is an update `v := upd v …` (in an
`assign` whose other right-hand sides do not mention `v`), a read `rd v e`
that keeps nothing, or inside a `return`; `v` is not in a lambda, rebound,
stored or bound to another name. `upd v e`: `e` is an update of `v` that may
be done in place; `rd v e`: `e` reads `v` without keeping it. -/
partial def loopOkWith (upd rd : String → Expr → Bool) (v : String) (b : List Stmt) : Option Bool :=
  b.foldlM (init := false) fun u st => match st with
    | .let_ n _ e => if n != v && rd v e then some u else none
    | .var_ _ _ e => if rd v e then some u else none
    | .declare n _ => if n != v then some u else none
    | .assign ts =>
      match ts.find? (·.1 == v) with
      | some (_, e) =>
        if upd v e && ts.all (fun (n, e) => n == v || !uses v e) then some true else none
      | none => if ts.all (rd v ·.2) then some u else none
    | .match_ sc _ arms d => do
      unless rd v sc do none
      let mut u := u
      for arm in arms do
        let .mk _ bs body := arm
        if bs.any (·.2 == v) then none
        u := u || (← loopOkWith upd rd v body)
      if let some d := d then u := u || (← loopOkWith upd rd v d)
      return u
    | .if_ c t e => do
      unless rd v c do none
      return u || (← loopOkWith upd rd v t) || (← loopOkWith upd rd v e)
    | .loop body => return u || (← loopOkWith upd rd v body)
    | .return_ e => if inLambda v e then none else some u
    | .continue_ | .unreachable_ => some u

/-- The `var_`s of list or array type in `b`, outside lambdas. -/
partial def seqVars (b : List Stmt) : List String :=
  b.flatMap fun
    | .var_ n t _ => if isSeq t then [n] else []
    | .match_ _ _ arms d => arms.flatMap (fun | .mk _ _ body => seqVars body) ++ (d.map seqVars).getD []
    | .if_ _ t e => seqVars t ++ seqVars e
    | .loop body => seqVars body
    | _ => []

/-! ## Fold accumulators -/

def isEmptySeq : Expr → Bool
  | .prim .array_empty _ | .prim .list_nil [] => true
  | _ => false

/-- How a kind of accumulator is updated in place: `upd acc e` (an update
with an in-place form), `rd acc e` (reads that keep nothing), `conv` (the
in-place form of an update) and `fresh e` (for a `return e` that starts
over: `e` in its private form, when nothing else can hold it). -/
structure Kind where
  upd : String → Expr → Bool
  rd : String → Expr → Bool
  conv : Expr → Expr
  fresh : Expr → Option Expr

/-- Whether `b`, the body of a fold's function, may own its accumulator
`acc`; and `b` with its returns rewritten. -/
partial def foldBody (k : Kind) (acc : String) (b : List Stmt) : Option (List Stmt) :=
  b.mapM fun st => match st with
    | .let_ n t e => if n != acc && k.rd acc e then some (.let_ n t e) else none
    | .return_ e =>
      if isVar acc e then some st
      else if k.upd acc e then some (.return_ (k.conv e))
      else (k.fresh e).map .return_  -- else another value, which something else may hold
    | .if_ c t e => do
      unless k.rd acc c do none
      return .if_ c (← foldBody k acc t) (← foldBody k acc e)
    | .match_ sc ty arms d => do
      unless k.rd acc sc do none
      let arms ← arms.mapM fun | .mk c bs body => do
        if bs.any (·.2 == acc) then none
        return .mk c bs (← foldBody k acc body)
      let d ← d.mapM (foldBody k acc)
      return .match_ sc ty arms d
    | .unreachable_ => some st
    | _ => none

/-- Whether `b` returns through an update of `acc` somewhere (else there is
nothing to gain). -/
partial def updatesIn (k : Kind) (acc : String) (b : List Stmt) : Bool :=
  b.any fun
    | .return_ e => k.upd acc e
    | .if_ _ t e => updatesIn k acc t || updatesIn k acc e
    | .match_ _ _ arms d =>
      arms.any (fun | .mk _ _ body => updatesIn k acc body) || (d.map (updatesIn k acc)).getD false
    | _ => false

/-! ## Lists built by `::`

`x :: acc` puts `x` in front: on a host array that copies the array, so a
loop that builds a list with `::` (and reverses it at the end, the usual
accumulator) is quadratic. A list variable that is only consed onto, and
otherwise only read for its length, holds instead a private array of its
elements in reverse order (a builder), on which `x :: v` is a push. It gets
a reversed copy on entry or at its `var_` (`list_rev_own`); a `return` reads
it as a list with `list_unrev` (a reversed copy), and `v.reverse` there is
the builder itself (`array_freeze`: a tuple in Python). A fold whose
function only conses onto its accumulator is handled the same way. -/

/-- Reads of a builder that do not depend on its order. -/
def revBorrows : List IR.Prim := [.list_length, .array_size, .list_is_empty]

def revReads (v : String) (e : Expr) : Bool := borrowsOnlyIn revBorrows v e

/-- `as` with its one argument `list_rev_own (.var v)` (and no other
mention of `v`) replaced by `v` itself. -/
def stripRevArg (v : String) (as : List Expr) : Option (List Expr) :=
  let isRev : Expr → Bool
    | .prim .list_rev_own [.var n] => n == v
    | _ => false
  if as.countP isRev == 1 && as.all (fun a => isRev a || !uses v a) then
    some (as.map fun a => if isRev a then .var v else a)
  else none

/-- A list that something builds onto a builder of `v`: `list_unrev (g …
(list_rev_own v) …)`, where `g` is a fold whose function only conses onto
its accumulator (`ownFold`) or a function that takes and returns a builder
(`builderCalls`). With `v` itself a builder, `g` can build onto it in place:
the result, without `list_unrev`. A fold or `for` loop nested in another,
and folding onto the outer one's accumulator, is this. -/
def revBuildOnto (v : String) : Expr → Option Expr
  | .prim .list_unrev [.prim op as] =>
    if op == .list_foldl || op == .array_foldl then (stripRevArg v as).map (.prim op) else none
  | .prim .list_unrev [.call g as] => (stripRevArg v as).map (.call g)
  | _ => none

/-- `e` is `x :: v`, `x` only reading `v`, or builds onto `v` (`revBuildOnto`). -/
def isCons (v : String) : Expr → Bool
  | .prim .list_cons [x, .var n] => n == v && revReads v x
  | e => (revBuildOnto v e).isSome

/-- The variable a `revBuildOnto` builds onto. -/
def revBuildVar : Expr → Option String
  | .prim .list_unrev [.prim _ as] | .prim .list_unrev [.call _ as] =>
    as.findSome? fun | .prim .list_rev_own [.var n] => some n | _ => none
  | _ => none

def consToPush : Expr → Expr
  | .prim .list_cons [x, a] => .prim .array_push_owned [a, x]
  | e => match revBuildVar e with
    | some v => (revBuildOnto v e).getD e
    | none => e

/-- A builder holding the elements of `e` in reverse. -/
def revOwn (e : Expr) : Expr :=
  if isEmptySeq e then .prim .array_own [e] else .prim .list_rev_own [e]

def conses : Kind where
  upd := isCons
  rd := revReads
  conv := consToPush
  fresh e := if isEmptySeq e then some (.prim .array_own [e]) else none

/-- `e`, in a `return`, with builder `v` read as the list it holds. -/
partial def unrevIn (v : String) : Expr → Expr
  | .var n => if n == v then .prim .list_unrev [.var n] else .var n
  | .prim op as =>
    match op, as with
    | .list_reverse, [.var n] =>
      if n == v then .prim .array_freeze [.var n] else .prim op as
    | _, .var n :: rest =>
      if n == v && revBorrows.contains op then .prim op (.var n :: rest.map (unrevIn v))
      else .prim op (as.map (unrevIn v))
    | _, _ => .prim op (as.map (unrevIn v))
  | .call f as => .call f (as.map (unrevIn v))
  | .apply f as => .apply (unrevIn v f) (as.map (unrevIn v))
  | .field e f => .field (unrevIn v e) f
  | .construct t c as => .construct t c (as.map fun (n, e) => (n, unrevIn v e))
  | e => e  -- a literal, or a lambda, which does not mention `v` (`loopOkWith`)

/-- `b` with `v` a builder: its `var_` reversed, `x :: v` a push, and `v` in
a `return` through `unrevIn`. -/
partial def revStmts (v : String) (b : List Stmt) : List Stmt :=
  b.map fun st => match st with
    | .var_ n t e => if n == v then .var_ n t (revOwn e) else st
    | .assign ts => .assign (ts.map fun (n, e) => if n == v then (n, consToPush e) else (n, e))
    | .match_ sc t arms d =>
      .match_ sc t (arms.map fun | .mk c bs body => .mk c bs (revStmts v body)) (d.map (revStmts v))
    | .if_ c t e => .if_ c (revStmts v t) (revStmts v e)
    | .loop body => .loop (revStmts v body)
    | .return_ e => .return_ (unrevIn v e)
    | st => st

mutual
/-- `let r := v` just before an assignment to `v` that reads `r`, `r` not
used after it: the assignment reads `v` instead (its right-hand sides are
evaluated before it assigns): a loop that conses onto its own result and
binds it first (`let r := result; result := x :: r`). -/
partial def dropAliases (v : String) : List Stmt → List Stmt
  | [] => []
  | st :: rest =>
    match st, rest with
    | .let_ r _ (.var n), .assign ts :: rest' =>
      if n == v && r != v && ts.any (·.1 == v) && !blockUses r rest' then
        let ren := renameExpr fun x => if x == r then v else x
        .assign (ts.map fun (m, e) => (m, ren e)) :: dropAliases v rest'
      else dropAliasesStmt v st :: dropAliases v rest
    | _, _ => dropAliasesStmt v st :: dropAliases v rest

partial def dropAliasesStmt (v : String) : Stmt → Stmt
  | .match_ sc t arms d =>
    .match_ sc t (arms.map fun | .mk c bs body => .mk c bs (dropAliases v body)) (d.map (dropAliases v))
  | .if_ c t e => .if_ c (dropAliases v t) (dropAliases v e)
  | .loop body => .loop (dropAliases v body)
  | st => st
end

def isList : Ty → Bool
  | .list _ => true
  | _ => false

def consVars (f : FnDecl) : FnDecl := Id.run do
  let mut body := f.body
  let mut entry : List (String × Expr) := []
  for (p, t) in f.params do
    if isList t then
      let b := dropAliases p body
      if loopOkWith isCons revReads p b == some true then
        body := revStmts p b
        entry := entry ++ [(p, revOwn (.var p))]
  for v in seqVars body do
    let b := dropAliases v body
    if loopOkWith isCons revReads v b == some true then
      body := revStmts v b
  return { f with body := if entry.isEmpty then body else .assign entry :: body }

/-! ## Strings built by `push` and `++`

A host string cannot change, so `s.push c` and `s ++ t` copy `s`, and a loop
that builds a string one piece at a time is quadratic (Java, Go, Ruby and
Python; JavaScript's strings are ropes). A string variable that is only
appended to, and not otherwise read before a `return`, becomes a builder
(`Ty.strBuf`: Java's `StringBuilder`, Go's `strings.Builder`, a mutable Ruby
`String`, a Python list of pieces) through `strbuf_of`, `strbuf_push` and
`strbuf_append`, and `strbuf_str` where a `return` reads it. A parameter
gets a builder of its own, a new local. -/

def isStrUpdate (v : String) : Expr → Bool
  | .prim op [.var n, x] => n == v && (op == .string_push || op == .string_append) && !uses v x
  | _ => false

def noReads (v : String) (e : Expr) : Bool := !uses v e

def toStrBuf : Expr → Expr
  | .prim .string_push as => .prim .strbuf_push as
  | .prim .string_append as => .prim .strbuf_append as
  | e => e

def strings : Kind where
  upd := isStrUpdate
  rd := noReads
  conv := toStrBuf
  fresh
    | e@(.lit (.str _)) => some (.prim .strbuf_of [e])
    | _ => none

/-- `e` with `v` replaced by `r`. `v` is in no lambda (`loopOkWith`). -/
partial def replaceVar (v : String) (r : Expr) : Expr → Expr
  | .var n => if n == v then r else .var n
  | .prim op as => .prim op (as.map (replaceVar v r))
  | .call f as => .call f (as.map (replaceVar v r))
  | .apply f as => .apply (replaceVar v r f) (as.map (replaceVar v r))
  | .field e f => .field (replaceVar v r e) f
  | .construct t c as => .construct t c (as.map fun (n, e) => (n, replaceVar v r e))
  | e => e

/-- `b` with `v` a builder (as `revStmts`). -/
partial def strStmts (v : String) (b : List Stmt) : List Stmt :=
  b.map fun st => match st with
    | .var_ n t e => if n == v then .var_ n .strBuf (.prim .strbuf_of [e]) else .var_ n t e
    | .assign ts => .assign (ts.map fun (n, e) => if n == v then (n, toStrBuf e) else (n, e))
    | .match_ sc t arms d =>
      .match_ sc t (arms.map fun | .mk c bs body => .mk c bs (strStmts v body)) (d.map (strStmts v))
    | .if_ c t e => .if_ c (strStmts v t) (strStmts v e)
    | .loop body => .loop (strStmts v body)
    | .return_ e => .return_ (replaceVar v (.prim .strbuf_str [.var v]) e)
    | st => st

/-- The `var_`s of string type in `b`, outside lambdas. -/
partial def strVarsOf (b : List Stmt) : List String :=
  b.flatMap fun
    | .var_ n .string _ => [n]
    | .match_ _ _ arms d => arms.flatMap (fun | .mk _ _ body => strVarsOf body) ++ (d.map strVarsOf).getD []
    | .if_ _ t e => strVarsOf t ++ strVarsOf e
    | .loop body => strVarsOf body
    | _ => []

def strVars (f : FnDecl) : FnDecl := Id.run do
  let mut body := f.body
  let mut entry : List Stmt := []
  let mut used := localsOfBlock (f.params.map (·.1)).toArray f.body
  for (p, t) in f.params do
    if t == .string && loopOkWith isStrUpdate noReads p body == some true then
      let mut b := p ++ "Buf"
      let mut k := 2
      while used.contains b do
        b := p ++ s!"Buf{k}"
        k := k + 1
      used := used.push b
      let b' := b
      body := strStmts b' (renameBlock (fun x => if x == p then b' else x) body)
      entry := entry ++ [.var_ b' .strBuf (.prim .strbuf_of [.var p])]
  for v in strVarsOf body do
    if loopOkWith isStrUpdate noReads v body == some true then
      body := strStmts v body
  return { f with body := entry ++ body }

/-! ## Folds -/

/-- Which kinds of variable the pass makes builders of, per language (lists
built by `::` always). -/
structure Langs where
  strings : Bool
  /-- Lists built by `::` too (not where a list is the IR's own cons cells: Ruby). -/
  lists : Bool := true

/-- The folds. They read their list (third argument) element by element. -/
def isFold (op : IR.Prim) : Bool := op == .list_foldl || op == .array_foldl

def ownFold (l : Langs) : Expr → Expr
  | e@(.prim op (.lambda ps@((acc, t) :: rest) r body :: init :: more)) =>
    if !isFold op then e
    else if l.lists && isList t && updatesIn conses acc body then
      match foldBody conses acc body with
      | some body => .prim .list_unrev [.prim op (.lambda ps r body :: revOwn init :: more)]
      | none => e
    else if l.strings && t == .string && updatesIn strings acc body then
      match foldBody strings acc body with
      | some body =>
        .prim .strbuf_str [.prim op (.lambda ((acc, .strBuf) :: rest) .strBuf body ::
          .prim .strbuf_of [init] :: more)]
      | none => e
    else e
  | e => e

/-- `(xs.foldl (fun acc x => x :: acc) []).reverse` is the builder itself. -/
def unrevReverse : Expr → Expr
  | .prim .list_reverse [.prim .list_unrev [b]] => .prim .array_freeze [b]
  | e => e

/-- Variables mentioned in `e`, at any depth. -/
partial def varsOf (e : Expr) : List String :=
  match e with
  | .var n => [n]
  | .lit _ => []
  | .call _ as | .prim _ as => as.flatMap varsOf
  | .apply f as => varsOf f ++ as.flatMap varsOf
  | .field e _ => varsOf e
  | .construct _ _ as => as.flatMap (varsOf ·.2)
  | .lambda ps _ b =>
    let bound := ps.map (·.1)
    (stmtsVars b).filter (!bound.contains ·)
where
  stmtsVars (b : List Stmt) : List String :=
    let bound := (boundIn b).toList
    let vs := b.flatMap fun
      | .let_ _ _ e | .var_ _ _ e | .return_ e => varsOf e
      | .assign ts => ts.flatMap (fun (n, e) => n :: varsOf e)
      | .match_ sc _ arms d =>
        varsOf sc ++ arms.flatMap (fun | .mk _ bs body => (stmtsVars body).filter (fun x => !bs.any (·.2 == x)))
          ++ (d.map stmtsVars).getD []
      | .if_ c t e => varsOf c ++ stmtsVars t ++ stmtsVars e
      | .loop body => stmtsVars body
      | _ => []
    vs.filter (!bound.contains ·)

/-- `e` with every `.var v` (inside lambdas too) replaced by `r`. -/
partial def replaceDeep (v : String) (r : Expr) (e : Expr) : Expr :=
  match e with
  | .var n => if n == v then r else e
  | .prim op as => .prim op (as.map (replaceDeep v r))
  | .call f as => .call f (as.map (replaceDeep v r))
  | .apply f as => .apply (replaceDeep v r f) (as.map (replaceDeep v r))
  | .field e f => .field (replaceDeep v r e) f
  | .construct t c as => .construct t c (as.map fun (n, e) => (n, replaceDeep v r e))
  | .lambda ps rt b => .lambda ps rt (mapExprs (replaceDeep v r) b)
  | e => e

/-- Whether `v`'s one use in `e` is as the function of a fold. -/
partial def foldFnUse (v : String) (e : Expr) : Bool :=
  match e with
  | .prim op as@(.var n :: _) => (isFold op && n == v) || as.any (foldFnUse v)
  | .prim _ as | .call _ as => as.any (foldFnUse v)
  | .apply f as => foldFnUse v f || as.any (foldFnUse v)
  | .field e _ => foldFnUse v e
  | .construct _ _ as => as.any (foldFnUse v ·.2)
  | .lambda _ _ b => blockFoldFnUse v b
  | _ => false
where
  blockFoldFnUse (v : String) (b : List Stmt) : Bool :=
    b.any fun
      | .let_ _ _ e | .var_ _ _ e | .return_ e => foldFnUse v e
      | .assign ts => ts.any (foldFnUse v ·.2)
      | .match_ sc _ arms d =>
        foldFnUse v sc || arms.any (fun | .mk _ _ body => blockFoldFnUse v body) || (d.map (blockFoldFnUse v)).getD false
      | .if_ c t e => foldFnUse v c || blockFoldFnUse v t || blockFoldFnUse v e
      | .loop body => blockFoldFnUse v body
      | _ => false

/-- A fold's function that Lean's compiler bound outside the code using it
(a closed lambda, hoisted out of an outer fold's function: `let f := fun
acc x => x :: acc; xss.foldl (fun acc xs => xs.foldl f acc) []`), and used
nowhere else: put back in the fold, where `ownFold` sees it. It captures
nothing, so it means the same there. -/
partial def inlineFoldFns : List Stmt → List Stmt
  | [] => []
  | st@(.let_ f _ lam@(.lambda ..)) :: rest =>
    let uses := (varsOf.stmtsVars rest).countP (· == f)
    if varsOf lam == [] && uses == 1 && foldFnUse.blockFoldFnUse f rest then
      inlineFoldFns (mapExprs (replaceDeep f lam) rest)
    else st :: inlineFoldFns rest
  | .if_ c t e :: rest => .if_ c (inlineFoldFns t) (inlineFoldFns e) :: inlineFoldFns rest
  | .match_ sc ty arms d :: rest =>
    .match_ sc ty (arms.map fun | .mk c bs body => .mk c bs (inlineFoldFns body)) (d.map inlineFoldFns)
      :: inlineFoldFns rest
  | .loop body :: rest => .loop (inlineFoldFns body) :: inlineFoldFns rest
  | st :: rest => st :: inlineFoldFns rest

/-! ### A list in a pair

`es.foldl (fun (s, out) e => (step s e, (fx e).foldl (fun acc x => x :: acc) out)) (s, [])`:
the accumulator is a pair, one component of which is only built up. That
component is a builder inside the fold, and the code after it reads it
through `list_unrev`. Only when the fold's result is bound by a `let` that
nothing reads but the two projections (`let (s', out) := …`). -/

def projOp (k : Nat) : IR.Prim := if k == 0 then .prod_fst else .prod_snd

/-- The leading `let n := prod_fst/snd p` of `b`, and the rest. -/
partial def projLets (p : String) : List Stmt → List (String × Nat) × List Stmt
  | st@(.let_ n _ (.prim op [.var q])) :: rest =>
    if q == p && (op == .prod_fst || op == .prod_snd) then
      let (ls, r) := projLets p rest
      ((n, if op == .prod_fst then 0 else 1) :: ls, r)
    else ([], st :: rest)
  | b => ([], b)

/-- A pair with component `k` replaced by `f` of it, when `e` is `prod_mk`. -/
def mapComp (k : Nat) (f : Expr → Option Expr) : Expr → Option Expr
  | .prim .prod_mk [a, b] =>
    if k == 0 then (f a).map fun a => .prim .prod_mk [a, b]
    else (f b).map fun b => .prim .prod_mk [a, b]
  | _ => none

/-- The fold `e` with component `k` of its pair accumulator a builder,
when its function allows it: the new fold. -/
def pairFold? (e : Expr) : Option (Nat × Expr) := do
  let .prim op (.lambda ps@((acc, .prod ta tb) :: _) r body :: init :: more) := e | none
  unless isFold op do none
  let (lets, rest) := projLets acc body
  if blockUses acc rest then none
  let k ← [0, 1].find? fun k => isList (if k == 0 then ta else tb) && (lets.filter (·.2 == k)).length == 1
  let some (c, _) := lets.find? (·.2 == k) | none
  let comp (u : Expr) : Option Expr :=
    if isVar c u then some u else if isCons c u then some (consToPush u) else none
  -- the other component and everything else only read the builder
  -- for its length (`revReads`), and each return is a `prod_mk`
  let kind : Kind := {
    upd := fun c e => match e with
      | .prim .prod_mk [a, b] =>
        let (x, y) := if k == 0 then (a, b) else (b, a)
        revReads c y && (isVar c x || isCons c x)
      | _ => false
    rd := revReads
    conv := fun e => (mapComp k comp e).getD e
    fresh := fun e => mapComp k (fun x => if isEmptySeq x then some (.prim .array_own [x]) else none) e }
  unless updatesIn kind c rest do none
  let rest ← foldBody kind c rest
  let init ← mapComp k (fun x => some (revOwn x)) init
  return (k, .prim op (.lambda ps r (lets.map (fun (n, j) =>
    .let_ n (if j == 0 then ta else tb) (.prim (projOp j) [.var acc])) ++ rest) :: init :: more))

/-- `b` with `prod_k r` read through `list_unrev`. -/
partial def unrevProj (r : String) (k : Nat) (e : Expr) : Expr :=
  match e with
  | .prim op [.var n] => if n == r && op == projOp k then .prim .list_unrev [e] else e
  | .prim op as => .prim op (as.map (unrevProj r k))
  | .call f as => .call f (as.map (unrevProj r k))
  | .apply f as => .apply (unrevProj r k f) (as.map (unrevProj r k))
  | .field e f => .field (unrevProj r k e) f
  | .construct t c as => .construct t c (as.map fun (n, e) => (n, unrevProj r k e))
  | e => e

/-- Whether `r` is read in `b` only as `prod_fst r` or `prod_snd r`, outside lambdas. -/
partial def projOnly (r : String) (b : List Stmt) : Bool :=
  let ok (e : Expr) : Bool := borrowsOnlyIn [.prod_fst, .prod_snd] r e
  b.all fun
    | .let_ n _ e | .var_ n _ e => n != r && ok e
    | .return_ e => ok e
    | .assign ts => ts.all fun (n, e) => n != r && ok e
    | .match_ sc _ arms d =>
      ok sc && arms.all (fun | .mk _ bs body => !bs.any (·.2 == r) && projOnly r body) && (d.map (projOnly r)).getD true
    | .if_ c t e => ok c && projOnly r t && projOnly r e
    | .loop body => projOnly r body
    | .declare n _ => n != r
    | _ => true

partial def pairFolds : List Stmt → List Stmt
  | [] => []
  | st@(.let_ r t e) :: rest =>
    match pairFold? e with
    | some (k, e') =>
      if projOnly r rest then .let_ r t e' :: pairFolds (mapExprs (unrevProj r k) rest)
      else st :: pairFolds rest
    | none => st :: pairFolds rest
  | .if_ c t e :: rest => .if_ c (pairFolds t) (pairFolds e) :: pairFolds rest
  | .match_ sc ty arms d :: rest =>
    .match_ sc ty (arms.map fun | .mk c bs body => .mk c bs (pairFolds body)) (d.map pairFolds)
      :: pairFolds rest
  | .loop body :: rest => .loop (pairFolds body) :: pairFolds rest
  | st :: rest => st :: pairFolds rest

mutual
partial def foldsExpr (l : Langs) (e : Expr) : Expr :=
  let e := match e with
    | .call f as => .call f (as.map (foldsExpr l))
    | .prim op as => .prim op (as.map (foldsExpr l))
    | .apply f as => .apply (foldsExpr l f) (as.map (foldsExpr l))
    | .field e n => .field (foldsExpr l e) n
    | .construct t c as => .construct t c (as.map fun (n, e) => (n, foldsExpr l e))
    | .lambda ps r b => .lambda ps r (foldsBlock l b)
    | e => e
  unrevReverse (ownFold l e)

partial def foldsBlock (l : Langs) (b : List Stmt) : List Stmt :=
  pairFolds (mapExprs (foldsExpr l) (inlineFoldFns b))
end

/-! ## Builders across calls

A `for` loop over a list is a function of its own (Lean's
`List.forIn'.loop` specialisation), called by the loop it is nested in. With
its accumulator a builder (`consVars`), it reversed that accumulator on
entry and on exit: O(size of the accumulator) per call, so a loop nested in
another was O(outer iterations × size), quadratic where Lean is linear. A
function host code does not call (not exported), one of whose list
parameters is a builder that every `return` gives back unchanged
(`return v`), takes and returns that builder instead: its callers pass
`list_rev_own a` and read the result through `list_unrev`, which costs what
the function did before, except where the argument is itself a builder of
the caller's: `v := list_unrev (g … (list_rev_own v) …)` is then an update
of `v` in place (`revBuildOnto`), and `consVars` makes `v` a builder there
too. Repeated until no function changes, so loops nested at any depth share
one builder. -/

/-- The returns of `b` (not those of its lambdas). -/
partial def returnsOf (b : List Stmt) : List Expr :=
  b.flatMap fun
    | .return_ e => [e]
    | .if_ _ t e => returnsOf t ++ returnsOf e
    | .match_ _ _ arms d => arms.flatMap (fun | .mk _ _ body => returnsOf body) ++ (d.map returnsOf).getD []
    | .loop body => returnsOf body
    | _ => []

partial def mapReturns (f : Expr → Expr) (b : List Stmt) : List Stmt :=
  b.map fun
    | .return_ e => .return_ (f e)
    | .if_ c t e => .if_ c (mapReturns f t) (mapReturns f e)
    | .match_ sc ty arms d =>
      .match_ sc ty (arms.map fun | .mk c bs body => .mk c bs (mapReturns f body)) (d.map (mapReturns f))
    | .loop body => .loop (mapReturns f body)
    | st => st

/-- `f` in the builder convention for its parameter `v` (the index of `v`),
when `consVars` made `v` a builder (an entry `v := list_rev_own v`) that
every `return` gives back (`list_unrev v`): without the entry, returning
the builder itself. -/
def builderParam? (f : FnDecl) : Option (Nat × FnDecl) := do
  if f.exported then none
  let .assign entry :: rest := f.body | none
  let rets := returnsOf rest
  if rets.isEmpty then none
  let isRevOwn (p : String) : Expr → Bool
    | .prim .list_rev_own [.var n] => n == p
    | _ => false
  let isUnrev (p : String) : Expr → Bool
    | .prim .list_unrev [.var n] => n == p
    | _ => false
  let found := f.params.zipIdx.findSome? fun ((p, t), i) =>
    if !isList t then none
    else if !entry.any (fun (n, e) => n == p && isRevOwn p e) then none
    else if rets.all (isUnrev p) then some (i, p) else none
  let (i, p) ← found
  let entry := entry.filter (·.1 != p)
  let body := mapReturns (fun e => if isUnrev p e then .var p else e) rest
  return (i, { f with body := if entry.isEmpty then body else .assign entry :: body })

mutual
/-- Every call of a function in `conv` (its builder parameter's index)
passes a builder there and reads its result as a list. -/
partial def builderCallsE (conv : Std.HashMap Lean.Name Nat) : Expr → Expr
  | .call g as =>
    let as := as.map (builderCallsE conv)
    match conv[g]? with
    | some i => .prim .list_unrev [.call g (as.zipIdx.map fun (a, j) => if j == i then revOwn a else a)]
    | none => .call g as
  | .prim op as => .prim op (as.map (builderCallsE conv))
  | .apply f as => .apply (builderCallsE conv f) (as.map (builderCallsE conv))
  | .field e n => .field (builderCallsE conv e) n
  | .construct t c as => .construct t c (as.map fun (n, e) => (n, builderCallsE conv e))
  | .lambda ps r b => .lambda ps r (builderCallsB conv b)
  | e => e

partial def builderCallsB (conv : Std.HashMap Lean.Name Nat) (b : List Stmt) : List Stmt :=
  mapExprs (builderCallsE conv) b
end

/-- `builderParam?` on every function it applies to, and `consVars` again
on the callers, until nothing changes (at most `fuel` rounds). -/
def builderCalls (mods : Array Module) (fuel : Nat := 8) : Array Module := Id.run do
  let mut mods := mods
  for _ in [0:fuel] do
    let mut conv : Std.HashMap Lean.Name Nat := {}
    let mut out := #[]
    for m in mods do
      let mut fns : List FnDecl := []
      for f in m.fns do
        match builderParam? f with
        | some (i, f') => conv := conv.insert f.name i; fns := fns ++ [f']
        | none => fns := fns ++ [f]
      out := out.push { m with fns := fns }
    if conv.isEmpty then break
    let conv' := conv
    let step (f : FnDecl) : FnDecl := consVars { f with body := builderCallsB conv' f.body }
    mods := out.map fun m => { m with fns := m.fns.map step }
  return mods

/-- The pass. Lists built by `::`: TypeScript, Ruby, Java, Go and Python;
strings (`l.strings`): Java, Go, Ruby and Python. -/
def inPlace (l : Langs) (mods : Array Module) : Array Module :=
  let mods := if l.lists then builderCalls (mods.map fun m => { m with fns := m.fns.map consVars }) else mods
  mods.map fun m => { m with fns := m.fns.map fun f =>
    let f := if l.strings then strVars f else f
    { f with body := foldsBlock l f.body } }

end Leanto.IR.InPlace
