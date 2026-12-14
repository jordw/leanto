import Leanto.IR

/-!
# Cost lint: Lean source that is itself superlinear

`docs/costs.md` lists what each primitive costs in each language, and the
perf lane (`tests/perf/`) checks generated code does not grow faster than
the Lean it came from. This lint is the other half: it works on the Core
IR after lowering (`Leanto.IR.Module`, typed `Prim`s, loops made from
tail recursion, folds as primitives with lambdas), and flags Lean source
that is *itself* accidentally superlinear — the same quadratic in Lean,
so generation can only faithfully reproduce it — at `leanto gen` time:

1. `append`: appending at the end of a list/array/string that a loop,
   fold or recursion is building (`xs ++ [x]`, `acc ++ x`): each append
   copies the prefix built so far.
2. `index`: indexing a list by a varying index inside a loop, fold or
   recursion (`xs[i]!`): each lookup walks from the head.
3. `scan`: rescanning a list (`List.length`/`contains`/`elem`) on every
   iteration of a loop, fold or recursion over that list (or over a
   list that does not shrink): each iteration walks the whole list.
4. `copy` (checked on the IR after the ownership passes,
   `Leanto/Own.lean`/`Leanto/InPlace.lean`, which `leanto gen` runs per
   language): an array update, or a map `alter`/`modify`, inside a loop
   that is still the copying primitive (`array_push`, not
   `array_push_owned`): a copy per iteration because uniqueness could
   not be proved.
5. `exponential`: a function that calls itself at least twice along one
   path on arguments that only shrink by a constant (`fib`-style tree
   recursion), with no memoisation.

The lint only reads the IR: it never changes a module, so generated
code is byte-identical with or without it. Each hit is one warning per
(function, pattern), located at the function's declaration, naming the
cheaper alternative and how to opt out: `@[leanto_cost_lint "<reason>"]`
on the declaration (a reason string is required, so a justified
quadratic is documented, not silenced). `leanto gen --cost-lint=error`
makes the warnings errors (exit 1, nothing written);
`--cost-lint=off` disables the lint. Library code (the `Lean` IR
module: `Init`/`Std`/`Lean`/`Leanto` definitions) and machine helpers
(`f.loop`, `f.rec`, boxed copies) are not linted under their own names;
a boxed copy is attributed to the function it copies, so one opt-out on
the source function covers its copies.

Precision over recall: a hit needs the same variable on both sides of
the pattern (the loop-assigned accumulator and the append, the varying
index and the list), a known list/array/string type for the appended
value, or (for `exponential`) two call sites whose arguments are bound
by a subtraction of a constant. A single append/index/scan outside a
loop is linear and never flagged.
-/

namespace Leanto.IR.CostLint

open Lean (Name)

/-- One lint hit: `kind` is `append`, `index`, `scan`, `copy` or
`exponential`; `msg` is the body (without location/severity prefix). -/
structure Hit where
  name : Name
  kind : String
  loc : Option SourceLoc
  msg : String
  deriving Inhabited

/-- The hit's text at `severity` (`warning` or `error`). -/
def Hit.render (sev : String) (h : Hit) : String :=
  let where_ := match h.loc with
    | some l => s!"{l.file}:{l.line}:{l.col}: "
    | none => ""
  s!"{where_}{sev}: cost lint: {h.msg}"

/-- How to opt out, named in every message. -/
def optOut (fn : Name) : String :=
  s!"To silence a justified case, add `leanto_cost_lint \"<reason>\"` to the `@[...]` attributes of `{fn}` (the reason is required)"

def where_ (fn : Name) : String := s!"`{fn}`"

/-! ## Small helpers over the IR -/

/-- Variables an expression mentions (not looking into lambdas). -/
partial def varsExpr : Expr → Std.HashSet String
  | .var n => {n}
  | .lit _ => {}
  | .call _ as | .prim _ as => as.foldl (fun a e => a.union (varsExpr e)) {}
  | .apply f as => (varsExpr f).union (as.foldl (fun a e => a.union (varsExpr e)) {})
  | .field e _ => varsExpr e
  | .construct _ _ as => as.foldl (fun a (_, e) => a.union (varsExpr e)) {}
  | .lambda .. => {}

/-- Variables assigned in a block (simultaneous assignments, nested
loops and branches included; lambdas not entered). -/
partial def assignedBlock : List Stmt → Std.HashSet String
  | [] => {}
  | st :: rest => (assignedStmt st).union (assignedBlock rest)
where
  assignedStmt : Stmt → Std.HashSet String
    | .assign ts => ts.foldl (init := {}) fun a (n, _) => a.insert n
    | .match_ _ _ arms d =>
      let a := arms.foldl (init := {}) fun a (.mk _ _ b) => a.union (assignedBlock b)
      match d with | some b => a.union (assignedBlock b) | none => a
    | .if_ _ t e => (assignedBlock t).union (assignedBlock e)
    | .loop b => assignedBlock b
    | _ => {}

mutual
partial def defsExpr (m : Std.HashMap String Expr) : Expr → Std.HashMap String Expr
  | .lambda _ _ b => defsBlock m b
  | .call _ as | .prim _ as => as.foldl defsExpr m
  | .apply f as => as.foldl defsExpr (defsExpr m f)
  | .field e _ => defsExpr m e
  | .construct _ _ as => as.foldl (fun a (_, e) => defsExpr a e) m
  | _ => m

partial def defsBlock (m : Std.HashMap String Expr) : List Stmt → Std.HashMap String Expr
  | [] => m
  | st :: rest =>
    let m := match st with
      | .let_ n _ e | .var_ n _ e => (defsExpr m e).insert n e
      | .match_ sc _ arms d =>
        let m := defsExpr m sc
        let m := arms.foldl (fun a (.mk _ _ b) => defsBlock a b) m
        match d with | some b => defsBlock m b | none => m
      | .if_ c t e => defsBlock (defsBlock (defsExpr m c) t) e
      | .loop b => defsBlock m b
      | .assign ts => ts.foldl (fun a (_, e) => defsExpr a e) m
      | .return_ e => defsExpr m e
      | _ => m
    defsBlock m rest
end

/-- The variables behind `e`: those it mentions, expanded through
`let` bindings in `defs` (a `let r := result` is `result` again). -/
def rootsOf (defs : Std.HashMap String Expr) (e : Expr) : Std.HashSet String := Id.run do
  let mut seen : Std.HashSet String := {}
  let mut todo := (varsExpr e).toList
  while !todo.isEmpty do
    let v := todo.head!
    todo := todo.tail!
    if seen.contains v then continue
    seen := seen.insert v
    match defs[v]? with
    | some d => todo := (varsExpr d).toList ++ todo
    | none => pure ()
  return seen

mutual
/-- Variable occurrences in an expression (a lambda's parameters shadow). -/
partial def countVarsExpr (m : Std.HashMap String Nat) : Expr → Std.HashMap String Nat
  | .var n => m.insert n ((m[n]?).getD 0 + 1)
  | .lit _ => m
  | .call _ as | .prim _ as => as.foldl countVarsExpr m
  | .apply f as => as.foldl countVarsExpr (countVarsExpr m f)
  | .field e _ => countVarsExpr m e
  | .construct _ _ as => as.foldl (fun a (_, e) => countVarsExpr a e) m
  | .lambda ps _ b => countVarsBlock true (ps.foldl (fun a (n, _) => a.erase n) m) b

/-- Variable occurrences in a block. -/
partial def countVarsBlock (countReturn : Bool) (m : Std.HashMap String Nat) : List Stmt → Std.HashMap String Nat
  | [] => m
  | st :: rest =>
    let m := match st with
      | .let_ _ _ e | .var_ _ _ e => countVarsExpr m e
      | .return_ e => if countReturn then countVarsExpr m e else m  -- a loop exit reads it once
      | .assign ts => ts.foldl (fun a (_, e) => countVarsExpr a e) m
      | .match_ sc _ arms d =>
        let m := countVarsExpr m sc
        let m := arms.foldl (fun a (.mk _ _ b) => countVarsBlock countReturn a b) m
        match d with | some b => countVarsBlock countReturn m b | none => m
      | .if_ c t e => countVarsBlock countReturn (countVarsBlock countReturn (countVarsExpr m c) t) e
      | .loop b => countVarsBlock countReturn m b
      | _ => m
    countVarsBlock countReturn m rest
end

/-- Self calls in an expression (lambdas not entered). -/
partial def selfCallsExpr (f : Name) : Expr → Nat
  | .call g as => (if g == f then 1 else 0) + as.foldl (fun a e => a + selfCallsExpr f e) 0
  | .prim _ as => as.foldl (fun a e => a + selfCallsExpr f e) 0
  | .apply g as => selfCallsExpr f g + as.foldl (fun a e => a + selfCallsExpr f e) 0
  | .field e _ => selfCallsExpr f e
  | .construct _ _ as => as.foldl (fun a (_, e) => a + selfCallsExpr f e) 0
  | _ => 0

partial def selfCallsBlock (f : Name) : List Stmt → Nat
  | [] => 0
  | st :: rest => selfCallsStmt f st + selfCallsBlock f rest
where
  selfCallsStmt (f : Name) : Stmt → Nat
    | .let_ _ _ e | .var_ _ _ e | .return_ e => selfCallsExpr f e
    | .assign ts => ts.foldl (fun a (_, e) => a + selfCallsExpr f e) 0
    | .match_ sc _ arms d =>
      let a := selfCallsExpr f sc + arms.foldl (fun a (.mk _ _ b) => a + selfCallsBlock f b) 0
      match d with | some b => a + selfCallsBlock f b | none => a
    | .if_ c t e => selfCallsExpr f c + selfCallsBlock f t + selfCallsBlock f e
    | .loop b => selfCallsBlock f b
    | _ => 0

/-- Whether `n` is a machine helper (`f.loop`, `f.rec`, `f.loop2`, …). -/
def isHelper (n : Name) : Bool :=
  match n with
  | .str _ s => s == "loop" || s == "rec" ||
      (s.startsWith "loop" && s.length > 4 && (s.drop 4).all Char.isDigit)
  | _ => false

/-- The source function of a boxed copy (`f._boxed.<shape>`,
`f._at_.g.spec_N`), else `n` itself. -/
def baseFn (n : Name) : Name :=
  let joinNames (cs : List Name) : Name := cs.foldl (· ++ ·) .anonymous
  let cs := n.components
  match cs.findIdx? (· == `_boxed) with
  | some i => if i > 0 then joinNames (cs.take i) else n
  | none =>
    match cs.findIdx? (· == `_at_) with
    | some i => if i > 0 then joinNames (cs.take i) else n
    | none => n

/-- Whether a module is library code leanto inlines (`Lean`: Init, Std,
Lean and leanto's own helpers), whose functions are not the user's. -/
def isLibraryModule (m : Name) : Bool :=
  m == `Lean || [`Init, `Std, `Lean, `Leanto].contains m.getRoot

/-! ## The traversal -/

/-- One repetition context: a `.loop` (its assigned variables), an
iteration primitive's lambda (its accumulator, if any, and the
variables it captures), or nothing yet. -/
structure Rep where
  /-- Variables assigned on every iteration (a loop's), or the fold's
  accumulator (an iteration lambda's first parameter). -/
  assigned : Std.HashSet String
  /-- Variables a fold/iteration lambda captures from outside. -/
  captured : Std.HashSet String := {}
  /-- An iteration lambda's parameters (for a varying index). -/
  lamParams : Std.HashSet String := {}
  /-- Variable occurrences in the loop/lambda body (a string that is
  appended to and also read is copied by every append). -/
  uses : Std.HashMap String Nat := {}
  deriving Inhabited

structure Ctx where
  fn : Name
  /-- The function the hit is attributed to (a boxed copy's source). -/
  disp : Name
  params : Std.HashSet String
  varTy : Std.HashMap String Ty
  defs : Std.HashMap String Expr
  reps : List Rep
  selfRec : Bool
  bodyUses : Std.HashMap String Nat
  hits : Std.HashSet String
  out : Array Hit

/-- Record a hit for `pattern` in this function (once per pattern). -/
def Ctx.hit (c : Ctx) (kind msg : String) (loc : Option SourceLoc) : Ctx :=
  if c.hits.contains kind then c
  else { c with hits := c.hits.insert kind, out := c.out.push { name := c.disp, kind := kind, loc := loc, msg := msg } }

def isContainerTy : Ty → Bool
  | .list _ | .array _ | .string => true
  | _ => false

/-- Whether any root of `e` has a container type in `c.varTy`. -/
def hasContainerTy (c : Ctx) (e : Expr) : Bool :=
  (rootsOf c.defs e).any fun v => (c.varTy[v]?.map isContainerTy).getD false

/-- Whether `e`'s roots meet `s`. -/
def meets (c : Ctx) (s : Std.HashSet String) (e : Expr) : Bool :=
  !((rootsOf c.defs e).inter s).isEmpty

/-- The iteration primitives whose lambda argument runs once per element. -/
def isIterationPrim : Prim → Bool
  | .list_foldl | .list_foldr | .array_foldl | .list_map | .list_map_idx
  | .list_filter | .list_filter_map | .list_filter_map_boxed
  | .list_any | .list_all | .list_find | .list_find_boxed | .list_partition
  | .array_filter | .array_all | .array_any
  | .tmap .foldl | .tmap .set_foldl | .tmap .filter | .tmap .set_filter => true
  | _ => false

/-- Whether a fold's lambda has an accumulator parameter (its first). -/
def hasAcc (op : Prim) : Bool :=
  match op with
  | .list_foldl | .list_foldr | .array_foldl | .tmap .foldl | .tmap .set_foldl => true
  | _ => false

/-- Variables an iteration lambda captures: used in its body, not its
parameters (expanded as written, not through the outer `defs`). -/
partial def capturedOf (ps : List (String × Ty)) (b : List Stmt) : Std.HashSet String :=
  let ps : Std.HashSet String := ps.foldl (init := {}) fun a (n, _) => a.insert n
  (varsBlock b).diff (ps.union (boundIn b))
where
  varsBlock : List Stmt → Std.HashSet String
    | [] => {}
    | st :: rest => (varsStmt st).union (varsBlock rest)
  varsStmt : Stmt → Std.HashSet String
    | .let_ _ _ e | .var_ _ _ e | .return_ e => varsExpr e
    | .assign ts => ts.foldl (fun a (_, e) => a.union (varsExpr e)) {}
    | .match_ sc _ arms d =>
      let a := (varsExpr sc).union (arms.foldl (fun a (.mk _ _ b) => a.union (varsBlock b)) {})
      match d with | some b => a.union (varsBlock b) | none => a
    | .if_ c t e => ((varsExpr c).union (varsBlock t)).union (varsBlock e)
    | .loop b => varsBlock b
    | _ => {}

/-- The append/index/scan checks for one primitive call in context `c`. -/
def checkPrim (c : Ctx) (loc : Option SourceLoc) (op : Prim) (args : List Expr) : Ctx :=
  let fn := where_ c.disp
  let opt := optOut c.disp
  -- in a plain (non-loop) self-recursion the parameters are the iterated values
  let recRep : Rep := { assigned := c.params, uses := c.bodyUses }
  let reps := if c.selfRec && c.reps.isEmpty then [recRep] else c.reps
  -- (1) append at the end of the value being built/iterated
  let isVar : Expr → Bool
    | .var _ => true
    | _ => false
  -- in a plain self-recursion, appending to the end of the recursive call's
  -- result (`f xs ++ [x]`) copies the part built so far once per level
  let selfResult : Expr → Bool
    | .call g _ => g == c.fn
    | .var v => match c.defs[v]? with
      | some (.call g _) => g == c.fn
      | _ => false
    | _ => false
  let c := match op, args with
    | .list_append, first :: _ =>
      if (isVar first && (reps.any fun r => meets c r.assigned first || meets c r.captured first) &&
          hasContainerTy c first) || (c.selfRec && selfResult first) then
        c.hit "append"
          s!"{fn} appends to the end of a list or array (`list_append`) inside a loop, fold or recursion over it: each append copies the part built so far, so building n elements this way is O(n²). Cheaper: cons onto the front (`x :: acc`) and reverse once at the end, or push onto an Array. {opt}" loc
      else c
    | .string_append, first :: _ =>
      -- a string copied per append is one that is also read each
      -- iteration (`s ++ toString s.length`); a string that is only
      -- appended to is linear (a builder, or a lazy rope in TS)
      if isVar first && (reps.any fun r => (meets c r.assigned first || meets c r.captured first) &&
          (rootsOf c.defs first).any fun v => (r.uses[v]?.getD 0) ≥ 2) &&
          hasContainerTy c first then
        c.hit "append"
          s!"{fn} appends to the end of a string (`string_append`) inside a loop, fold or recursion over it: each append copies the part built so far, so building n elements this way is O(n²). Cheaper: build with `String.push`/`++` on a fresh accumulator the analysis can own (a fold's accumulator), which leanto turns into a builder. {opt}" loc
      else c
    | _, _ => c
  -- (1) indexing a list by a varying index (`list_get_bang inst xs i`, `inst` first)
  let c := match op, args with
    | .list_get_bang, _ :: xs :: i :: _ =>
      let inLoop := c.reps.any fun r =>
        (meets c r.assigned i && r.lamParams.isEmpty) ||
          (meets c r.captured xs && meets c r.lamParams i)
      -- the list's (or a root's) type must be a list: arrays index in O(1)
      let isList := (rootsOf c.defs xs).any fun v => (c.varTy[v]? matches some (.list _))
      if inLoop && isList then
        c.hit "index"
          s!"{fn} indexes a list by an index that changes each iteration (`list_get_bang`, as in `xs[i]!`): each lookup walks from the head, so n lookups are O(n²). Cheaper: walk the list once (a fold or match recursion carrying the rest), or convert it to an Array once and index that. {opt}" loc
      else c
    | _, _ => c
  -- (4) rescanning a list inside a loop/fold/recursion
  let scanOp : Option String := match op with
    | .list_length => some "List.length"
    | .list_contains => some "List.contains"
    | .list_elem => some "List.elem"
    | _ => none
  match scanOp, args with
  | some opn, first :: _ =>
    let repeated := reps.any fun r =>
      meets c r.assigned first || meets c r.captured first
    let isList := (rootsOf c.defs first).any fun v => (c.varTy[v]? matches some (.list _))
    if repeated && isList then
      c.hit "scan"
        s!"{fn} rescans a list with `{opn}` on every iteration of a loop, fold or recursion that does not shrink it: each rescan walks the whole list, so n iterations over a list of length n are O(n²). Cheaper: compute the length once before the loop, fold the test into the loop that walks the list, or test membership in a Set/Map built once. {opt}" loc
    else c
  | _, _ => c

mutual
partial def walkBlock (c : Ctx) (loc : Option SourceLoc) : List Stmt → Ctx
  | [] => c
  | st :: rest => walkBlock (walkStmt c loc st) loc rest

partial def walkStmt (c : Ctx) (loc : Option SourceLoc) : Stmt → Ctx
  | .let_ n ty e =>
    let c := walkExpr c loc e
    { c with defs := c.defs.insert n e, varTy := c.varTy.insert n ty }
  | .var_ n ty e =>
    let c := walkExpr c loc e
    { c with defs := c.defs.insert n e, varTy := c.varTy.insert n ty }
  | .declare n ty => { c with varTy := c.varTy.insert n ty }
  | .assign ts => ts.foldl (fun c (_, e) => walkExpr c loc e) c
  | .match_ sc _ arms d =>
    let c := walkExpr c loc sc
    let c := arms.foldl (fun c (.mk _ bs b) =>
      walkBlock { c with defs := bs.foldl (fun m (_, l) => m.erase l) c.defs } loc b) c
    match d with | some b => walkBlock c loc b | none => c
  | .if_ cond t e =>
    let c := walkExpr c loc cond
    walkBlock (walkBlock c loc t) loc e
  | .loop b =>
    let rep : Rep := { assigned := assignedBlock b, uses := countVarsBlock false {} b }
    walkBlock { c with reps := rep :: c.reps } loc b
  | .return_ e => walkExpr c loc e
  | _ => c

partial def walkExpr (c : Ctx) (loc : Option SourceLoc) : Expr → Ctx
  | .prim op args =>
    let c := checkPrim c loc op args
    -- an iteration primitive's lambda runs in a repetition context of its own
    match args with
    | .lambda ps _ b :: _ =>
      if isIterationPrim op then
        let rep : Rep := {
          assigned := if hasAcc op then (match ps.head? with | some (n, _) => ({n} : Std.HashSet String) | none => {}) else {},
          captured := capturedOf ps b,
          lamParams := ps.foldl (init := {}) fun a (n, _) => a.insert n,
          uses := countVarsBlock true {} b }
        let c' := walkBlock { c with reps := [rep], defs := ps.foldl (fun m (n, _) => m.erase n) c.defs, varTy := ps.foldl (fun m (n, t) => m.insert n t) c.varTy } loc b
        args.tail.foldl (fun c e => walkExpr c loc e) { c with out := c'.out, hits := c'.hits }
      else args.foldl (fun c e => walkExpr c loc e) c
    | _ => args.foldl (fun c e => walkExpr c loc e) c
  | .call _ as => as.foldl (fun c e => walkExpr c loc e) c
  | .apply f as => as.foldl (fun c e => walkExpr c loc e) (walkExpr c loc f)
  | .field e _ => walkExpr c loc e
  | .construct _ _ as => as.foldl (fun c (_, e) => walkExpr c loc e) c
  | .lambda ps _ b =>
    -- a lambda passed elsewhere runs when called, not per iteration here
    walkBlock { c with reps := [], selfRec := false, defs := ps.foldl (fun m (n, _) => m.erase n) c.defs, varTy := ps.foldl (fun m (n, t) => m.insert n t) c.varTy } loc b
  | _ => c
end

/-! ## Exponential recursion (pattern 5) -/

/-- Variables bound by subtracting a constant (`let n2 := n - 1`), in
`defs`. -/
def shrunkVars (defs : Std.HashMap String Expr) : Std.HashSet String :=
  defs.fold (init := {}) fun a v e =>
    match e with
    | .prim .nat_sub [_, .lit (.nat _)] | .prim .int_sub [_, .lit (.nat _)] => a.insert v
    | _ => a

/-- Whether a self-call argument shrinks by a constant: it mentions a
shrunk variable, or is itself a subtraction. -/
def shrinksByConstant (shrunk : Std.HashSet String) (e : Expr) : Bool :=
  match e with
  | .prim .nat_sub _ | .prim .int_sub _ => true
  | _ => !((varsExpr e).inter shrunk).isEmpty

/-- The most `f` calls on one path through `b` whose arguments shrink
by a constant (branches take the max, sequence sums; lambdas ignored). -/
partial def shrinkCallsBlock (f : Name) (shrunk : Std.HashSet String) : List Stmt → Nat
  | [] => 0
  | st :: rest => shrinkCallsStmt f shrunk st + shrinkCallsBlock f shrunk rest
where
  shrinkCallsStmt (f : Name) (shrunk : Std.HashSet String) : Stmt → Nat
    | .let_ _ _ e | .var_ _ _ e | .return_ e => shrinkCallsExpr f shrunk e
    | .assign ts => ts.foldl (fun a (_, e) => a + shrinkCallsExpr f shrunk e) 0
    | .match_ sc _ arms d =>
      -- the arms (and a default) are alternatives: take the max, not the sum
      shrinkCallsExpr f shrunk sc +
        max (arms.foldl (fun a (.mk _ _ b) => max a (shrinkCallsBlock f shrunk b)) 0)
          (match d with | some b => shrinkCallsBlock f shrunk b | none => 0)
    | .if_ cond t e => shrinkCallsExpr f shrunk cond +
        max (shrinkCallsBlock f shrunk t) (shrinkCallsBlock f shrunk e)
    | .loop b => shrinkCallsBlock f shrunk b
    | _ => 0
  shrinkCallsExpr (f : Name) (shrunk : Std.HashSet String) : Expr → Nat
    | .call g as => (if g == f && as.any (shrinksByConstant shrunk) then 1 else 0) +
        as.foldl (fun a e => a + shrinkCallsExpr f shrunk e) 0
    | .prim _ as => as.foldl (fun a e => a + shrinkCallsExpr f shrunk e) 0
    | .apply g as => shrinkCallsExpr f shrunk g + as.foldl (fun a e => a + shrinkCallsExpr f shrunk e) 0
    | .field e _ => shrinkCallsExpr f shrunk e
    | .construct _ _ as => as.foldl (fun a (_, e) => a + shrinkCallsExpr f shrunk e) 0
    | _ => 0

/-- The `exponential` hit for `f`, if it calls itself twice or more on
one path on constant-shrunk arguments. -/
def exponentialHit (f : FnDecl) : Option Hit := Id.run do
  let shrunk := shrunkVars (defsBlock {} f.body)
  if shrinkCallsBlock f.name shrunk f.body ≥ 2 then
    let disp := baseFn f.name
    let msg := s!"{where_ disp} calls itself at least twice on one path on arguments that only shrink by a constant (tree recursion in the style of a naive Fibonacci): the number of calls doubles per level, so n levels cost O(2ⁿ). Cheaper: memoise the repeated calls, or thread the last results through a loop (iteration) instead of recursing twice. {optOut disp}"
    return some { name := disp, kind := "exponential", loc := f.source, msg }
  return none

/-! ## Copying updates (pattern 4, after the ownership passes) -/

/-- The copying update primitives: their `_owned` forms (and, for maps,
plain `insert`/`erase`, whose versioned maps make them amortized O(1);
see docs/costs.md) are not here. -/
def isCopyPrim : Prim → Bool
  | .array_push | .array_set | .array_modify | .array_erase_idx_bang
  | .map_alter | .map_alter_boxed | .map_modify => true
  | _ => false

/-- The `copy` check for one primitive call in context `c` (loops and
iteration lambdas only; a single update outside them copies once). -/
partial def containsArrayUpdate : Expr → Bool
  | .prim op as =>
    -- by name for the owned forms: spelling those constructors here would
    -- make tests/prims/check.py read them as produced for every language
    ([.array_push, .array_set, .array_modify].contains op ||
      op.name == "array_push_owned" || op.name == "array_set_owned") ||
      as.any containsArrayUpdate
  | .call _ as => as.any containsArrayUpdate
  | .apply f as => containsArrayUpdate f || as.any containsArrayUpdate
  | .field e _ => containsArrayUpdate e
  | .construct _ _ as => as.any fun (_, e) => containsArrayUpdate e
  | .lambda _ _ b => b.any fun
    | .let_ _ _ e | .var_ _ _ e | .return_ e => containsArrayUpdate e
    | .assign ts => ts.any fun (_, e) => containsArrayUpdate e
    | .match_ sc _ arms d => containsArrayUpdate sc ||
        arms.any (fun (.mk _ _ b) => b.any fun
          | .return_ e => containsArrayUpdate e
          | _ => false) || (d.map fun b => b.any fun
          | .return_ e => containsArrayUpdate e
          | _ => false).getD false
    | _ => false
  | _ => false

def checkCopy (c : Ctx) (loc : Option SourceLoc) (op : Prim) (args : List Expr) : Ctx :=
  -- a map `alter`/`modify` whose function updates an array value copies
  -- that array per call in most languages (docs/costs.md); one acting
  -- on scalars rides the versioned map and is amortized O(1)
  let mapCopy := match op with
    | .map_alter | .map_alter_boxed | .map_modify => args.any containsArrayUpdate
    | .array_push | .array_set | .array_modify | .array_erase_idx_bang => true
    | _ => false
  if mapCopy && (!c.reps.isEmpty || c.selfRec) then
    c.hit "copy"
      s!"{where_ c.disp} updates an array or map inside a loop, fold or recursion with `{op.name}`, but the old value is still reachable afterwards (used again, captured, stored, or passed on), so the ownership analysis could not prove it unique and every iteration copies it: O(n) per iteration. Cheaper: restructure so the old value is dead after the update (thread it through a loop/fold accumulator), so it can be updated in place. {optOut c.disp}" loc
  else c

mutual
partial def walkCopyBlock (c : Ctx) (loc : Option SourceLoc) : List Stmt → Ctx
  | [] => c
  | st :: rest => walkCopyBlock (walkCopyStmt c loc st) loc rest

partial def walkCopyStmt (c : Ctx) (loc : Option SourceLoc) : Stmt → Ctx
  | .let_ _ _ e => walkCopyExpr c loc e
  | .var_ _ _ e => walkCopyExpr c loc e
  | .assign ts => ts.foldl (fun c (_, e) => walkCopyExpr c loc e) c
  | .match_ sc _ arms d =>
    let c := walkCopyExpr c loc sc
    let c := arms.foldl (fun c (.mk _ _ b) => walkCopyBlock c loc b) c
    match d with | some b => walkCopyBlock c loc b | none => c
  | .if_ cond t e => walkCopyBlock (walkCopyBlock (walkCopyExpr c loc cond) loc t) loc e
  | .loop b => walkCopyBlock { c with reps := { assigned := assignedBlock b, uses := countVarsBlock false {} b } :: c.reps } loc b
  | .return_ e => walkCopyExpr c loc e
  | _ => c

partial def walkCopyExpr (c : Ctx) (loc : Option SourceLoc) : Expr → Ctx
  | .prim op args =>
    let c := checkCopy c loc op args
    match args with
    | .lambda ps _ b :: _ =>
      if isIterationPrim op then
        let rep : Rep := {
          assigned := if hasAcc op then (match ps.head? with | some (n, _) => ({n} : Std.HashSet String) | none => {}) else {},
          captured := capturedOf ps b,
          lamParams := ps.foldl (init := {}) fun a (n, _) => a.insert n,
          uses := countVarsBlock true {} b }
        let c' := walkCopyBlock { c with reps := rep :: c.reps } loc b
        args.tail.foldl (fun c e => walkCopyExpr c loc e) { c with out := c'.out, hits := c'.hits }
      else args.foldl (fun c e => walkCopyExpr c loc e) c
    | _ => args.foldl (fun c e => walkCopyExpr c loc e) c
  | .call _ as => as.foldl (fun c e => walkCopyExpr c loc e) c
  | .apply f as => as.foldl (fun c e => walkCopyExpr c loc e) (walkCopyExpr c loc f)
  | .field e _ => walkCopyExpr c loc e
  | .construct _ _ as => as.foldl (fun c (_, e) => walkCopyExpr c loc e) c
  | .lambda _ _ b => walkCopyBlock { c with reps := [], selfRec := false } loc b
  | _ => c
end

/-! ## Entry points -/

/-- The initial context for a function: its parameters' types and its
`let` bindings (for alias expansion). -/
def initCtx (f : FnDecl) : Ctx := {
  fn := f.name
  disp := baseFn f.name
  params := f.params.foldl (init := {}) fun a (n, _) => a.insert n
  varTy := f.params.foldl (init := {}) fun a (n, t) => a.insert n t
  defs := defsBlock {} f.body
  reps := []
  selfRec := selfCallsBlock f.name f.body > 0
  bodyUses := countVarsBlock false {} f.body
  hits := {}
  out := #[] }

/-- Whether `f` is linted at all: not a machine helper, not library code
(its module filters those), and not already opted out with a reason. -/
def lintable (reasons : Std.HashMap Name String) (f : FnDecl) : Bool :=
  !isHelper f.name && !reasons.contains (baseFn f.name)

/-- One hit per (function, pattern), first wins (a boxed copy of a
function repeats its source function's hits). -/
def dedupHits (hits : Array Hit) : Array Hit := Id.run do
  let mut seen : Std.HashSet (Name × String) := {}
  let mut out : Array Hit := #[]
  for h in hits do
    if seen.contains (h.name, h.kind) then continue
    seen := seen.insert (h.name, h.kind)
    out := out.push h
  return out

/-- The append/index/scan/exponential hits in `mods` (the lowered IR,
before the language-specific ownership passes), skipping library
modules, machine helpers and opted-out functions. Sorted by function
name, then pattern, so output is stable. -/
def lint (reasons : Std.HashMap Name String) (mods : Array Module) : Array Hit := Id.run do
  let mut out : Array Hit := #[]
  for m in mods do
    if isLibraryModule m.name then continue
    for f in m.fns do
      if !lintable reasons f then continue
      let c := walkBlock (initCtx f) f.source f.body
      out := out ++ c.out
      match exponentialHit f with
      | some h => if !reasons.contains h.name then out := out.push h
      | none => pure ()
  return dedupHits (out.qsort fun a b =>
    a.name.toString < b.name.toString || (a.name.toString == b.name.toString && a.kind < b.kind))

/-- The `copy` hits in `mods` (the IR after `Leanto.IR.Own.run` and
`Leanto.IR.InPlace.inPlace`, where a remaining copying primitive in a
loop means uniqueness was not proved). Same filtering as `lint`. -/
def lintCopy (reasons : Std.HashMap Name String) (mods : Array Module) : Array Hit := Id.run do
  let mut out : Array Hit := #[]
  for m in mods do
    if isLibraryModule m.name then continue
    for f in m.fns do
      if !lintable reasons f then continue
      let c := walkCopyBlock (initCtx f) f.source f.body
      out := out ++ c.out
  return dedupHits (out.qsort fun a b =>
    a.name.toString < b.name.toString || (a.name.toString == b.name.toString && a.kind < b.kind))

end Leanto.IR.CostLint
