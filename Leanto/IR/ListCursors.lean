import Leanto.IR

/-!
# List cursors as lists (TypeScript)

`IR.cursorize` and the `for` loops of `Lower/Do.lean` walk a sequence `xs` with an
index `i` (`list_done xs (i + k)`, `list_at xs (i + k)`, `list_drop xs (i + k)`,
`i := i + k`): O(1) per step where a list is an array. TypeScript's lists are
linked (`runtime.ts`, "Lists and options"), where reaching position `i` takes `i`
steps. For a `List`-typed `xs`, `run` replaces the index `i` by the list
`c` = `xs.drop i` itself: the same primitives at the offset `k` alone
(`list_at c k`), `c := list_drop c k` for `i := i + k`, and `c := e` where `xs := e`
resets `i` to 0. An index whose uses are anything else, or over an `Array`, is
left alone.
-/

namespace Leanto.IR.ListCursors

open Leanto.IR

/-- The cursor primitives. -/
def cursorOp : Prim → Bool
  | .list_done | .list_at | .list_drop => true
  | _ => false

/-- `index_zero`. -/
def isZero : Expr → Bool
  | .prim .index_zero [] => true
  | _ => false

/-- `i` or `i + k` (a literal `k`): the offset `k`. -/
def offsetOf (i : String) : Expr → Option Nat
  | .var j => if j == i then some 0 else none
  | .prim .index_add [.var j, .lit (.nat k)] => if j == i then some k else none
  | _ => none

mutual
/-- The sequences `i` indexes in `e`, or `none` if `e` uses `i` any other way. -/
partial def seqsE (i : String) : Expr → Option (List String)
  | .var j => if j == i then none else some []
  | .prim op [.var xs, ie] =>
    if cursorOp op && (offsetOf i ie).isSome then some [xs] else
    do let a ← seqsE i (.var xs); let b ← seqsE i ie; some (a ++ b)
  | .prim _ as | .call _ as => seqsEs i as
  | .apply f as => do some ((← seqsE i f) ++ (← seqsEs i as))
  | .field e _ => seqsE i e
  | .construct _ _ fs => seqsEs i (fs.map (·.2))
  | .lambda ps _ b => if ps.any (·.1 == i) then some [] else seqsB i b
  | .lit _ => some []

partial def seqsEs (i : String) (es : List Expr) : Option (List String) :=
  es.foldlM (fun acc e => do some (acc ++ (← seqsE i e))) []

partial def seqsB (i : String) (b : List Stmt) : Option (List String) :=
  b.foldlM (fun acc s => do some (acc ++ (← seqsS i s))) []

partial def seqsS (i : String) : Stmt → Option (List String)
  | .let_ n _ e => if n == i then none else seqsE i e
  | .var_ n t e =>
    if n == i then (if t == .index && isZero e then some [] else none)
    else seqsE i e
  | .declare n _ => if n == i then none else some []
  | .assign ts => ts.foldlM (init := []) fun acc (n, e) =>
    if n == i then
      match e with
      | .prim .index_zero [] => some acc
      | .prim .index_add [.var j, .lit (.nat _)] => if j == i then some acc else none
      | _ => none
    else do some (acc ++ (← seqsE i e))
  | .match_ sc _ arms d => do
    let a ← seqsE i sc
    let b ← arms.foldlM (fun acc (.mk _ bs body) =>
      if bs.any (·.2 == i) then none else do some (acc ++ (← seqsB i body))) []
    let c ← match d with | some db => seqsB i db | none => some []
    some (a ++ b ++ c)
  | .if_ c t e => do some ((← seqsE i c) ++ (← seqsB i t) ++ (← seqsB i e))
  | .loop b => seqsB i b
  | .return_ e => seqsE i e
  | .continue_ | .unreachable_ => some []
end

mutual
/-- Every assignment that resets `i` assigns `xs`, and every assignment to `xs` resets `i`;
`xs` is not rebound. -/
partial def resetsOkB (i xs : String) (b : List Stmt) : Bool :=
  -- a `let xs` before `i`'s declaration in the same block binds the list the index starts on
  -- (both run again together); any other binding of `xs` is a rebinding
  let isDecl : Stmt → Bool
    | .var_ n .index (.prim .index_zero []) => n == i
    | _ => false
  (List.range b.length).zip b |>.all fun (k, s) => match s with
    | .let_ n _ _ => n != xs || (b.drop (k + 1)).any isDecl
    | s => resetsOkS i xs s

partial def resetsOkS (i xs : String) : Stmt → Bool
  | .assign ts =>
    let setsXs := ts.any (·.1 == xs)
    let resets := ts.any fun (n, e) => n == i && isZero e
    setsXs == resets
  | .let_ n _ _ | .var_ n _ _ | .declare n _ => n != xs
  | .match_ _ _ arms d =>
    arms.all (fun (.mk _ bs body) => !bs.any (·.2 == xs) && resetsOkB i xs body) &&
      (match d with | some db => resetsOkB i xs db | none => true)
  | .if_ _ t e => resetsOkB i xs t && resetsOkB i xs e
  | .loop b => resetsOkB i xs b
  | _ => true
end

mutual
/-- `xs` occurs in `e` other than as the sequence of a cursor primitive on `i`. -/
partial def otherUseE (i xs : String) : Expr → Bool
  | .var j => j == xs
  | .prim op [.var ys, ie] =>
    if cursorOp op && (offsetOf i ie).isSome && ys == xs then false
    else otherUseE i xs (.var ys) || otherUseE i xs ie
  | .prim _ as | .call _ as => as.any (otherUseE i xs)
  | .apply f as => otherUseE i xs f || as.any (otherUseE i xs)
  | .field e _ => otherUseE i xs e
  | .construct _ _ fs => fs.any (otherUseE i xs ·.2)
  | .lambda ps _ b => !ps.any (·.1 == xs) && otherUseB i xs b
  | .lit _ => false

partial def otherUseB (i xs : String) (b : List Stmt) : Bool := b.any (otherUseS i xs)

partial def otherUseS (i xs : String) : Stmt → Bool
  | .let_ _ _ e | .var_ _ _ e | .return_ e => otherUseE i xs e
  | .assign ts => ts.any fun (_, e) => otherUseE i xs e
  | .match_ sc _ arms d =>
    otherUseE i xs sc || arms.any (fun (.mk _ _ body) => otherUseB i xs body) ||
      (match d with | some db => otherUseB i xs db | none => false)
  | .if_ c t e => otherUseE i xs c || otherUseB i xs t || otherUseB i xs e
  | .loop b => otherUseB i xs b
  | _ => false
end

mutual
/-- Rewrite the uses of `i` (over `xs`) to the cursor list `c`. -/
partial def rwE (i xs c : String) : Expr → Expr
  | .prim op [.var ys, ie] =>
    match offsetOf i ie with
    | some k => if cursorOp op && ys == xs then .prim op [.var c, .lit (.nat k)]
      else .prim op [rwE i xs c (.var ys), rwE i xs c ie]
    | none => .prim op [rwE i xs c (.var ys), rwE i xs c ie]
  | .prim op as => .prim op (as.map (rwE i xs c))
  | .call f as => .call f (as.map (rwE i xs c))
  | .apply f as => .apply (rwE i xs c f) (as.map (rwE i xs c))
  | .field e f => .field (rwE i xs c e) f
  | .construct t k fs => .construct t k (fs.map fun (n, e) => (n, rwE i xs c e))
  | .lambda ps r b => .lambda ps r (rwB i xs c .unit b)
  | e => e

partial def rwB (i xs c : String) (lt : Ty) (b : List Stmt) : List Stmt := b.map (rwS i xs c lt)

partial def rwS (i xs c : String) (lt : Ty) : Stmt → Stmt
  | .var_ n t e => if n == i then .var_ c lt (.var xs) else .var_ n t (rwE i xs c e)
  | .let_ n t e => .let_ n t (rwE i xs c e)
  | .assign ts =>
    let xsRhs := (ts.lookup xs).map (rwE i xs c)
    .assign (ts.map fun (n, e) =>
      if n == i then
        match e, xsRhs with
        | .prim .index_add [_, .lit (.nat k)], _ => (c, .prim .list_drop [.var c, .lit (.nat k)])
        | _, some r => (c, r)
        | _, none => (c, .var xs)
      else (n, rwE i xs c e))
  | .match_ sc t arms d =>
    .match_ (rwE i xs c sc) t (arms.map fun (.mk k bs body) => .mk k bs (rwB i xs c lt body))
      (d.map (rwB i xs c lt))
  | .if_ cnd t e => .if_ (rwE i xs c cnd) (rwB i xs c lt t) (rwB i xs c lt e)
  | .loop b => .loop (rwB i xs c lt b)
  | .return_ e => .return_ (rwE i xs c e)
  | s => s
end

mutual
/-- The indexes declared in a block (`var_ i .index (index_zero)`). -/
partial def indexVarsB (b : List Stmt) : List String := b.flatMap indexVarsS

partial def indexVarsS : Stmt → List String
  | .var_ n .index (.prim .index_zero []) => [n]
  | .match_ _ _ arms d =>
    arms.flatMap (fun (.mk _ _ body) => indexVarsB body) ++ (match d with | some db => indexVarsB db | none => [])
  | .if_ _ t e => indexVarsB t ++ indexVarsB e
  | .loop b => indexVarsB b
  | _ => []
end

mutual
/-- The declared types of a block's names (lets, vars, declares). -/
partial def tysB (acc : List (String × Ty)) (b : List Stmt) : List (String × Ty) :=
  b.foldl tysS acc

partial def tysS (acc : List (String × Ty)) : Stmt → List (String × Ty)
  | .let_ n t _ | .var_ n t _ | .declare n t => (n, t) :: acc
  | .match_ _ _ arms d =>
    let acc := arms.foldl (fun acc (.mk _ _ body) => tysB acc body) acc
    match d with | some db => tysB acc db | none => acc
  | .if_ _ t e => tysB (tysB acc t) e
  | .loop b => tysB acc b
  | _ => acc
end

mutual
/-- Is `xs` assigned anywhere in the block? -/
partial def assignsB (xs : String) (b : List Stmt) : Bool := b.any (assignsS xs)

partial def assignsS (xs : String) : Stmt → Bool
  | .assign ts => ts.any (·.1 == xs)
  | .match_ _ _ arms d =>
    arms.any (fun (.mk _ _ body) => assignsB xs body) ||
      (match d with | some db => assignsB xs db | none => false)
  | .if_ _ t e => assignsB xs t || assignsB xs e
  | .loop b => assignsB xs b
  | _ => false
end

/-- `f` with each index over a `List` replaced by the list itself (above). -/
def fn (f : FnDecl) : FnDecl := Id.run do
  let mut body := f.body
  let mut used : Std.HashSet String := (localsOfBlock (f.params.map (·.1)).toArray f.body).foldl (·.insert ·) {}
  for i in indexVarsB f.body do
    let some seqs := seqsB i body | continue
    let some xs := seqs.head? | continue
    unless seqs.all (· == xs) do continue
    let tys := tysB f.params.reverse body
    let some (.list t) := tys.lookup xs | continue
    -- other reads of `xs` see the list the cursor started from, unless `xs` is assigned
    unless resetsOkB i xs body && (!otherUseB i xs body || !assignsB xs body) do continue
    let c := firstFree (used.contains ·) s!"{i}Rest" (used.size + 1) 0
    used := used.insert c
    body := rwB i xs c (.list t) body
  return { f with body }

/-! ## Appending one element in a fold

`xs.foldl (fun acc x => acc ++ [e]) init` copies `acc` at every step on linked lists
(O(n²), as in Lean); where `acc` is read nowhere else, the fold conses onto the reversed
list instead and reverses once at the end: `(xs.foldl (fun acc x => e :: acc) init.reverse).reverse`,
the same list. -/

/-- May `v` occur in `e`? (A lambda that does not bind `v` counts as a use: its body is
not searched.) -/
partial def occurs (v : String) : Expr → Bool
  | .var n => n == v
  | .prim _ as | .call _ as => as.any (occurs v)
  | .apply f as => occurs v f || as.any (occurs v)
  | .field e _ => occurs v e
  | .construct _ _ fs => fs.any (occurs v ·.2)
  | .lambda ps _ _ => !ps.any (·.1 == v)
  | .lit _ => false

/-- The folds above rewritten, everywhere in an expression. -/
partial def snocE : Expr → Expr
  | .prim .list_foldl [f@(.lambda [(acc, ta@(.list _)), (x, tx)] r body), init, xs] =>
    match body with
    | [.return_ (.prim .list_append [.var a, .prim .list_cons [e, .prim .list_nil []]])] =>
      if a == acc && !occurs acc e then
        .prim .list_reverse [.prim .list_foldl [.lambda [(acc, ta), (x, tx)] r
          [.return_ (.prim .list_cons [snocE e, .var acc])], .prim .list_reverse [snocE init], snocE xs]]
      else .prim .list_foldl [snocE f, snocE init, snocE xs]
    | _ => .prim .list_foldl [snocE f, snocE init, snocE xs]
  | .prim op as => .prim op (as.map snocE)
  | .call g as => .call g (as.map snocE)
  | .apply g as => .apply (snocE g) (as.map snocE)
  | .field e f => .field (snocE e) f
  | .construct t c fs => .construct t c (fs.map fun (n, e) => (n, snocE e))
  | .lambda ps r b => .lambda ps r (mapExprs snocE b)
  | e => e

/-- Every function of every module (TypeScript, `Cli.gen`). -/
def run (mods : Array Module) : Array Module :=
  mods.map fun m => { m with fns := m.fns.map fun f => fn { f with body := mapExprs snocE f.body } }

end Leanto.IR.ListCursors
