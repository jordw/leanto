import Leanto.IR
import Leanto.InPlace

/-!
# Owned arrays: in-place updates through structure fields and calls

Lean updates an array in place when nothing else holds it; a host array has
no reference count, so `{ s with log := s.log.push e }` copies `s.log`, and
a state machine that threads its state through a step function is quadratic
(docs/archive/findings-2026-11-27_2026-12-06.md). This pass decides statically which arrays the generated
code may update in place, for TypeScript, Ruby, Java, Go and Python (Rust
counts references itself). It replaces the loop and
fold rules for arrays that Leanto/InPlace.lean had (that file keeps lists
built by `::` and strings); everything here ends in the same primitives:
`array_own` (a private copy), `array_push_owned`, `array_set_owned` and
`list_append_owned`.

## Places and ownership

A *place* is a variable and a chain of structure fields (`s`, `s.log`,
`s.a.b`). The arrays of a value are the places of array or list type under
it (`seqPaths`). At each point of a function the analysis knows a set of
*owned* places: places holding an array that no other live place, variable,
closure, structure or host code can reach. An update whose array is an owned
place that is dead afterwards is done in place.

* A place is *moved* where its value flows on (a `let`, an assignment, a
  structure field, a `return`, an argument that the callee consumes, a
  fold's initial value): when it is not live after the statement (path by
  path: `s.count` being read later does not keep `s.log` alive) and occurs
  nowhere else in the statement (except in the other arguments of the update
  that consumes it, which are evaluated first), ownership goes with the
  value; otherwise the place loses it, since two places now hold the array.
* A place read by a primitive that returns no part of the array (`size`, an
  element, `contains`, a fold over it) keeps it.
* Any other use (an argument to a function that does not consume it, a
  capture by a lambda, a `match` on it, a constructor of an inductive)
  loses it.
* At a join (`if`, `match`) a place is owned when it is owned on every
  branch that falls through. At a loop's head, when it is owned on entry and
  on every way back (`continue` or the end of the body): a greatest
  fixpoint, started from every array of every variable the loop assigns.

## Where ownership comes from

Never from host code: only from a private copy (`array_own`). The analysis
places such copies *on demand*: a candidate copy is given an id, the places
it makes owned carry that id, and the copy is written only if an in-place
update (or an owned call) consumes one of those places. Candidates are:

* a loop's entry, for a variable the loop assigns whose array is owned on
  every way back but not on entry (`pushGo (arr) …`: one copy per entry into
  the loop, then every push in place);
* a fold's initial value, likewise (`xs.foldl step { log := #[], … }`);
* an empty array (`#[]`, `[]`) where it flows on (a copy of nothing).

## Calls

Each function has, per parameter, the array places it *consumes*: those it
would update in place (itself or through a callee) if it owned them,
computed by analysing it with every parameter array owned. A call whose
argument is owned at such a place and dead after the call calls an *owned
variant* of the callee, analysed with exactly those places owned on entry
(they need no copy). Each variant has a summary: the places of its result
that are owned when it returns, a greatest fixpoint over all variants (every
Lean function terminates, so induction on the call tree makes the optimistic
start sound). `s := step s i` in a loop then calls `step`'s owned variant
and gets an owned state back.

## The boundary with host code

A function tagged `@[leanto]` is called by host code, which may keep the
values it passes. Its generated function therefore never assumes it owns
its arguments: it is the analysis with nothing owned on entry (copying on
entry to a loop as above). Internal calls that can pass owned values call a
separate, hidden variant (`step_owned`). A non-exported function whose every
call passes owned arguments has only its owned variant, under its own name.
Values the generated code returns to the host may be arrays it updated in
place before returning; it never updates them afterwards.

So a state machine the host drives (`s = step(s, e)`, one call per event)
copies its arrays on every call. With `hostConsume` (every language but
Rust, whose by-value arguments are consumed already), each exported
function that would update an argument's arrays in place if it owned them
also gets a *consuming* entry point, `stepConsume`: the variant with every
array of every argument it consumes owned (the host promises that nothing
else holds them and that it never uses those arguments again; an argument
it does not consume owns nothing, since the host may still hold it),
behind a wrapper that copies the arrays of the result that variant does
not own (a constant's, one array in two places, an array of an argument
not consumed) so that every place of its result holds an array of its own
and it can be passed to a consuming function in turn. The wrapper marks
the consumed arguments (`consume_arg`) and the result (`consume_ret`),
which the runtime checks in a development build (TypeScript and Ruby:
`LEANTO_DEV=1`; Go and Java have no such checks and print both as the
value itself; Python's `consume_ret` makes the result's lists the host's,
see "Python").

## Python

Python's arrays are tuples, which cannot change. An owned array is a list
instead (`rt.own`, an `Owned` list), which the generated code types as the
tuple it stands for: no other code may see it, since a list never equals a
tuple, cannot be hashed and cannot be concatenated with one. So in Python
(`freeze`) ownership never just ends: wherever an owned place stops being
owned while its value is still seen, the list is made a tuple again
(`array_freeze`, or `freeze_fields` for the arrays under a structure,
`tuple(…)`, O(n) once, where the next update would have copied anyway):

* a place that loses ownership in a statement (an escape, a second use) is
  rebound frozen before the statement (`s = rt.freeze_fields(s, "log")`);
* a value that owns arrays and flows where nothing owns it (an argument
  that is not consumed, an element, a closure's capture) is frozen there;
* at a join or a loop's way back, the places owned on that path but not
  after it are frozen at the end of the path (where still live);
* a `return` freezes what its caller does not own: everything, for an
  exported function (host code gets tuples) or a constant, and for a lambda;
  the summary's places otherwise; a fold's head in a fold's function.

A freeze is a placeholder until the copies are known, like `__own?`: a place
whose ownership comes only from copies that were not made holds a tuple
(ownership that needs no copy has origin `always`). An update in place also
needs every other read of its array in the same statement to be a reader's
(`allowed`): `arr.push (f arr)` would pass `f` the list.

A consuming entry point (`step_consume`) is where host code does hold
lists: its variant returns the lists it owns as they are (the wrapper
copies the others with `array_own`), and the wrapper's `consume_ret`, given
the paths of the result's arrays, makes each `Owned` list a `Held` one, in
place: the host's, which compares, hashes and concatenates as the tuple it
stands for, so host code and plain functions can use it as one. Its next
update, in a consuming function, is in place again; a tuple passed to one
is copied into a list at its first update (`push_owned` and the others
take either).
-/

namespace Leanto.IR.Own

open Lean (Name)
open Leanto.IR
open Leanto.IR.InPlace (ownedOp toOwned borrows isFold)

abbrev Path := List String

/-- Two paths name overlapping parts of a value: one is a prefix of the other. -/
def overlaps (a b : Path) : Bool := a.isPrefixOf b || b.isPrefixOf a

/-! ## Types -/

structure TyEnv where
  decls : Std.HashMap Name TypeDecl := {}
  /-- The constructor name a structure's `construct` uses. -/
  ctors : Std.HashMap Name String := {}
  /-- Lists are places too (not where they are the IR's cons cells, which are never
  updated in place: Python). -/
  lists : Bool := true

partial def substTy (s : List (String × Ty)) : Ty → Ty
  | .var n => ((s.find? (·.1 == n)).map (·.2)).getD (.var n)
  | .list t => .list (substTy s t)
  | .array t => .array (substTy s t)
  | .option t => .option (substTy s t)
  | .except e a => .except (substTy s e) (substTy s a)
  | .prod a b => .prod (substTy s a) (substTy s b)
  | .map k v => .map (substTy s k) (substTy s v)
  | .tmap k v => .tmap (substTy s k) (substTy s v)
  | .fn as r => .fn (as.map (substTy s)) (substTy s r)
  | .named n as => .named n (as.map (substTy s))
  | t => t

/-- The name `structFields` gives a pair (`α × β`), whose components are
places like a structure's fields: `fst` and `snd` (Lean has no structure
of this name). -/
def pairName : Name := .str .anonymous "«pair»"

/-- The name and fields (with their types at `t`'s arguments) of a structure
type, or of a pair (`pairName`, fields `fst` and `snd`). -/
def structFields (te : TyEnv) : Ty → Option (Name × List (String × Ty))
  | .prod a b => some (pairName, [("fst", a), ("snd", b)])
  | .named n args =>
    match te.decls[n]? with
    | some (.struct _ ps fs) => some (n, fs.map fun f => (f.name, substTy (ps.zip args) f.ty))
    | _ => none
  | _ => none

/-- `e`'s field `f`, of a structure named `n` (`.field`) or a pair
(`pairName`: `prod_fst`, `prod_snd`). -/
def fieldOf (n : Name) (e : Expr) (f : String) : Expr :=
  if n == pairName then .prim (if f == "fst" then .prod_fst else .prod_snd) [e] else .field e f

/-- A value of structure `n` (constructor `c`) or pair (`pairName`) from its
fields. -/
def construct (n : Name) (c : String) (fs : List (String × Expr)) : Expr :=
  if n == pairName then .prim .prod_mk (fs.map (·.2)) else .construct n c fs

/-- `e` as a value built from fields: a structure's constructor, or a pair
(`prod_mk`), with its field names. -/
def fieldsBuilt? : Expr → Option (List (String × Expr))
  | .construct _ _ as => some as
  | .prim .prod_mk [a, b] => some [("fst", a), ("snd", b)]
  | _ => none

/-- The places of type array or list under a value of type `t`, through
structure fields and pair components. -/
partial def seqPaths (te : TyEnv) (t : Ty) (depth : Nat := 8) : List Path :=
  match t with
  | .array _ => [[]]
  | .list _ => if te.lists then [[]] else []
  | _ =>
    if depth == 0 then [] else
    match structFields te t with
    | some (_, fs) => fs.flatMap fun (f, ft) => (seqPaths te ft (depth - 1)).map (f :: ·)
    | none => []

/-- `e` (a variable of type `t`) with the arrays at `paths` copied
(`array_own`); `none` when a structure on the way cannot be rebuilt. -/
partial def copyPaths (te : TyEnv) (e : Expr) (t : Ty) (paths : List Path) : Option Expr :=
  if paths.isEmpty then some e
  else if paths.contains [] then some (.prim .array_own [e])
  else do
    let (n, fs) ← structFields te t
    let ctor ← if n == pairName then some "" else te.ctors[n]?
    let args ← fs.mapM fun (f, ft) =>
      let sub := paths.filterMap fun p => match p with
        | g :: rest => if g == f then some rest else none
        | [] => none
      return (f, ← copyPaths te (fieldOf n e f) ft sub)
    return construct n ctor args

/-! ## Places and liveness -/

/-- `e` as a place: a variable and a chain of fields and pair components
(`fst`, `snd`). -/
partial def place? : Expr → Option (String × Path)
  | .var v => some (v, [])
  | .field e f => (place? e).map fun (v, p) => (v, p ++ [f])
  | .prim .prod_fst [e] => (place? e).map fun (v, p) => (v, p ++ ["fst"])
  | .prim .prod_snd [e] => (place? e).map fun (v, p) => (v, p ++ ["snd"])
  | _ => none

abbrev Live := List (String × Path)

mutual
/-- The places `e` reads (with repetitions): maximal field chains. Inside a
lambda, every place it mentions. -/
partial def usesE (acc : Live) (e : Expr) : Live :=
  match place? e with
  | some pl => pl :: acc
  | none =>
    match e with
    | .field inner _ => usesE acc inner
    | .lit _ | .var _ => acc
    | .call _ as | .prim _ as => as.foldl usesE acc
    | .apply f as => as.foldl usesE (usesE acc f)
    | .construct _ _ as => as.foldl (fun a (_, x) => usesE a x) acc
    | .lambda _ _ b => usesB acc b

partial def usesB (acc : Live) (b : List Stmt) : Live := b.foldl usesS acc

partial def usesS (acc : Live) : Stmt → Live
  | .let_ _ _ e | .var_ _ _ e | .return_ e => usesE acc e
  | .assign ts => ts.foldl (fun a (_, e) => usesE a e) acc
  | .match_ sc _ arms d =>
    let a := arms.foldl (fun a arm => match arm with | .mk _ _ b => usesB a b) (usesE acc sc)
    (d.map (usesB a)).getD a
  | .if_ c t e => usesB (usesB (usesE acc c) t) e
  | .loop b => usesB acc b
  | _ => acc
end

def kill (l : Live) (v : String) : Live := l.filter (·.1 != v)

def isLive (l : Live) (v : String) (p : Path) : Bool :=
  l.any fun (w, q) => w == v && overlaps p q

def union (a b : Live) : Live :=
  b.foldl (fun acc x => if acc.contains x then acc else x :: acc) a

/-- Occurrences in `l` of places overlapping `(v, p)`. -/
def countOverlap (l : Live) (v : String) (p : Path) : Nat :=
  (l.filter fun (w, q) => w == v && overlaps p q).length

mutual
/-- The places live before `b`, given those live after it (`after`) and at
the head of the enclosing loop (`head`, where `continue` goes). -/
partial def liveB (b : List Stmt) (after head : Live) : Live :=
  b.foldr (fun st acc => liveS st acc head) after

partial def liveS (st : Stmt) (after head : Live) : Live :=
  match st with
  | .let_ n _ e | .var_ n _ e => union (kill after n) (usesE [] e)
  | .declare n _ => kill after n
  | .assign ts =>
    union (ts.foldl (fun a (n, _) => kill a n) after) (ts.foldl (fun a (_, e) => usesE a e) [])
  | .match_ sc _ arms d =>
    let a := arms.foldl (init := usesE [] sc) fun acc arm => match arm with
      | .mk _ bs b => union acc (bs.foldl (fun l (_, n) => kill l n) (liveB b after head))
    match d with
    | some b => union a (liveB b after head)
    | none => a
  | .if_ c t e => union (union (usesE [] c) (liveB t after head)) (liveB e after head)
  | .loop b => loopLive b
  | .continue_ => head
  | .return_ e => usesE [] e
  | .unreachable_ => []

/-- The places live at the head of `loop b`: a least fixpoint. -/
partial def loopLive (b : List Stmt) : Live := go [] 0
where
  go (l : Live) (k : Nat) : Live :=
    let l' := union l (liveB b l l)
    if k > 50 || l'.length == l.length then l' else go l' (k + 1)
end

/-- Variables assigned in `b` (outside lambdas). -/
partial def assignedIn (b : List Stmt) : List String :=
  b.flatMap fun
    | .assign ts => ts.map (·.1)
    | .match_ _ _ arms d => arms.flatMap (fun | .mk _ _ body => assignedIn body) ++ (d.map assignedIn).getD []
    | .if_ _ t e => assignedIn t ++ assignedIn e
    | .loop body => assignedIn body
    | _ => []

/-! ## The analysis -/

/-- A variant's owned parameters: per parameter, the owned places under it. -/
abbrev Key := List (List Path)

def keyStr (f : Name) (k : Key) : String := s!"{f}|{k}"

/-- The placeholder name of a call to an owned variant (renamed at the end). -/
def variantRef (f : Name) (k : Key) : Name := .str f s!"__own{k}"

/-- The origin of ownership that needs no copy: an owned parameter, the
result of an update in place or of an owned call. Always "used". -/
def always : Nat := 1000000000

structure Own where
  var : String
  path : Path
  /-- The candidate copies this ownership depends on (empty: none). -/
  origins : List Nat
  deriving Inhabited

/-- What a value owns: places under it, with their origins. -/
abbrev Res := List (Path × List Nat)

structure Ctx where
  te : TyEnv
  fns : Std.HashMap Name FnDecl
  consumable : Std.HashMap Name Key
  rets : Std.HashMap String (List Path)
  /-- Python: an owned array is a list, which must never reach anything that
  does not own it (see "Python" above): freeze it where ownership ends. -/
  freeze : Bool := false
  /-- A consuming entry point's variant (`hostConsume`): the function's
  result type. Each `return` copies the arrays of the result it does not
  own, so the caller owns them all. -/
  copyRet : Option Ty := none

structure St where
  owned : List Own := []
  tys : Std.HashMap String Ty := {}
  used : Std.HashSet Nat := {}
  next : Nat := 0
  conts : List (List Own) := []
  rets : List Res := []
  calls : List (Name × Key) := []
  /-- The places the current statement reads, with repetitions. -/
  occ : Live := []
  /-- The places live after the current statement (old values). -/
  la : Live := []
  /-- Python: owned places that lost ownership in the current statement
  while it reads them, frozen before it. -/
  pre : List Own := []
  /-- Python: the places of a returned value that stay owned (the function's
  summary, a fold's head); the others are frozen. -/
  keep : List Path := []
  /-- The enclosing loop's head (Python: what `continue` keeps owned) and the
  places live there. -/
  head : List Own := []
  headLive : Live := []

abbrev M := ReaderT Ctx (StateM St)

inductive Kind where
  | consume | borrow | escape
  deriving BEq

def fresh : M Nat := modifyGet fun s => (s.next, { s with next := s.next + 1 })

def markUsed (os : List Nat) : M Unit :=
  modify fun s => { s with used := os.foldl (·.insert ·) s.used }

def dropOverlap (v : String) (p : Path) : M Unit :=
  modify fun s => { s with owned := s.owned.filter fun o => !(o.var == v && overlaps p o.path) }

def killVar (v : String) : M Unit :=
  modify fun s => { s with owned := s.owned.filter (·.var != v) }

/-- Python: the owned places overlapping `(v, p)` lose ownership while the
statement reads them: frozen before it. -/
def dropFreeze (v : String) (p : Path) : M Unit := do
  if (← read).freeze then
    modify fun s => { s with pre := s.pre ++ s.owned.filter fun o => o.var == v && overlaps p o.path }
  dropOverlap v p

/-- `e` with its array places `r` frozen: a placeholder, resolved once the
copies made are known (a place whose copies were not made holds a tuple). -/
def frzPure (e : Expr) (r : Res) : Expr :=
  if r.isEmpty then e else
  .prim .«__freeze?» (e :: r.map fun (p, o) => .prim .__fz (.lit (.str (".".intercalate p)) :: o.map (.lit <| .nat ·)))

/-- Python: `e`, whose value owns `r` but flows where nothing owns it. -/
def frz (e : Expr) (r : Res) : M Expr := do
  if (← read).freeze then return frzPure e r else return e

def sameOwn (a b : Own) : Bool := a.var == b.var && a.path == b.path

/-- Statements freezing the places `os` (a variable rebound per variable). -/
def freezeStmts (os : List Own) : List Stmt :=
  (os.map (·.var)).eraseDups.map fun v =>
    .assign [(v, frzPure (.var v) ((os.filter (·.var == v)).map fun o => (o.path, o.origins)))]

/-- Python: freezes of the places owned in `now` but not in `kept`, where
they are live (`live`). -/
def dropped (now kept : List Own) (live : Live) : M (List Stmt) := do
  if !(← read).freeze then return []
  return freezeStmts (now.filter fun o => !kept.any (sameOwn o) && isLive live o.var o.path)

/-- The freezes the current statement needs before it. -/
def takePre : M (List Stmt) := do
  let s ← get
  set { s with pre := [] }
  return freezeStmts s.pre

def addOwned (v : String) (r : Res) : M Unit :=
  modify fun s => { s with owned := s.owned ++ r.map fun (p, o) => { var := v, path := p, origins := o } }

/-- Origins merged: `a`'s, then `b`'s not already there. -/
def mergeO (a b : List Nat) : List Nat := b.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) a

/-- The owned places common to every state in `ss` (origins merged). -/
def meet : List (List Own) → List Own
  | [] => []
  | s :: rest => s.filterMap fun o =>
    rest.foldlM (init := o) fun acc t =>
      (t.find? fun x => x.var == o.var && x.path == o.path).map fun x => { acc with origins := mergeO acc.origins x.origins }

/-- Reads that return an element, a size or a test, never the array (its
first argument). -/
def readers : List IR.Prim :=
  borrows ++ [.list_contains, .list_elem, .list_any, .list_all, .array_any, .array_all,
    .list_find, .list_find_boxed, .list_sum, .list_head, .list_head_d, .list_head_boxed,
    .list_last, .list_last_boxed]

/-- An array or list literal (`#[a, b]`: pushes onto `#[]`; `[a, b]`): a
fresh value, printed as a literal. -/
partial def isLiteral : Expr → Bool
  | .prim .array_empty _ | .prim .list_nil [] => true
  | .prim .array_push [ys, _] | .prim .list_cons [_, ys] => isLiteral ys
  | _ => false

/-- Every occurrence in `e` of a place overlapping `(v, p)` is the array a
reader reads (Python: a list read there is never seen as a tuple). -/
partial def readOnly (v : String) (p : Path) (e : Expr) : Bool :=
  match place? e with
  | some (w, q) => !(w == v && overlaps p q)
  | none =>
    match e with
    | .prim op (a :: rest) =>
      (readers.contains op && (place? a).isSome || readOnly v p a) && rest.all (readOnly v p)
    | .field x _ => readOnly v p x
    | .call _ as | .prim _ as => as.all (readOnly v p)
    | .apply f as => readOnly v p f && as.all (readOnly v p)
    | .construct _ _ as => as.all (readOnly v p ·.2)
    | .lambda _ _ b => !(usesB [] b).any fun (w, q) => w == v && overlaps p q
    | .lit _ | .var _ => true

/-- The occurrences of places in `e` that only *read* the array there and
keep nothing of it once evaluated: the array argument of a reader (a size,
an element, a test) or of a fold, outside any lambda. Only these may stand
in the other arguments of an update that consumes the same place (they are
evaluated before it). Any other occurrence keeps the array itself: `a ++ a`
appends `a` to itself, `a.push (fun _ => a.size)` and `a.push (Node.mk a)`
capture it, `xs.push xs` stores it; updating `a` in place would change
what they hold. -/
partial def readUses (acc : Live) (e : Expr) : Live :=
  match place? e with
  | some _ => acc
  | none =>
    match e with
    | .prim op as =>
      let arr? : Option Nat :=
        if readers.contains op then some 0
        else if isFold op && as.length ≥ 3 then some 2
        else none
      let (acc, _) := as.foldl (init := (acc, 0)) fun (acc, i) a =>
        if arr? == some i then
          match place? a with
          | some pl => (pl :: acc, i + 1)
          | none => (readUses acc a, i + 1)
        else (readUses acc a, i + 1)
      acc
    | .field inner _ => readUses acc inner
    | .call _ as => as.foldl readUses acc
    | .apply f as => as.foldl readUses (readUses acc f)
    | .construct _ _ as => as.foldl (fun a (_, x) => readUses a x) acc
    | .lit _ | .var _ | .lambda .. => acc

/-- Occurrences of `(v, p)` in `es`, the other arguments of an update of
it, that the update may leave behind: those that only read the array
(`readUses`), or with `keepsNothing` (a `Bool` test and a `String` message,
whose values cannot hold it) all of them; none in Python when one is not a
reader's (the update would run on a list that code sees). -/
def allowed (fz : Bool) (es : List Expr) (v : String) (p : Path) (keepsNothing := false) : Nat :=
  if fz && !es.all (readOnly v p) then 0
  else countOverlap (es.foldl (if keepsNothing then usesE else readUses) []) v p

/-- The paths of `r` under field `f`, relative to it. -/
def under (f : String) (r : Res) : Res :=
  r.filterMap fun (p, o) => match p with
    | g :: rest => if g == f then some (rest, o) else none
    | [] => none

/-- Whether a copy of `e` (of type `t`) at the places `ps` can be written as
an expression: an array, or a place, or a structure built here. -/
partial def canAdopt (te : TyEnv) (e : Expr) (t : Ty) (p : Path) : Bool :=
  match p with
  | [] => true
  | f :: rest =>
    match fieldsBuilt? e with
    | some as => match as.find? (·.1 == f), structFields te t with
      | some (_, x), some (_, fs) => match fs.find? (·.1 == f) with
        | some (_, ft) => canAdopt te x ft rest
        | none => false
      | _, _ => false
    | none => (place? e).isSome

/-- `e` with candidate copies (placeholders `__own?`, resolved at the end) at
the places `need`. -/
partial def adoptE (te : TyEnv) (e : Expr) (t : Ty) (need : List (Path × Nat)) : Expr :=
  if need.isEmpty then e else
  match need.find? (·.1 == []) with
  | some (_, id) => .prim .«__own?» [.lit (.nat id), e]
  | none =>
    let sub (f : String) := need.filterMap fun (p, id) => match p with
      | g :: rest => if g == f then some (rest, id) else none
      | [] => none
    match fieldsBuilt? e, structFields te t with
    | some as, some (n, fs) =>
      let c := match e with | .construct _ c _ => c | _ => ""
      construct n c (as.map fun (f, x) =>
        (f, adoptE te x (((fs.find? (·.1 == f)).map (·.2)).getD .unit) (sub f)))
    | none, some (n, fs) =>
      construct n (te.ctors.getD n "mk") (fs.map fun (f, ft) => (f, adoptE te (fieldOf n e f) ft (sub f)))
    | _, none => e

mutual
/-- Analyse `e` in a position of kind `k`; returns it rewritten and what its
value owns. `extra`: occurrences of `e`'s place elsewhere in the statement
that are allowed (the other arguments of the update consuming it). -/
partial def ex (k : Kind) (e : Expr) (extra : Nat := 0) : M (Expr × Res) := do
  match place? e with
  | some (v, p) =>
    let s ← get
    let mine := s.owned.filter fun o => o.var == v && p.isPrefixOf o.path
    let hit := s.owned.any fun o => o.var == v && overlaps p o.path
    match k with
    | .borrow => return (e, [])
    | .escape =>
      if hit then dropFreeze v p
      return (e, [])
    | .consume =>
      if !mine.isEmpty && !isLive s.la v p && countOverlap s.occ v p == 1 + extra then
        dropOverlap v p
        return (e, mine.map fun o => (o.path.drop p.length, o.origins))
      if hit then dropFreeze v p
      return (e, [])
  | none =>
  match e with
  | .field inner f =>
    let (inner', r) ← ex k inner
    return (.field inner' f, under f r)
  -- a pair's component, of a value that is no place (a call's result)
  | .prim .prod_fst [inner] =>
    let (inner', r) ← ex k inner
    return (.prim .prod_fst [inner'], under "fst" r)
  | .prim .prod_snd [inner] =>
    let (inner', r) ← ex k inner
    return (.prim .prod_snd [inner'], under "snd" r)
  -- a pair is built like a structure: it owns what its components own
  | .prim .prod_mk [a, b] =>
    let (a', ra) ← ex .consume a
    let (b', rb) ← ex .consume b
    return (.prim .prod_mk [a', b'], ra.map (fun (p, o) => ("fst" :: p, o)) ++ rb.map fun (p, o) => ("snd" :: p, o))
  | .lit _ | .var _ => return (e, [])
  | .lambda ps r b => return (← lambdaE ps r b, [])
  | .apply f as =>
    let f' ← escE f
    let as' ← as.mapM escE
    return (.apply f' as', [])
  | .construct t c as =>
    if (← read).te.decls[t]? matches some (.struct ..) then
      let mut out := #[]
      let mut res : Res := []
      for (f, x) in as do
        let (x', r) ← ex .consume x
        out := out.push (f, x')
        res := res ++ r.map fun (p, o) => (f :: p, o)
      return (.construct t c out.toList, res)
    else
      let as' ← as.mapM fun (f, x) => return (f, ← escE x)
      return (.construct t c as', [])
  | .call f as => callE f as
  | .prim op as => primE k op as

/-- `e` where its value flows on and nothing owns it. -/
partial def escE (e : Expr) : M Expr := do
  let (e', r) ← ex .escape e
  frz e' r

partial def callE (f : Name) (as : List Expr) : M (Expr × Res) := do
  let ctx ← read
  let some fd := ctx.fns[f]?
    | return (.call f (← as.mapM escE), [])
  -- a constant: the host may cache it
  if fd.params.isEmpty then return (.call f as, [])
  let cons := ctx.consumable.getD f (fd.params.map fun _ => [])
  let mut out := #[]
  let mut key : Key := []
  for a in as, i in [0:as.length] do
    let ci := cons.getD i []
    if ci.isEmpty then
      out := out.push (← escE a)
      key := key ++ [[]]
    else
      let (a', r) ← ex .consume a
      let ki := ci.filter fun p => r.any (·.1 == p)
      out := out.push (← frz a' (r.filter fun (p, _) => !ki.contains p))
      for (p, o) in r do
        if ki.contains p then markUsed o
      key := key ++ [ki]
  let retOf (k : Key) := ctx.rets.getD (keyStr f k) (seqPaths ctx.te fd.ret)
  if key.all (·.isEmpty) then
    return (.call f out.toList, (retOf key).map (·, [always]))
  modify fun s => { s with calls := s.calls ++ [(f, key)] }
  return (.call (variantRef f key) out.toList, (retOf key).map (·, [always]))

/-- An update with an in-place form, of array `a0`. -/
partial def updE (op : IR.Prim) (a0 : Expr) (rest : List Expr) (extraOuter : Nat) : M (Expr × Res) := do
  let fz := (← read).freeze
  let extra := match place? a0 with
    | some (v, p) => extraOuter + allowed fz rest v p
    | none => 0
  -- `[x] ++ xs` copies `xs` either way: left as it is
  let (a0', r) ← ex (if isLiteral a0 then .escape else .consume) a0 extra
  match r.find? (·.1 == []) with
  | some (_, o) =>
    markUsed o
    -- `appendOwned` copies the elements of its second list
    let rest' ← rest.mapM fun a => if op == .list_append then return (← ex .borrow a).1 else escE a
    return (toOwned (.prim op (a0' :: rest')), [([], [always])])
  | none =>
    let rest' ← rest.mapM escE
    return (.prim op (a0' :: rest'), [])

partial def primE (k : Kind) (op : IR.Prim) (as : List Expr) : M (Expr × Res) := do
  match op, as with
  | .panic_unless, [ok, msg, .prim u (a0 :: rest)] =>
    if (ownedOp u).isSome && (u != .list_append || (← read).te.lists) then
      let fz := (← read).freeze
      let extra := match place? a0 with
        | some (v, p) => allowed fz [ok, msg] v p (keepsNothing := true)
        | none => 0
      let ok' ← escE ok
      let msg' ← escE msg
      let (u', r) ← updE u a0 rest extra
      return (.prim op [ok', msg', u'], r)
    else genericE op as
  | _, _ =>
    -- (a list literal is no place where lists are not: `TyEnv.lists`)
    if isLiteral (.prim op as) && (op != .list_cons || (← read).te.lists) then
      -- elements stored in the array escape
      let e ← literalE (.prim op as)
      if k == .consume then
        let id ← fresh
        return (.prim .«__own?» [.lit (.nat id), e], [([], [id])])
      else return (e, [])
    else primE2 k op as

partial def literalE : Expr → M Expr
  | .prim op [ys, y] => do
    if op == .array_push then return .prim op [← literalE ys, ← escE y]
    else return .prim op [← escE ys, ← literalE y]
  | e => return e

partial def primE2 (k : Kind) (op : IR.Prim) (as : List Expr) : M (Expr × Res) := do
  match op, as with
  | .array_empty, _ | .list_nil, [] =>
    if k == .consume && (op == .array_empty || (← read).te.lists) then
      let id ← fresh
      return (.prim .«__own?» [.lit (.nat id), .prim op as], [([], [id])])
    else return (.prim op as, [])
  | _, a0 :: rest =>
    if (ownedOp op).isSome && (op != .list_append || (← read).te.lists) then updE op a0 rest 0
    else if readers.contains op then
      let a0' := (← ex .borrow a0).1
      return (.prim op (a0' :: (← rest.mapM escE)), [])
    else if isFold op then
      match a0, rest with
      | .lambda ((acc, t) :: ps) r body, init :: xs :: more =>
        if (seqPaths (← read).te t).isEmpty then genericE op as
        else foldE op acc t ps r body init xs more
      | _, _ => genericE op as
    else genericE op as
  | _, _ => genericE op as

partial def genericE (op : IR.Prim) (as : List Expr) : M (Expr × Res) := do
    if isFold op then
      -- the list is read element by element
      match as with
      | [f, init, xs] =>
        let f' ← escE f
        let init' ← escE init
        let xs' := (← ex .borrow xs).1
        return (.prim op [f', init', xs'], [])
      | _ => pure ()
    return (.prim op (← as.mapM escE), [])

/-- A fold whose accumulator holds arrays: a loop (see `loopS`) whose way
back is the function's returns, entered with `init`. -/
partial def foldE (op : IR.Prim) (acc : String) (t : Ty) (ps : List (String × Ty)) (r : Ty)
    (body : List Stmt) (init xs : Expr) (more : List Expr) : M (Expr × Res) := do
  let te := (← read).te
  let xs' := (← ex .borrow xs).1
  let more' ← more.mapM escE
  let (init', ri) ← ex .consume init
  escapeCaptured ((acc, t) :: ps) body
  let paths := seqPaths te t
  -- candidate copies of the initial value
  let mut cands : List (Path × Nat) := []
  for p in paths do
    if !(ri.any (·.1 == p)) && canAdopt te init' t p then
      cands := cands ++ [(p, ← fresh)]
  let mut h : Res := paths.filterMap fun p =>
    match ri.find? (·.1 == p) with
    | some (_, o) => some (p, o)
    | none => (cands.find? (·.1 == p)).map fun (_, id) => (p, [id])
  let save ← get
  let mut body' := body
  for i in [0:41] do
    -- not settled (never seen): nothing owned at the head, which is safe
    if i == 40 then h := []
    let owned := h.map fun (p, o) => ({ var := acc, path := p, origins := o } : Own)
    let tys := ((acc, t) :: ps).foldl (fun m (n, ty) => m.insert n ty) save.tys
    set { save with used := save.used, owned, rets := [], conts := [], tys, keep := h.map (fun (pr : Path × List Nat) => pr.1), pre := [] }
    let (b, _) ← withReader ({ · with copyRet := none }) (block body [] [])
    body' := b
    let backs := (← get).rets
    let h' : Res := h.filterMap fun (p, o) =>
      let os : Option (List Nat) := backs.foldlM (init := o) fun os (back : Res) =>
        (back.find? (·.1 == p)).map fun (_, o2) => mergeO os o2
      os.map (p, ·)
    if i == 40 || h'.length == h.length && (h'.zip h).all (fun (a, b) => a.2.length == b.2.length) then break
    h := h'
  let used := (← get).used
  let next := (← get).next
  let calls := (← get).calls
  set { save with used, next, calls }
  let need := cands.filter fun (p, _) => h.any (·.1 == p)
  let init'' ← frz (adoptE te init' t need) (ri.filter fun (pr : Path × List Nat) => !h.any (·.1 == pr.1))
  return (.prim op (.lambda ((acc, t) :: ps) r body' :: init'' :: xs' :: more'), h)

/-- Places of the enclosing function that a lambda captures lose ownership. -/
partial def escapeCaptured (params : List (String × Ty)) (body : List Stmt) : M Unit := do
  for (v, p) in usesB [] body do
    if !params.any (·.1 == v) then
      let s ← get
      if s.owned.any fun o => o.var == v && overlaps p o.path then dropFreeze v p

/-- A lambda: analysed on its own, owning nothing on entry. -/
partial def lambdaE (ps : List (String × Ty)) (r : Ty) (b : List Stmt) : M Expr := do
  escapeCaptured ps b
  let save ← get
  let tys := ps.foldl (fun m (n, ty) => m.insert n ty) save.tys
  set { save with owned := [], rets := [], conts := [], tys, keep := [], pre := [] }
  let (b', _) ← withReader ({ · with copyRet := none }) (block b [] [])
  let s ← get
  set { save with used := s.used, next := s.next, calls := s.calls }
  return .lambda ps r b'

/-- Analyse a block; returns it rewritten and whether it falls through (its
final state is then `owned`). -/
partial def block (b : List Stmt) (after head : Live) : M (List Stmt × Bool) := do
  match b with
  | [] => return ([], true)
  | st :: rest =>
    let la := liveB rest after head
    let (st', falls) ← stmt st la head
    if !falls then return (st' ++ rest, false)
    let (rest', f2) ← block rest after head
    return (st' ++ rest', f2)

partial def setStmt (occ la : Live) : M Unit :=
  modify fun s => { s with occ, la }

partial def stmt (st : Stmt) (la head : Live) : M (List Stmt × Bool) := do
  match st with
  | .let_ n t e =>
    setStmt (usesE [] e) (kill la n)
    let (e', r) ← ex .consume e
    let pre ← takePre
    killVar n
    addOwned n r
    modify fun s => { s with tys := s.tys.insert n t }
    return (pre ++ [.let_ n t e'], true)
  | .var_ n t e =>
    setStmt (usesE [] e) (kill la n)
    let (e', r) ← ex .consume e
    let pre ← takePre
    killVar n
    addOwned n r
    modify fun s => { s with tys := s.tys.insert n t }
    return (pre ++ [.var_ n t e'], true)
  | .declare n t =>
    killVar n
    modify fun s => { s with tys := s.tys.insert n t }
    return ([st], true)
  | .assign ts =>
    setStmt (ts.foldl (fun a (_, e) => usesE a e) []) (ts.foldl (fun a (n, _) => kill a n) la)
    let mut out := #[]
    let mut news := #[]
    for (n, e) in ts do
      let (e', r) ← ex .consume e
      out := out.push (n, e')
      news := news.push (n, r)
    let pre ← takePre
    for (n, _) in ts do killVar n
    for (n, r) in news do addOwned n r
    return (pre ++ [.assign out.toList], true)
  | .return_ e =>
    setStmt (usesE [] e) []
    let (e', r) ← ex .consume e
    let pre ← takePre
    if (← read).freeze && (← read).copyRet.isNone then
      -- what the caller does not own is frozen
      let keep := (← get).keep
      let e'' ← frz e' (r.filter fun (p, _) => !keep.contains p)
      let r := r.filter fun (p, _) => keep.contains p
      modify fun s => { s with rets := s.rets ++ [r] }
      return (pre ++ [.return_ e''], false)
    if let some t := (← read).copyRet then
      -- (Python too: nothing frozen, the lists go to the host as they are)
      -- every array of the result owned: those it holds already (their
      -- copies made), the others copied here
      for (_, o) in r do markUsed o
      let te := (← read).te
      let missing := (seqPaths te t).filter fun p => !r.any (·.1 == p)
      if !missing.isEmpty then
        let tmp := s!"ret{← fresh}"
        if let some c := copyPaths te (.var tmp) t missing then
          modify fun s => { s with rets := s.rets ++ [(seqPaths te t).map (·, [always])] }
          return ([.let_ tmp t e', .return_ c], false)
    modify fun s => { s with rets := s.rets ++ [r] }
    return ([.return_ e'], false)
  | .if_ c t e =>
    setStmt (usesE [] c) la
    let c' ← escE c
    let pre ← takePre
    let s0 ← get
    let (t', ft) ← block t la head
    let o1 := (← get).owned
    modify fun s => { s with owned := s0.owned, tys := s0.tys }
    let (e', fe) ← block e la head
    let o2 := (← get).owned
    let outs := (if ft then [o1] else []) ++ (if fe then [o2] else [])
    let m := meet outs
    let d1 ← dropped o1 m la
    let d2 ← dropped o2 m la
    let t' := if ft then t' ++ d1 else t'
    let e' := if fe then e' ++ d2 else e'
    modify fun s => { s with owned := m, tys := s0.tys }
    return (pre ++ [.if_ c' t' e'], ft || fe)
  | .match_ sc ty arms d =>
    setStmt (usesE [] sc) la
    let sc' ← escE sc
    let pre ← takePre
    let s0 ← get
    let mut outs := []
    let mut arms' := #[]
    let mut falls := false
    for arm in arms do
      let .mk c bs body := arm
      modify fun s => { s with owned := s0.owned.filter (fun o => !bs.any (·.2 == o.var)), tys := s0.tys }
      let (body', f) ← block body la head
      let o := (← get).owned
      if f then outs := outs ++ [o]
      falls := falls || f
      arms' := arms'.push (c, bs, body', f, o)
    let mut d' := none
    if let some db := d then
      modify fun s => { s with owned := s0.owned, tys := s0.tys }
      let (db', f) ← block db la head
      let o := (← get).owned
      if f then outs := outs ++ [o]
      falls := falls || f
      d' := some (db', f, o)
    let m := meet outs
    let close (b : List Stmt) (f : Bool) (o : List Own) : M (List Stmt) := do
      if f then return b ++ (← dropped o m la) else return b
    let arms'' ← arms'.toList.mapM fun (c, bs, b, f, o) => return Arm.mk c bs (← close b f o)
    let d'' ← d'.mapM fun (b, f, o) => close b f o
    modify fun s => { s with owned := m, tys := s0.tys }
    return (pre ++ [.match_ sc' ty arms'' d''], falls)
  | .loop body => loopS body
  | .continue_ =>
    let s ← get
    let fr ← dropped s.owned s.head s.headLive
    modify fun s => { s with conts := s.conts ++ [s.owned] }
    return (fr ++ [st], false)
  | .unreachable_ => return ([st], false)

/-- A loop: the places owned at its head are those owned on entry, or by a
candidate copy made on entry, and on every way back. -/
partial def loopS (body : List Stmt) : M (List Stmt × Bool) := do
  let te := (← read).te
  let lh := loopLive body
  let s0 ← get
  let carried := (assignedIn body).eraseDups.filter s0.tys.contains
  let mut cands : List (String × Path × Nat) := []
  for v in carried do
    for p in seqPaths te (s0.tys.getD v .unit) do
      if !(s0.owned.any fun o => o.var == v && o.path == p) then
        cands := cands ++ [(v, p, ← fresh)]
  let mut h : List Own := s0.owned ++ cands.map fun (v, p, id) => { var := v, path := p, origins := [id] }
  let usedBefore := (← get).used
  let mut body' := body
  for i in [0:41] do
    -- not settled (never seen): nothing owned at the head, which is safe
    if i == 40 then h := []
    modify fun s => { s with owned := h, conts := [], used := usedBefore, tys := s0.tys, head := h, headLive := lh }
    let (b, falls) ← block body lh lh
    let s ← get
    let back ← dropped s.owned h lh
    body' := if falls then b ++ back else b
    let backs := s.conts ++ (if falls then [s.owned] else [])
    let h' := meet (h :: backs)
    if i == 40 || h'.length == h.length && (h'.zip h).all (fun (a, b) => a.origins.length == b.origins.length) then break
    h := h'
  let s ← get
  set { s with conts := s0.conts, tys := s0.tys, owned := [], head := s0.head, headLive := s0.headLive }
  -- the candidate copies on entry
  let mut pre : List Stmt := []
  for v in carried do
    let need := cands.filterMap fun (w, p, id) =>
      if w == v && h.any (fun o => o.var == v && o.path == p) then some (p, id) else none
    if !need.isEmpty then
      pre := pre ++ [.let_ "__adopt" .unit (.prim .__adopt [.var v, adoptE te (.var v) (s0.tys.getD v .unit) need])]
  -- Python: what was owned on entry but is not at the head
  let entry ← dropped s0.owned h lh
  return (pre ++ entry ++ [.loop body'], false)
end

/-! ## Resolving placeholders -/

mutual
partial def resolveE (used : Std.HashSet Nat) : Expr → Expr
  | .prim .«__own?» [.lit (.nat id), e] =>
    let e := resolveE used e
    if used.contains id then .prim .array_own [e] else e
  | .prim .«__freeze?» (e :: es) =>
    let e := resolveE used e
    -- a place holds a list only if one of the copies it may come from was made
    let ps := es.filterMap fun
      | .prim .__fz (.lit (.str p) :: ids) =>
        if ids.isEmpty || ids.any (fun | .lit (.nat i) => used.contains i | _ => true) then some p else none
      | _ => none
    if ps.isEmpty then e
    else if ps == [""] then .prim .array_freeze [e]
    else .prim .freeze_fields (e :: ps.map (.lit <| .str ·))
  | .prim op as => .prim op (as.map (resolveE used))
  | .call f as => .call f (as.map (resolveE used))
  | .apply f as => .apply (resolveE used f) (as.map (resolveE used))
  | .field e f => .field (resolveE used e) f
  | .construct t c as => .construct t c (as.map fun (n, e) => (n, resolveE used e))
  | .lambda ps r b => .lambda ps r (resolveB used b)
  | e => e

partial def resolveB (used : Std.HashSet Nat) : List Stmt → List Stmt
  | [] => []
  | .let_ "__adopt" _ (.prim .__adopt [.var v, e]) :: rest =>
    let e := resolveE used e
    let rest := resolveB used rest
    if !hasOwn e then rest else .assign [(v, e)] :: rest
  | .var_ v t init :: .let_ "__adopt" _ (.prim .__adopt [.var w, .prim .«__own?» [.lit (.nat id), .var w']]) :: rest =>
    -- a fresh variable's copy is its initial value's
    if v == w && w == w' && used.contains id then
      .var_ v t (.prim .array_own [resolveE used init]) :: resolveB used rest
    else resolveS used (.var_ v t init) :: resolveB used
      (.let_ "__adopt" .unit (.prim .__adopt [.var w, .prim .«__own?» [.lit (.nat id), .var w']]) :: rest)
  | .assign [(v, x@(.prim .«__freeze?» _))] :: rest =>
    match resolveE used x with
    | .var w => if w == v then resolveB used rest else .assign [(v, .var w)] :: resolveB used rest
    | e => .assign [(v, e)] :: resolveB used rest
  | st :: rest => resolveS used st :: resolveB used rest

partial def resolveS (used : Std.HashSet Nat) : Stmt → Stmt
  | .let_ n t e => .let_ n t (resolveE used e)
  | .var_ n t e => .var_ n t (resolveE used e)
  | .assign ts => .assign (ts.map fun (n, e) => (n, resolveE used e))
  | .match_ sc t arms d =>
    .match_ (resolveE used sc) t (arms.map fun | .mk c bs b => .mk c bs (resolveB used b)) (d.map (resolveB used))
  | .if_ c t e => .if_ (resolveE used c) (resolveB used t) (resolveB used e)
  | .loop b => .loop (resolveB used b)
  | .return_ e => .return_ (resolveE used e)
  | st => st

partial def hasOwn : Expr → Bool
  | .prim .array_own _ => true
  | .prim _ as | .call _ as => as.any hasOwn
  | .apply f as => hasOwn f || as.any hasOwn
  | .field e _ => hasOwn e
  | .construct _ _ as => as.any (hasOwn ·.2)
  | _ => false
end

/-! ## Functions and variants -/

structure Result where
  body : List Stmt
  /-- Places of the result owned on return. -/
  ret : List Path
  used : Std.HashSet Nat
  calls : List (Name × Key)

/-- Analyse `f` with the parameter places `key` owned on entry, each with
origin `ids` (when given: to see which ones it consumes). -/
def analyze (ctx : Ctx) (f : FnDecl) (key : Key) (ids : List (List (Path × Nat)) := []) : Result :=
  let owned := (f.params.zip key).zipIdx.flatMap fun (((p, _), ps), i) =>
    ps.map fun path =>
      let o := match ids[i]? with
        | some l => ((l.find? (·.1 == path)).map fun (_, id) => [id]).getD [always]
        | none => [always]
      { var := p, path, origins := o : Own }
  let next := ids.foldl (fun m l => l.foldl (fun m (_, id) => max m (id + 1)) m) 0
  let keep := ctx.rets.getD (keyStr f.name key) (seqPaths ctx.te f.ret)
  let st : St := { owned, next, tys := f.params.foldl (fun m (n, t) => m.insert n t) {},
                   used := ({} : Std.HashSet Nat).insert always, keep }
  let ((body, _), s) := (block f.body [] [] ctx).run st
  let ok (o : List Nat) := o.all s.used.contains
  let ret := match s.rets with
    | [] => []
    | r :: rest =>
      let keep := r.filter fun (p, o) => ok o && rest.all fun (r2 : Res) => r2.any fun (q, o2) => q == p && ok o2
      keep.map fun (pr : Path × List Nat) => pr.1
  { body := resolveB s.used body, ret := ret.eraseDups, used := s.used, calls := s.calls }

/-- Per parameter, the places `f` consumes when it owns every one. -/
def consumes (ctx : Ctx) (f : FnDecl) : Key := Id.run do
  let mut ids : List (List (Path × Nat)) := []
  let mut n := 0
  for (_, t) in f.params do
    let mut l := []
    for p in seqPaths ctx.te t do
      l := l ++ [(p, n)]
      n := n + 1
    ids := ids ++ [l]
  let r := analyze ctx f (ids.map (·.map (·.1))) ids
  return ids.map fun l => (l.filter fun (_, id) => r.used.contains id).map (·.1)

def bodyEq (a b : List Stmt) : Bool := (blockToJson a).compress == (blockToJson b).compress

mutual
/-- Rename the placeholder calls `variantRef f k` by `names`. -/
partial def renameCallsE (names : Std.HashMap Name Name) : Expr → Expr
  | .call f as => .call (names.getD f f) (as.map (renameCallsE names))
  | .prim op as => .prim op (as.map (renameCallsE names))
  | .apply f as => .apply (renameCallsE names f) (as.map (renameCallsE names))
  | .field e f => .field (renameCallsE names e) f
  | .construct t c as => .construct t c (as.map fun (n, e) => (n, renameCallsE names e))
  | .lambda ps r b => .lambda ps r (renameCallsB names b)
  | e => e

partial def renameCallsB (names : Std.HashMap Name Name) (b : List Stmt) : List Stmt :=
  mapExprs (renameCallsE names) b
end

/-- The expressions of a block's statements (not inside lambdas). -/
partial def exprsOf (b : List Stmt) : List Expr := b.flatMap fun
  | .let_ _ _ e | .var_ _ _ e | .return_ e => [e]
  | .assign ts => ts.map (·.2)
  | .match_ sc _ arms d => sc :: arms.flatMap (fun | .mk _ _ b => exprsOf b) ++ (d.map exprsOf).getD []
  | .if_ c t e => c :: exprsOf t ++ exprsOf e
  | .loop b => exprsOf b
  | _ => []

/-- The constructor name each structure's `construct` uses. -/
partial def ctorsE (acc : Std.HashMap Name String) : Expr → Std.HashMap Name String
  | .construct t c as => as.foldl (fun a (_, e) => ctorsE a e) (acc.insert t c)
  | .prim _ as | .call _ as => as.foldl ctorsE acc
  | .apply f as => as.foldl ctorsE (ctorsE acc f)
  | .field e _ => ctorsE acc e
  | .lambda _ _ b => (exprsOf b).foldl ctorsE acc
  | _ => acc

/-- The key of a consuming entry point: every array place of every parameter
it consumes (`cons`, the function's `consumes`), not only the consumed
places, so that an array of such a parameter passed through stays owned in
the result. A parameter it does not consume owns nothing: the host made no
promise about it and may still hold it, so an array of it in the result is
copied (`carry s t := (step s, t)`, Fixtures/HostStepDup.lean). -/
def fullKey (te : TyEnv) (f : FnDecl) (cons : Key) : Key :=
  (f.params.zip (cons ++ List.replicate f.params.length [])).map fun ((_, t), c) =>
    if c.isEmpty then [] else seqPaths te t

/-- The places of a value `e` of type `t`, through structure fields and pairs,
whose type is one of `tys`: where a consuming function's result may hold one
of its arguments unchanged (`consume_ret` clears their marks). -/
partial def placesOfType (te : TyEnv) (tys : List Ty) (e : Expr) (t : Ty) (depth : Nat := 4) : List Expr :=
  let here := if tys.contains t then [e] else []
  if depth == 0 then here else
  here ++ match t with
    | .prod a b => placesOfType te tys (.prim .prod_fst [e]) a (depth - 1) ++
        placesOfType te tys (.prim .prod_snd [e]) b (depth - 1)
    | _ => match structFields te t with
      | some (_, fs) => fs.flatMap fun (f, ft) => placesOfType te tys (.field e f) ft (depth - 1)
      | none => []

/-- The consuming entry point of exported `f` (`hostConsume`): its arguments
marked consumed, the owned variant `variant` called, and the arrays of the
result that the variant does not own (`owned`) copied. -/
def consumeWrapper (te : TyEnv) (f : FnDecl) (name variant : Name) (cons : Key) (owned : List Path)
    (freeze := false) : Option FnDecl := do
  let names := f.params.map (·.1)
  let res := (List.range (names.length + 1)).map (fun i => if i == 0 then "result" else s!"result{i}")
    |>.find? (!names.contains ·) |>.getD "result_"
  let label := match name with
    | .str _ s => s
    | n => n.toString
  let consumed := (f.params.zip (cons ++ List.replicate f.params.length [])).filter (!·.2.isEmpty) |>.map (·.1)
  let args := f.params.map fun (n, t) =>
    if consumed.contains (n, t) then .prim .consume_arg [.var n, .lit (.str s!"{label}: {n}")] else Expr.var n
  let missing := (seqPaths te f.ret).filter (!owned.contains ·)
  let copied ← copyPaths te (.var res) f.ret missing
  let (pre, out) := if missing.isEmpty then ([], res) else ([Stmt.let_ s!"{res}_" f.ret copied], s!"{res}_")
  -- Python (`freeze`): the paths of the result's arrays, lists the host
  -- now holds (`rt.consume_ret`, "Python" above); else the places that may
  -- be an argument returned unchanged (TypeScript's development checks)
  let marks := if freeze then (seqPaths te f.ret).map fun p => Expr.lit (.str (".".intercalate p))
    else (placesOfType te (consumed.map (·.2)) (.var out) f.ret).filter fun | .var _ => false | _ => true
  return { f with
    name, exported := true, requires := f.requires, contract := none,
    doc := some s!"Lean: `{f.name}`, consuming {", ".intercalate ((f.params.zip cons).filterMap fun ((n, _), c) => if c.isEmpty then none else some s!"`{n}`")}: its arrays are updated in place, so pass a value nothing else holds and never use it, or an array read from it, again",
    body := [.let_ res f.ret (.call variant args)] ++ pre ++ [.return_ (.prim .consume_ret (.var out :: marks))] }

/-! ## Fold functions bound to a name

Lean hoists a closed lambda out of the loop that uses it: `fx.foldl (·.push ·)
acc` inside a fold's function becomes `let f := fun a x => a.push x` before
the outer fold. A fold whose function is a variable is opaque to the
analysis, so its accumulator was copied on every push (samples/Go F2). A
lambda bound by `let`, closed (it mentions only its parameters and its own
locals) and used exactly once, as the function of a fold whose accumulator
holds arrays, is put back in place first (`inlineFoldFns`). -/

/-- The folds in `e` whose function is the variable `v`. -/
partial def foldFnUses (v : String) : Expr → Nat
  | .prim op (f :: rest) =>
    (if isFold op && (match f with | .var w => w == v | _ => false) then 1 else foldFnUses v f) +
      rest.foldl (· + foldFnUses v ·) 0
  | .prim _ [] | .lit _ | .var _ => 0
  | .call _ as => as.foldl (· + foldFnUses v ·) 0
  | .apply f as => as.foldl (· + foldFnUses v ·) (foldFnUses v f)
  | .field e _ => foldFnUses v e
  | .construct _ _ as => as.foldl (fun n (_, e) => n + foldFnUses v e) 0
  | .lambda _ _ b => (exprsOf b).foldl (· + foldFnUses v ·) 0

/-- `e` with the fold whose function is the variable `v` given `lam`. -/
partial def putFoldFn (v : String) (lam : Expr) : Expr → Expr
  | .prim op (f :: rest) =>
    let f' := if isFold op && (match f with | .var w => w == v | _ => false) then lam else putFoldFn v lam f
    .prim op (f' :: rest.map (putFoldFn v lam))
  | .call g as => .call g (as.map (putFoldFn v lam))
  | .apply f as => .apply (putFoldFn v lam f) (as.map (putFoldFn v lam))
  | .field e f => .field (putFoldFn v lam e) f
  | .construct t c as => .construct t c (as.map fun (n, e) => (n, putFoldFn v lam e))
  | .lambda ps r b => .lambda ps r (mapExprs (putFoldFn v lam) b)
  | e => e

mutual
/-- `inlineFoldFns` in every block of `e` (lambda bodies). -/
partial def inlineFoldFnsE (te : TyEnv) : Expr → Expr
  | .prim op as => .prim op (as.map (inlineFoldFnsE te))
  | .call g as => .call g (as.map (inlineFoldFnsE te))
  | .apply f as => .apply (inlineFoldFnsE te f) (as.map (inlineFoldFnsE te))
  | .field e f => .field (inlineFoldFnsE te e) f
  | .construct t c as => .construct t c (as.map fun (n, e) => (n, inlineFoldFnsE te e))
  | .lambda ps r b => .lambda ps r (inlineFoldFns te b)
  | e => e

/-- A closed lambda bound by `let` and used once, as the function of a fold
whose accumulator holds arrays, put in that fold (see above). -/
partial def inlineFoldFns (te : TyEnv) : List Stmt → List Stmt
  | [] => []
  | st :: rest =>
    let rest := inlineFoldFns te rest
    let st : Stmt := match st with
      | .let_ n t e => .let_ n t (inlineFoldFnsE te e)
      | .var_ n t e => .var_ n t (inlineFoldFnsE te e)
      | .assign ts => .assign (ts.map fun (n, e) => (n, inlineFoldFnsE te e))
      | .return_ e => .return_ (inlineFoldFnsE te e)
      | .if_ c a b => .if_ (inlineFoldFnsE te c) (inlineFoldFns te a) (inlineFoldFns te b)
      | .match_ sc ty arms d =>
        .match_ (inlineFoldFnsE te sc) ty (arms.map fun | .mk c bs b => .mk c bs (inlineFoldFns te b))
          (d.map (inlineFoldFns te))
      | .loop b => .loop (inlineFoldFns te b)
      | st => st
    match st with
    | .let_ f _ lam@(.lambda ps@((_, accTy) :: _) _ body) =>
      let free := (usesB [] body).map (fun (pl : String × Path) => pl.1) |>.filter fun v => !ps.any (·.1 == v) && !(boundIn body).contains v
      let uses := (usesB [] rest).filter (fun (pl : String × Path) => pl.1 == f) |>.length
      let folds := (exprsOf rest).foldl (· + foldFnUses f ·) 0
      if free.isEmpty && uses == 1 && folds == 1 && !(seqPaths te accTy).isEmpty then
        mapExprs (putFoldFn f lam) rest
      else st :: rest
    | _ => st :: rest
end

/-- The pass (TypeScript, Ruby, Java and Go; Python with `freeze`).
`sharedConsts`: the backend computes each constant (a function without
parameters) once and shares its value (Ruby), so no caller owns a
constant's result. -/
def run (mods : Array Module) (freeze := false) (sharedConsts := false) (hostConsume := false)
    (lists := true) : Array Module := Id.run do
  let allFns := mods.toList.flatMap (·.fns)
  let mut te : TyEnv := { lists }
  for m in mods do
    for d in m.types do te := { te with decls := te.decls.insert d.name d }
  for f in allFns do
    for e in exprsOf f.body do te := { te with ctors := ctorsE te.ctors e }
  -- a fold's function hoisted out of a loop, put back (see above)
  let mods : Array Module := mods.map fun m =>
    { m with fns := m.fns.map fun (f : FnDecl) => { f with body := inlineFoldFns te f.body } }
  let allFns := mods.toList.flatMap (·.fns)
  let fns : Std.HashMap Name FnDecl := allFns.foldl (fun m f => m.insert f.name f) {}
  let mut ctx : Ctx := { te, fns, consumable := {}, rets := {}, freeze }
  -- Python: host code gets tuples (and a constant's value may be cached)
  if freeze then
    for f in allFns do
      if f.exported || f.params.isEmpty then
        ctx := { ctx with rets := ctx.rets.insert (keyStr f.name (f.params.map fun _ => [])) [] }
  -- optimistic start: every parameter array consumed
  for f in allFns do
    ctx := { ctx with consumable := ctx.consumable.insert f.name (f.params.map fun (_, t) => seqPaths te t) }
  let mut results : Std.HashMap String (Name × Key × Result) := {}
  for i in [0:1000] do
    let mut changed := false
    -- what each function consumes
    for f in allFns do
      let old := ctx.consumable.getD f.name []
      if old.all (·.isEmpty) then continue
      let new := consumes ctx f
      let new := (old.zip new).map fun (a, b) => a.filter b.contains
      if new != old then
        changed := true
        ctx := { ctx with consumable := ctx.consumable.insert f.name new }
    -- every variant reachable from the functions as they are (and, with
    -- `hostConsume`, each exported function's consuming variant)
    let consumeRoots : List (Name × Key) := if !hostConsume then [] else
      allFns.filterMap fun f =>
        if f.exported && !(ctx.consumable.getD f.name []).all (·.isEmpty) then some (f.name, fullKey te f (ctx.consumable.getD f.name [])) else none
    let mut work : List (Name × Key) := allFns.map (fun f => (f.name, f.params.map fun _ => [])) ++ consumeRoots
    let mut seen : Std.HashSet String := {}
    results := {}
    while !work.isEmpty do
      let (fn, key) := work.head!
      work := work.tail!
      let ks := keyStr fn key
      if seen.contains ks then continue
      seen := seen.insert ks
      let some f := fns[fn]? | continue
      let r := analyze ctx f key
      results := results.insert ks (fn, key, r)
      let old := ctx.rets.getD ks (seqPaths te f.ret)
      let new := if sharedConsts && f.params.isEmpty then [] else old.filter r.ret.contains
      if new != old || !ctx.rets.contains ks then
        if new != old then changed := true
        ctx := { ctx with rets := ctx.rets.insert ks new }
      work := work ++ r.calls
    if !changed then break
    -- not settled (never seen): no owned results anywhere, which is safe
    if i == 999 then
      ctx := { ctx with rets := ctx.rets.fold (fun m k _ => m.insert k []) {} }
      for (ks, (fn, key, _)) in results.toList do
        if let some f := fns[fn]? then results := results.insert ks (fn, key, analyze ctx f key)
  -- names: an owned variant whose code is the original's is the original
  let taken : Std.HashSet Name := allFns.foldl (fun s f => s.insert f.name) {}
  let orig (f : FnDecl) := (results.get? (keyStr f.name (f.params.map fun _ => []))).map (·.2.2.body) |>.getD f.body
  -- reachability from the exported functions, through the final bodies
  let bodyOf (ks : String) : List Stmt := ((results.get? ks).map (·.2.2.body)).getD []
  let refs (b : List Stmt) : List Name := blockNames b
  -- variant placeholders → (function, key string)
  let mut refKey : Std.HashMap Name String := {}
  for (_, (fn, key, _)) in results.toList do
    refKey := refKey.insert (variantRef fn key) (keyStr fn key)
  let wasReachable : Std.HashSet Name := Id.run do
    let mut seen : Std.HashSet Name := {}
    let mut work := allFns.filter (·.exported) |>.map (·.name)
    while !work.isEmpty do
      let n := work.head!
      work := work.tail!
      if seen.contains n then continue
      seen := seen.insert n
      if let some f := fns[n]? then work := work ++ (refs f.body).filter fns.contains
    return seen
  -- reachable variants now (key strings)
  let mut live : Std.HashSet String := {}
  let consumers : List FnDecl := if !hostConsume then [] else
    allFns.filter fun f => f.exported && !(ctx.consumable.getD f.name []).all (·.isEmpty)
  -- each consuming variant with each `return` copying what it does not own
  -- (a constant's array, one array in two places): when that changes it, a
  -- hidden function of its own (`step_consuming`: not `step_consume`, which is the
  -- entry point's name in Ruby and Python), so that other callers of
  -- the variant do not copy
  let copying : Std.HashMap Name Result := consumers.foldl (init := {}) fun m f =>
    let rc := analyze { ctx with copyRet := some f.ret } f (fullKey te f (ctx.consumable.getD f.name []))
    match results.get? (keyStr f.name (fullKey te f (ctx.consumable.getD f.name []))) with
    | some (_, _, r) => if bodyEq rc.body r.body then m else m.insert f.name rc
    | none => m
  let mut work : List String := (allFns.filter fun f => f.exported || !wasReachable.contains f.name).map
    (fun f => keyStr f.name (f.params.map fun _ => [])) ++ consumers.flatMap fun f =>
      match copying[f.name]? with
      | some rc => rc.calls.map fun (g, k) => keyStr g k
      | none => [keyStr f.name (fullKey te f (ctx.consumable.getD f.name []))]
  while !work.isEmpty do
    let ks := work.head!
    work := work.tail!
    if live.contains ks then continue
    live := live.insert ks
    for n in refs (bodyOf ks) do
      if let some k := refKey[n]? then work := work ++ [k]
      else if let some f := fns[n]? then work := work ++ [keyStr n (f.params.map fun _ => [])]
  -- final names
  let mut names : Std.HashMap Name Name := {}
  let mut newFns : Std.HashMap Name (List FnDecl) := {}
  let mut usedNames := taken
  for f in allFns do
    let k0 := keyStr f.name (f.params.map fun _ => [])
    let keep0 := live.contains k0
    let variants := results.toList.filter fun (ks, (fn, key, _)) =>
      fn == f.name && !key.all (·.isEmpty) && live.contains ks
    let mut out : List FnDecl := if keep0 then [{ f with body := orig f }] else []
    let mut haveName := keep0
    for (_, (fn, key, r)) in variants.toArray.qsort (fun a b => a.1 < b.1) |>.toList do
      let ref := variantRef fn key
      if bodyEq r.body (orig f) && keep0 then
        names := names.insert ref f.name
      else if !haveName then
        names := names.insert ref f.name
        out := out ++ [{ f with body := r.body }]
        haveName := true
      else
        let mut n : Name := .str f.name "owned"
        let mut i := 2
        while usedNames.contains n do
          n := .str f.name s!"owned{i}"
          i := i + 1
        usedNames := usedNames.insert n
        names := names.insert ref n
        out := out ++ [{ f with name := n, body := r.body, exported := false }]
    newFns := newFns.insert f.name out
  -- consuming entry points (`hostConsume`): `stepConsume`, where the
  -- consuming variant is not the function itself (it updates in place)
  let mut wrappers : Std.HashSet Name := {}
  for f in consumers do
    let some (_, _, r) := results.get? (keyStr f.name (fullKey te f (ctx.consumable.getD f.name []))) | continue
    -- no update in place: nothing to gain
    if bodyEq r.body (orig f) then continue
    let base := match f.name with
      | .str p s => fun (sfx : String) => Name.str p (s ++ sfx)
      | n => fun (sfx : String) => Name.str n sfx
    let fresh (n0 : Name) (mk : Nat → Name) : Name := Id.run do
      let mut n := n0
      let mut i := 2
      while usedNames.contains n do
        n := mk i
        i := i + 1
      return n
    -- the variant with each `return` copying what it does not own (a
    -- constant's array, one array in two places): its own hidden function
    -- when that changes it, so other callers of the variant do not copy
    let mut vname := f.name
    let mut owned := r.ret
    if let some rc := copying[f.name]? then
      vname := fresh (.str f.name "consuming") fun i => .str f.name s!"consuming{i}"
      owned := rc.ret
      usedNames := usedNames.insert vname
      newFns := newFns.insert f.name ((newFns.getD f.name []) ++ [{ f with name := vname, body := rc.body, exported := false }])
    else
      let some v := names[variantRef f.name (fullKey te f (ctx.consumable.getD f.name []))]? | continue
      vname := v
    let n := fresh (base "Consume") fun i => base s!"Consume{i}"
    let some w := consumeWrapper te f n vname (ctx.consumable.getD f.name []) owned freeze | continue
    usedNames := usedNames.insert n
    wrappers := wrappers.insert n
    newFns := newFns.insert f.name ((newFns.getD f.name []) ++ [w])
  -- the modules
  let rename (f : FnDecl) : FnDecl := { f with body := renameCallsB names f.body }
  let fnsOut : Std.HashMap Name (List FnDecl) := newFns.fold (fun acc n fs => acc.insert n (fs.map rename)) {}
  -- users of each function, by module
  let mut users : Std.HashMap Name (List Name) := {}
  for m in mods do
    for f in m.fns do
      for g in (fnsOut.getD f.name []) do
        for r in refs g.body do
          let us := users.getD r []
          if !us.contains m.name then users := users.insert r (us ++ [m.name])
  return mods.map fun m =>
    let fs := m.fns.flatMap fun f => fnsOut.getD f.name []
    let newNames := fs.filterMap fun f => if m.fns.any (·.name == f.name) then none else some f.name
    let hidden := m.hidden ++ newNames.filter (!wrappers.contains ·)
    let shared := m.shared ++ newNames.filterMap fun n =>
      match (users.getD n []).filter (· != m.name) with
      | [] => none
      | us => some (n, us)
    { m with fns := fs, hidden, shared }

end Leanto.IR.Own
