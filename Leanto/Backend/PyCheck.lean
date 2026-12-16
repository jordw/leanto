import Leanto.Backend.PyAst
import Leanto.Backend.RustCheck
import Leanto.Backend.GoCheck

/-!
# The checker that accepts a Python tree for an IR function

The Python backend builds a body's tree with unproved code (`Python.exprP`,
`Python.stmtT`: types, spellings, layout) and this file is the small part that is
proved: `chkFn` compares the finished tree with the IR declaration it claims to
implement, node by node, and says yes only when they are the same program up to
spelling (`PyE`) and layout. `Correctness/Target/Py/Check.lean` proves that when it
says yes, the tree evaluates (`Correctness/Target/Py/Sem.lean`) exactly as the IR
does, in every state.

**Kinds.** Python, unlike the IR, does not convert a value where it is bound: the IR
turns an array bound at a `List` type into a list and back, and a numeral bound at a
fixed-width type into that width's number (`Eval.coerce`). A Python `x = e` binds
what `e` is. The two agree when the conversion has nothing to do, and the checker
proves that it has not: every expression is checked at a `Kind`, which says what the
value is (`lst`: a list; `arr`: an array; `sq`: one of the two) or is not (`uw`: not
an untagged `Nat`; `sw`: neither `Nat` nor `Int`), and a binding of type `t` needs its
value at `tyKind t`, a kind on which `coerce t` is the identity. Where the printer
could not tell, it spells the conversion (`PExpr.coerce`: `rt.as_list`,
`rt.as_array`), which is accepted as the whole value of a `let`, a `var` or an
argument of a call, on a sequence (`coerceKind`).

A list kind says the value *is* a list, not only that it is not an array, as the
TypeScript checker's (Leanto/Backend/TSCheck.lean): a `match` on a list then binds
its `tail` to a list, which a function on lists needs to call itself on the tail.
So a function's parameters are lists where its types say so (the theorem's premise
on the arguments, which the encoding of Lean values meets), and a call's result is a
list because the callee's body was checked to return one: calls are checked against
signatures `sig` of functions that have checked trees (`pyOkSet`,
Leanto/EndToEnd/Python.lean).

Each variable has one kind in a function (`kindsOf`), as in the TypeScript checker:
its binding type's, and `lst` for the `tail` a `match` on a list binds.

**Closures.** A Python `lambda` or local `def` resolves the variables it captures
when it runs (the Python language reference, "Resolution of names"); the IR's closure
copies them when it is made. They agree when the captured variable is not bound again
before the closure runs: the function assigns no captured variable (`capturesOk`, the
Go checker's rule), a captured variable bound inside a loop (bound again on the next
iteration) is passed as a default argument of a `def` (`x=x`, evaluated when the
`def` runs: the Python language reference, "Function definitions"), and a closure's
parameters have types on which the IR's conversion is the identity (`tyKind = any`),
so that its body, checked here, means the IR closure (`Sem.lean`).
-/

namespace Leanto.Backend.Python.Ast

open Leanto.IR
open Leanto.Backend.Rust.Ast (tyEq tysEq litEq paramsEq)
open Lean (Name)

/-- What a value is not, beyond what its type says: the kinds on which the IR's
`coerce` at a binding type is the identity. -/
inductive Kind where
  | any
  /-- a list (`coerce (.list _)` is the identity) -/
  | lst
  /-- an array (`coerce (.array _)`) -/
  | arr
  /-- a list or an array (`coerce` to either is a sequence of its kind) -/
  | sq
  /-- not an untagged `Nat` (`coerce (.uint _)`) -/
  | uw
  /-- neither an untagged `Nat` nor an `Int` (`coerce (.sint _)`) -/
  | sw
  deriving DecidableEq, Repr, Inhabited

/-- A value of kind `k` is one of kind `k'`. -/
def Kind.le (k k' : Kind) : Bool := k' == .any || k == k' || (k' == .sq && (k == .lst || k == .arr))

/-- The kinds every value other than a number or a sequence has (a record, a closure, a
string): it is not an untagged number, so not a list or an array either. -/
def Kind.weak (k : Kind) : Bool := k == .any || k == .uw || k == .sw

/-- The kind a conversion to `t` needs of its operand to give a value of `tyKind t`: a
sequence, for a list or an array type (`coerce` gives one of the type's kind). -/
def coerceKind : Ty → Kind
  | .list _ | .array _ => .sq
  | _ => .any

/-- The kind on which `coerce t` is the identity. -/
def tyKind : Ty → Kind
  | .list _ => .lst
  | .array _ => .arr
  | .uint _ => .uw
  | .sint _ => .sw
  | _ => .any

/-- A literal's value is of kind `k`: a numeral of `any`, the others of the weak kinds. -/
def litOk (k : Kind) : Lit → Bool
  | .nat _ => k == .any
  | _ => k.weak

/-! ## The primitives whose result is of a known kind

Each entry is proved against `evalPrim` (Correctness/Target/Py/Kinds.lean). -/

/-- A primitive whose result is always a list. -/
def alwaysList : Prim → Bool
  | .list_nil | .list_range | .list_replicate | .list_zip | .string_to_list | .stack_new
  | .stack_push | .list_drop | .string_split_on => true
  | _ => false

/-- A primitive whose result is always an array. -/
def alwaysArray : Prim → Bool
  | .array_empty | .array_push | .array_set | .array_extract | .array_modify | .array_filter
  | .string_to_utf8 | .array_erase_idx_bang => true
  | _ => false

/-- A primitive whose result is a sequence of the kind of its argument at the position
given (`seqVal` of `seqOf` of that argument). -/
def seqPos : Prim → Option Nat
  | .list_cons | .list_take | .list_dropn | .list_map | .list_map_idx | .list_filter
  | .list_filter_map | .list_zip_with => some 1
  | .list_reverse | .list_zip_idx | .list_erase_idx | .list_merge_sort => some 0
  | _ => none

/-- The fixed-width primitives whose result is never an untagged number. -/
def uintTagged (o : String) : Bool := o != "to_nat"
def sintTagged (o : String) : Bool := o != "to_nat" && o != "to_int"

/-- The kinds `op`'s `n` operands must have for its result to be of kind `k`. -/
def primArgs (op : Prim) (k : Kind) (n : Nat) : Option (List Kind) :=
  let anys := List.replicate n Kind.any
  match k with
  | .any => some anys
  | .lst =>
    if alwaysList op then some anys
    else if decide (op = .array_to_list) then some [.arr]
    else if decide (op = .list_append) then some [.lst, .any]
    else match seqPos op with
      | some i => some (anys.set i .lst)
      | none => none
  | .arr =>
    if alwaysArray op then some anys
    else if decide (op = .array_to_list) then some [.lst]
    else if decide (op = .list_append) then some [.arr, .arr]
    else match seqPos op with
      | some i => some (anys.set i .arr)
      | none => none
  | .sq =>
    if alwaysList op || alwaysArray op then some anys
    else if decide (op = .array_to_list) then some [.sq]
    else match seqPos op with
      | some i => some (anys.set i .sq)
      | none => none
  | .uw => match op with
    | .uint _ o => if uintTagged o then some anys else none
    | _ => none
  | .sw => match op with
    | .sint _ o => if sintTagged o then some anys else none
    | _ => none

/-- The kind a primitive's spelling was chosen for (`PExpr.prim`'s `ak`). -/
def akKind : Option Bool → Kind
  | some true => .arr
  | some false => .lst
  | none => .any

/-- The kind that is both `k` and `k'`, when one is a case of the other. -/
def Kind.meet (k k' : Kind) : Option Kind :=
  if k.le k' then some k else if k'.le k then some k' else none

/-- `Kind.meet`, operand by operand. -/
def meets : List Kind → List Kind → Option (List Kind)
  | [], [] => some []
  | k :: ks, k' :: ks' => match k.meet k', meets ks ks' with
    | some m, some ms => some (m :: ms)
    | _, _ => none
  | _, _ => none

/-- What the checker knows of the program and the function. -/
structure PCx where
  /-- The parameter and result types of each function of the program. -/
  sig : Name → Option (List Ty × Ty)
  /-- The kind of each variable of the function (`kindsOf`). -/
  kind : String → Kind
  /-- The function's result type. -/
  ret : Ty

/-- The kind a match needs of its scrutinee: a list when an arm binds a variable of a
kind other than `any` (the `tail` of `cons`, `chkArms`). -/
def armsKind (cx : PCx) (arms : List PArm) : Kind :=
  if arms.any (fun | .mk _ bs _ _ _ => bs.any fun (_, l) => cx.kind l != .any) then .lst else .any

/-! ## The check -/

mutual
/-- The tree `r` is the expression `e`, whose value is of kind `k`. -/
def chkE (cx : PCx) (k : Kind) : PExpr → Expr → Bool
  | .var x _, .var y => x == y && (cx.kind y).le k
  | .lit l _, .lit m => litEq l m && litOk k m
  | .call f _ as, .call g bs =>
    f == g && match cx.sig f with
      | some (ps, r) => (tyKind r).le k && chkArgs cx ps as bs
      | none => false
  -- an operand has the kind the result needs and the one the spelling was chosen for: one
  -- check at their meet (a check at each doubles the work at every level of nesting)
  | .prim op _ ak as, .prim op' bs =>
    decide (op = op') && match primArgs op k as.length with
      | some ks => (match meets ks (ak.map akKind) with
        | some ms => chkEsK cx ms as bs
        | none => false)
      | none => false
  | .field r f _, .field e g => k == .any && f == g && chkE cx .any r e
  | .construct t c _ fs, .construct t' c' as => k.weak && t == t' && c == c' && chkFs cx fs as
  | .apply f _ as, .apply g bs => k == .any && chkE cx .any f g && chkEsK cx (as.map fun _ => .any) as bs
  | .lam ps r b _, .lambda ps' r' b' =>
    k.weak && paramsEq ps ps' && tyEq r r' && ps.all (fun (_, t) => tyKind t == .any) &&
      chkB { cx with kind := cx.kind, ret := r } b b'
  | _, _ => false

/-- The trees `rs` are the expressions `es`, of the kinds `ks`. -/
def chkEsK (cx : PCx) : List Kind → List PExpr → List Expr → Bool
  | [], [], [] => true
  | k :: ks, r :: rs, e :: es => chkE cx k r e && chkEsK cx ks rs es
  | _, _, _ => false

/-- The arguments of a call of a function with parameter types `ts`: each bound at
its parameter's type (`chkBound`, written out: structural recursion). -/
def chkArgs (cx : PCx) : List Ty → List PExpr → List Expr → Bool
  | [], [], [] => true
  | t :: ts, r :: rs, e :: es =>
    (match r with
     | .coerce t' _ r' => tyEq t' t && chkE cx (coerceKind t) r' e
     | r => chkE cx (tyKind t) r e) && chkArgs cx ts rs es
  | _, _, _ => false

def chkFs (cx : PCx) : List PField → List (String × Expr) → Bool
  | [], [] => true
  | .mk f r :: rs, (n, e) :: es => f == n && chkE cx .any r e && chkFs cx rs es
  | _, _ => false

def chkAssign (cx : PCx) : List PAssign → List (String × Expr) → Bool
  | [], [] => true
  | .mk x _ r :: ts, (n, e) :: us => x == n && chkE cx (cx.kind x) r e && chkAssign cx ts us
  | _, _ => false

/-- The statement `s` is the IR statement `st`. -/
def chkS (cx : PCx) : PStmt → Stmt → Bool
  | .let_ x _ ty m _ e, .let_ n ty' e' =>
    !m && x == n && tyEq ty ty' && (tyKind ty).le (cx.kind x) &&
      (match e with
       | .coerce t' _ r => tyEq t' ty && chkE cx (coerceKind ty) r e'
       | r => chkE cx (tyKind ty) r e')
  | .let_ x _ ty m _ e, .var_ n ty' e' =>
    m && x == n && tyEq ty ty' && (tyKind ty).le (cx.kind x) &&
      (match e with
       | .coerce t' _ r => tyEq t' ty && chkE cx (coerceKind ty) r e'
       | r => chkE cx (tyKind ty) r e')
  | .declare x _ ty _, .declare n ty' => x == n && tyEq ty ty'
  | .assign ts, .assign us => chkAssign cx ts us
  | .if_ c t e _, .if_ c' t' e' => chkE cx .any c c' && chkB cx t t' && chkB cx e e'
  | .loop b, .loop b' => chkB cx b b'
  | .continue_, .continue_ => true
  | .ret e, .return_ e' => chkE cx (tyKind cx.ret) e e'
  | .unreachable _, .unreachable_ => true
  | .match_ r ty arms d _ _, .match_ e ty' arms' d' =>
    chkE cx (armsKind cx arms) r e && tyEq ty ty' && chkArms cx (armsKind cx arms) arms arms' &&
      chkD cx d d'
  | _, _ => false

/-- The arms of a match on a value of kind `sk`: a binding of any kind, or (on a list)
the `tail` of `cons`, a list. -/
def chkArms (cx : PCx) (sk : Kind) : List PArm → List Arm → Bool
  | [], [] => true
  | .mk c bs _ _ b :: rs, .mk c' bs' b' :: es =>
    c == c' && bs == bs' && bs.all (fun (f, l) => cx.kind l == .any ||
        (sk == .lst && c == "cons" && f == "tail" && cx.kind l == .lst)) && chkB cx b b' &&
      chkArms cx sk rs es
  | _, _ => false

def chkD (cx : PCx) : Option (List PStmt) → Option (List Stmt) → Bool
  | none, none => true
  | some b, some b' => chkB cx b b'
  | _, _ => false

def chkB (cx : PCx) : List PStmt → List Stmt → Bool
  | [], [] => true
  | s :: ss, st :: sts => chkS cx s st && chkB cx ss sts
  | _, _ => false
end

/-- The value `r` bound at type `t` is `e`, converted by `coerce t` to itself: of kind
`tyKind t`, or converted by the tree (`coerce t`). (`chkArgs` and `chkS` write it out.) -/
def chkBound (cx : PCx) (t : Ty) : PExpr → Expr → Bool
  | .coerce t' _ r, e => tyEq t' t && chkE cx (coerceKind t) r e
  | r, e => chkE cx (tyKind t) r e

/-! ## The kinds of a function's variables -/

mutual
/-- The kinds the bindings of a block give their variables, in order (into lambdas). -/
partial def kindsB (acc : List (String × Kind)) : List Stmt → List (String × Kind)
  | [] => acc
  | st :: rest => kindsB (kindsS acc st) rest

partial def kindsS (acc : List (String × Kind)) : Stmt → List (String × Kind)
  | .let_ n t e | .var_ n t e => kindsE (acc ++ [(n, tyKind t)]) e
  | .declare n t => acc ++ [(n, tyKind t)]
  | .loop b => kindsB acc b
  | .if_ c t e => kindsB (kindsB (kindsE acc c) t) e
  | .match_ sc ty arms d =>
    kindsArms ty (match d with | some b => kindsB (kindsE acc sc) b | none => kindsE acc sc) arms
  | .return_ e => kindsE acc e
  | .assign ts => kindsEs acc (ts.map (·.2))
  | _ => acc

partial def kindsArms (ty : Ty) (acc : List (String × Kind)) : List Arm → List (String × Kind)
  | [] => acc
  | .mk c bs b :: arms =>
    -- the `tail` of a match on a list is a list
    let tails := match ty with
      | .list _ => if c == "cons" then (bs.filter (·.1 == "tail")).map fun (_, l) => (l, Kind.lst) else []
      | _ => []
    kindsArms ty (kindsB (acc ++ tails) b) arms

partial def kindsE (acc : List (String × Kind)) : Expr → List (String × Kind)
  | .lambda _ _ b => kindsB acc b
  | .call _ as | .prim _ as => kindsEs acc as
  | .apply f as => kindsEs (kindsE acc f) as
  | .field e _ => kindsE acc e
  | .construct _ _ fs => kindsFs acc fs
  | _ => acc

partial def kindsEs (acc : List (String × Kind)) : List Expr → List (String × Kind)
  | [] => acc
  | e :: es => kindsEs (kindsE acc e) es

partial def kindsFs (acc : List (String × Kind)) : List (String × Expr) → List (String × Kind)
  | [] => acc
  | (_, e) :: fs => kindsFs (kindsE acc e) fs
end

/-- The kind of each variable of `d`: a parameter's and a local's from the type of its
first binding (`tyKind`), else `any` (a match binding, a closure's parameter). -/
def kindsOf (d : FnDecl) : String → Kind :=
  let tab := kindsB (d.params.map fun (n, t) => (n, tyKind t)) d.body
  fun n => (tab.lookup n).getD .any

/-- The program's signatures, for calls. -/
def sigsOf (fns : Std.HashMap Name FnDecl) : Name → Option (List Ty × Ty) :=
  fun f => (fns[f]?).map fun d => (d.params.map (·.2), d.ret)

/-! ## Closures -/

mutual
/-- The locals bound inside a loop of a tree block (`inLoop`: the block is in one). -/
partial def loopBindsB (inLoop : Bool) (b : List PStmt) : List String := b.flatMap (loopBindsS inLoop)

partial def loopBindsS (inLoop : Bool) : PStmt → List String
  | .let_ x _ _ _ _ e => (if inLoop then [x] else []) ++ loopBindsE inLoop e
  | .declare x .. => if inLoop then [x] else []
  | .assign ts => ts.flatMap fun | .mk _ _ e => loopBindsE inLoop e
  | .if_ c t e _ => loopBindsE inLoop c ++ loopBindsB inLoop t ++ loopBindsB inLoop e
  | .loop b => loopBindsB true b
  | .ret e => loopBindsE inLoop e
  | .match_ r _ arms d _ _ =>
    loopBindsE inLoop r ++ arms.flatMap (fun | .mk _ bs _ _ b => (if inLoop then bs.map (·.2) else []) ++ loopBindsB inLoop b) ++
      (d.map (loopBindsB inLoop)).getD []
  | _ => []

partial def loopBindsE (inLoop : Bool) : PExpr → List String
  | .call _ _ as | .prim _ _ _ as => as.flatMap (loopBindsE inLoop)
  | .apply f _ as => loopBindsE inLoop f ++ as.flatMap (loopBindsE inLoop)
  | .field e _ _ | .coerce _ _ e => loopBindsE inLoop e
  | .construct _ _ _ fs => fs.flatMap fun | .mk _ e => loopBindsE inLoop e
  -- a closure's body runs in a frame of its own: its loops bind its own locals
  | .lam _ _ b _ => loopBindsB false b
  | _ => []
end

mutual
/-- The IR locals a tree block reads (`var` nodes), with their Python names. -/
partial def readsTB (b : List PStmt) : List (String × String) := b.flatMap readsTS

partial def readsTS : PStmt → List (String × String)
  | .let_ _ _ _ _ _ e | .ret e => readsTE e
  | .assign ts => ts.flatMap fun | .mk _ _ e => readsTE e
  | .if_ c t e _ => readsTE c ++ readsTB t ++ readsTB e
  | .loop b => readsTB b
  | .match_ r _ arms d _ _ => readsTE r ++ arms.flatMap (fun | .mk _ _ _ _ b => readsTB b) ++ (d.map readsTB).getD []
  | _ => []

partial def readsTE : PExpr → List (String × String)
  | .var x id => [(x, id)]
  | .call _ _ as | .prim _ _ _ as => as.flatMap readsTE
  | .apply f _ as => readsTE f ++ as.flatMap readsTE
  | .field e _ _ | .coerce _ _ e => readsTE e
  | .construct _ _ _ fs => fs.flatMap fun | .mk _ e => readsTE e
  | .lam _ _ b _ => readsTB b
  | _ => []
end

mutual
/-- The locals a tree block binds, at any depth outside closures. -/
partial def bindsTB (b : List PStmt) : List String := b.flatMap fun
  | .let_ x .. | .declare x .. => [x]
  | .if_ _ t e _ => bindsTB t ++ bindsTB e
  | .loop b => bindsTB b
  | .match_ _ _ arms d _ _ => arms.flatMap (fun | .mk _ bs _ _ b => bs.map (·.2) ++ bindsTB b) ++ (d.map bindsTB).getD []
  | _ => []
end

mutual
/-- Every closure in the tree captures a variable bound in a loop (`loopy`) only as a
default argument of its `def` (`x=x`, written in its `def` line). -/
partial def lateOkB (loopy : List String) (b : List PStmt) : Bool := b.all (lateOkS loopy)

partial def lateOkS (loopy : List String) : PStmt → Bool
  | .let_ _ _ _ _ _ e | .ret e => lateOkE loopy e
  | .assign ts => ts.all fun | .mk _ _ e => lateOkE loopy e
  | .if_ c t e _ => lateOkE loopy c && lateOkB loopy t && lateOkB loopy e
  | .loop b => lateOkB loopy b
  | .match_ r _ arms d _ _ => lateOkE loopy r && arms.all (fun | .mk _ _ _ _ b => lateOkB loopy b) &&
    ((d.map (lateOkB loopy)).getD true)
  | _ => true

partial def lateOkE (loopy : List String) : PExpr → Bool
  | .call _ _ as | .prim _ _ _ as => as.all (lateOkE loopy)
  | .apply f _ as => lateOkE loopy f && as.all (lateOkE loopy)
  | .field e _ _ | .coerce _ _ e => lateOkE loopy e
  | .construct _ _ _ fs => fs.all fun | .mk _ e => lateOkE loopy e
  | .lam ps _ b form =>
    let own := ps.map (·.1) ++ bindsTB b
    let caps := (readsTB b).filter fun (x, _) => !own.contains x && loopy.contains x
    let defaulted (id : String) : Bool := match form with
      | .def_ _ sig => (sig.splitOn s!"{id}={id}").length > 1
      | _ => false
    caps.all (fun (_, id) => defaulted id) &&
      -- inside the closure, its own loops bind afresh at each call of it
      lateOkB (loopy ++ loopBindsB false b) b
  | _ => true
end

/-- No closure in `pf` (the tree of `d`) can see a variable bound after it was made:
`d` assigns none it captures (`Go.Ast.capturesOk`), and one bound in a loop is a
default argument (`lateOkB`). -/
def capturesOk (pf : PFn) (d : FnDecl) : Bool :=
  Leanto.Backend.Go.Ast.capturesOk d && lateOkB (loopBindsB false pf.body) pf.body

/-- The function tree `pf` is the declaration `d` of a program with signatures `sig`:
the same parameters, of their types' kinds (`kindsOf`), and a body the check accepts. -/
def chkFn (sig : Name → Option (List Ty × Ty)) (pf : PFn) (d : FnDecl) : Bool :=
  let kind := kindsOf d
  pf.name == d.name && pf.params.length == d.params.length &&
  (pf.params.zip d.params).all (fun ((a, s), (b, t)) => a == b && tyEq s t && kind b == tyKind t) &&
  tyEq pf.ret d.ret && chkB { sig, kind, ret := d.ret } pf.body d.body


end Leanto.Backend.Python.Ast
