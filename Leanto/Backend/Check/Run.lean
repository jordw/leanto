import Leanto.Backend.Check.Compare
import Leanto.Backend.Check.Read
/-!
# What generated code does, for all languages but Rust

`checkFn` runs a function that a reader has read (Read.lean) on unknown arguments and compares it with the proved tree
(Compare.lean). Here are statements and what the languages' values have in common; each language's `*Check.lean` says
what its expressions mean.
-/
namespace Leanto.Backend.Check
open Lean Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Read (X S Fun)

/-- A value of the text, and the type that the language takes it to have. -/
structure Val where
  id : Id
  ty : Option Ty
  deriving Inhabited
abbrev Vals := List (String × Val)
/-- The type of a value, as far as the value tells. -/
partial def told (e : Id) : M (Option Ty) := do
  if let some t ← ty? e then return some t
  match ← node e with
  | .str _ => return some .str
  | .ite _ a b => do match ← told a with | some t => return some t | none => told b
  | _ => return none
def val (e : Id) : M Val := do return ⟨e, ← told e⟩

/-! ## Values -/

def isNumber : Ty → Bool | .nat | .int | .char | .u _ => true | _ => false
/-- A type's constructors, for a value that isn't `null`. -/
def shape (v : Val) : M (Option Data) := do
  match ← held v.ty with | some (.data l) => return (← read).types.lookup l | _ => return none
/-- `v` is read as what it holds: it has to be known that it isn't `null`. -/
def present (v : Val) : M Unit := do
  let maybe ← match v.ty with
    | some (.data l) => pure (((← read).types.lookup l).any fun d => d.shape matches .nul | .opt)
    | _ => pure false
  if maybe then
    unless (← node (← again (← isNull v.id))) matches .bool false do throw s!"{← showId 4 v.id} may be null where a part of it is read"
/-- The constructor that a class makes, for each of the types that has one. -/
def classNamed (n : String) : M (List (String × Data × String × List (String × Ty))) := do
  let w ← read
  return w.types.filterMap fun (l, d) =>
    match d.shape, d.ctors with
    | .union, cs => (cs.find? fun (k, _) => w.cls d k == n).map fun (k, fs) => (l, d, k, fs)
    | .struct, [(k, fs)] | .nul, [_, (k, fs)] | .pair, [(k, fs)] => if d.base == n then some (l, d, k, fs) else none
    | _, _ => none
/-- Constructor `k` with these values for its fields, in order. -/
def made (l : String) (d : Data) (k : String) (fs : List (String × Ty)) (es : List Id) : M Val := do
  if fs.length ≠ es.length then throw s!"{d.base}.{k}: {es.length} fields"
  let t := Ty.data l
  if d.shape == .pair then return ⟨← mk (.tup es) t, t⟩
  let tag : List (String × Id) ← if d.shape == .union then pure [("tag", ← mk (.str k))] else pure []
  return ⟨← obj (tag ++ (fs.map (·.1)).zip es) t, t⟩
/-- Whether one of these classes made `v`. -/
def isAny (v : Val) (cls : List String) : M Id := do
  let some d ← shape v | throw s!"a test of the class of {← showId 4 v.id}"
  unless d.shape == .union do throw s!"a test of the class of a {d.base}"
  present v
  let w ← read
  let mut q ← mk (.bool false) bool
  for c in cls do
    let [(k, _)] := d.ctors.filter (w.cls d ·.1 == c) | throw s!"{c} is no class of {d.base}"
    let t ← eqs (← tag v.id) k
    q ← either q (again t)
  return q
/-- The one name of a constructor without fields that is written `n`. -/
def named (n : String) (want : Option Ty) : M (Option Val) := do
  let w ← read
  let all : List (String × String) := w.types.flatMap fun (l, d) => if d.shape == .enum then (d.ctors.filter (w.name d ·.1 == n)).map fun (k, _) => (l, k) else []
  let due : Option Ty ← held want
  let all : List (String × String) := match due with
    | some (.data l) => if all.any (·.1 == l) then all.filter (·.1 == l) else all
    | _ => all
  match (all.map (·.2)).eraseDups with
  | [k] => return some ⟨← mk (.str k), match all with | [(l, _)] => some (.data l) | _ => want⟩
  | _ => return none
/-- Field `f`, as it is written. -/
def field (v : Val) (f : String) : M Val := do
  let w ← read
  let some d ← shape v | throw s!".{f} of {← showId 4 v.id}: {repr v.ty}"
  present v
  let of (c : String × List (String × Ty)) : M (String × Ty) := do
    let [(f, t)] := c.2.filter (w.field ·.1 == f) | throw s!"no one field {f} of {d.base}"
    return (f, t)
  match d.shape, d.ctors with
  | .union, cs => do
    -- a field that all of the constructors have that it can still be
    let ks ← names (← tag v.id)
    let rec any : List (String × List (String × Ty)) → M (Id × Ty)
      | [] => do throw s!".{f} of {← showId 4 v.id}, which has no constructor"
      | [c] => do let (f, t) ← of c; return (← mem v.id f (some c.1), t)
      | c :: cs => do
        let (f', t) ← of c
        let (x, t') ← any cs
        if t != t' then throw s!".{f} of {← showId 4 v.id}, whose constructor isn't known"
        return (← pick (← eqs (← tag v.id) c.1) (mem v.id f' (some c.1)) (again x), t)
    let (x, t) ← any (cs.filter (ks.contains ·.1))
    return ⟨x, t⟩
  | .struct, [c] | .nul, [_, c] => do let (f, t) ← of c; return ⟨← mem v.id f (some c.1), t⟩
  | _, _ => throw s!".{f} of {d.base}"
/-- A field of what isn't `null`, by the name that the proved code has for it. -/
def part (v : Val) (f : String) : M Val := do
  let some d ← shape v | throw s!".{f} of {← showId 4 v.id}: {repr v.ty}"
  present v
  let (.nul, [_, (k, fs)]) := (d.shape, d.ctors) | throw s!".{f} of {d.base}"
  let some t := fs.lookup f | throw s!".{f} of {d.base}"
  return ⟨← mem v.id f (some k), t⟩
/-- Part `i` of a pair. -/
def nth (v : Val) (i : Nat) : M Val := do
  if let .tup es ← node v.id then match es[i]? with | some x => return ← val x | none => throw s!"part {i} of a pair"
  let some ⟨_, .pair, _, _, [(_, fs)]⟩ ← shape v | throw s!"part {i} of no pair"
  let some (_, t) := fs[i]? | throw s!"part {i} of a pair"
  return ⟨← idx v.id i, t⟩
/-- `head :: tail` -/
def cell (x xs : Id) (want : Option Ty) : M Val := do return ⟨← obj [("head", x), ("tail", xs)] want, want⟩
/-- The type of a list's elements, or an array's. -/
def elem (t : Option Ty) : M (Option Ty) := do
  match ← held t with
  | some (.arr t) => return some t
  | some (.data l) => return ((← read).types.lookup l).bind fun d => match d.ctors with | [_, (_, (_, t) :: _)] => some t | _ => none
  | _ => return none
def num (i : Int) (t : Ty) : M Val := do return ⟨← number i t, t⟩
def op (o : Op) (es : List Val) (t : Option Ty := none) : M Val := do
  let e ← prim o (es.map (·.id)) t
  return ⟨e, t <|> (← ty? e)⟩
def constant (v : Val) : M (Option Int) := do match ← node v.id with | .lit i _ => return some i | _ => return none
/-- `v` divided by a number that has to be positive: these round down, as Lean does. -/
def byPositive (o : Op) (a b : Val) : M Val := do
  unless (← constant b).any (· > 0) do throw "a divisor that may not be positive"
  op o [a, b]

/-- `a == b`, where a language compares what the values are. -/
def equal (a b : Val) : M Id := do
  if (← node a.id) matches .null then return ← isNull b.id
  if (← node b.id) matches .null then return ← isNull a.id
  if let (.str x, .str y) := (← node a.id, ← node b.id) then return ← mk (.bool (x == y)) bool
  let ta ← held a.ty; let tb ← held b.ty
  match ta <|> tb with
  | some .str => prim .strEq [a.id, b.id]
  | some (.data l) => do
    unless (← dataOf l).shape == .enum do throw s!"== of a {l}"
    match ← node a.id, ← node b.id with
    | _, .str k => eqs a.id k
    | .str k, _ => eqs b.id k
    | _, _ => throw "== of two names"
  | some t => if isNumber t && tb.all isNumber then prim .intEq [a.id, b.id] else throw s!"== of {repr t}"
  | none => throw s!"== of {← showId 4 a.id}"
def less (a b : Val) : M Id := do
  match ← held a.ty, ← held b.ty with
  | some .str, some .str => prim .strLt [a.id, b.id]
  | some t, some u => if isNumber t && isNumber u then prim .intLt [a.id, b.id] else throw "< of no numbers"
  | _, _ => throw "< of no numbers"
def comparisons : List String := ["==", "!=", "<", ">", "<=", ">="]
/-- The comparison `o`, if it is one. -/
def compared (o : String) (a b : Val) : M (Option Val) := do
  let of (e : Id) : M (Option Val) := return some ⟨e, bool⟩
  match o with
  | "==" => do of (← equal a b) | "!=" => do of (← not (← equal a b))
  | "<" => do of (← less a b) | ">" => do of (← less b a)
  | ">=" => do of (← not (← less a b)) | "<=" => do of (← not (← less b a))
  | _ => return none

/-- What an expression means, for the parts of one. -/
abbrev Value := X → Option Ty → M Val
/-- A number's low bits, if `m` is all ones. -/
def masked (x : Val) (m : Nat) : M Val := do
  let w := (m + 1).log2
  unless m > 0 && 2 ^ w == m + 1 do throw s!"& {m}"
  op (.uOfNat w) [x]
/-- `a >> b`, where `b` has to be less than the bits of `a`. -/
def shifted (a b : Val) : M Val := do
  let some (.u w) := a.ty | throw ">> of another type"
  if (← low w.log2 b.id) != b.id then throw "a shift that may be too far"
  return ⟨← mk (.prim (.uShr w) [a.id, b.id]) a.ty, a.ty⟩
def xor (a b : Val) : M Val := do
  let (some (.u v), some (.u w)) := (a.ty, b.ty) | throw "^ of another type"
  if v != w then throw "^ of two types"
  op (.uXor w) [a, b]
/-- An operation called by a name, its arguments in the order that the proved code has. -/
def opCall (value : Value) (o : Op) (es : List X) (want : Option Ty) : M Val := do
  match o, es with
  | .arrSet, [a, i, x] => do let a ← value a want; op o [a, ← value i (some .nat), ← value x (← elem a.ty)] a.ty
  | .arrPush, [a, x] => do let a ← value a want; op o [a, ← value x (← elem a.ty)] a.ty
  | .arrSlice, [a, i, j] => do let a ← value a want; op o [a, ← value i (some .nat), ← value j (some .nat)] a.ty
  | .arrAppend, [a, b] | .listRevAppend, [a, b] => do let a ← value a want; op o [a, ← value b (a.ty <|> want)] a.ty
  | .arrOfList, [a] => do
    let t := (← elem want).map fun t => Ty.data s!"List<{t.key}>"
    let a ← value a t
    op o [a] (want <|> (← elem a.ty).map .arr)
  | .arrToList, [a] => do
    let a ← value a ((← elem want).map .arr)
    op o [a] (want <|> (← elem a.ty).map fun t => .data s!"List<{t.key}>")
  | .strOfChars, [a] => do op o [← value a (some (.data "List<Char>"))]
  | .strLt, [_, _] | .strChars, [_] | .jsonTokens, [_] | .jsonQuote, [_] => do op o (← es.mapM (value · (some .str)))
  | .natRepr, [_] | .charOfNat, [_] | .natSub, [_, _] | .natDiv, [_, _] | .natMod, [_, _] => do op o (← es.mapM (value · (some .nat)))
  | .intToNat, [_] | .intDiv, [_, _] | .intMod, [_, _] => do op o (← es.mapM (value · (some .int)))
  | .uShr w, [_, _] | .uXor w, [_, _] | .uAdd w, [_, _] | .uSub w, [_, _] | .uMul w, [_, _] => do op o (← es.mapM (value · (some (.u w))))
  | .uOfNat _, [_] | .arrSize, [_] => do op o (← es.mapM (value · none))
  | o, _ => throw s!"{repr o} of {es.length} arguments"
/-- Element `i` of an array. -/
def element (a i : Val) : M Val := do
  let some t ← elem a.ty | throw s!"an element of {← showId 4 a.id}"
  op .arrGet [a, i] t
/-- A call of a function that was passed in. What it returns has to be checked, by what `due` says for a value of its type;
`got` is what checks it here. -/
def hostOf (value : Value) (due : Ty → String) (f : Val) (es : List X) (got : String := "") : M Val := do
  let some t := f.ty | throw "a call of no function"
  let (ts, r) := t.uncurry
  if ts.isEmpty || ts.length ≠ es.length then throw "a call with another number of arguments"
  if got != due r then throw s!"a callback's result checked by '{got}', not '{due r}'"
  return ⟨← hostCall f.id (← (ts.zip es).mapM fun (t, e) => return (← value e t).id), r⟩
/-- A call of the module's function that is written `n`. -/
def callOf (value : Value) (n : String) (es : List X) : M Val := do
  let w ← read
  let [g] := ((w.fns.filter (·.2 == n)).map (·.1)).eraseDups | throw s!"no one function {n}"
  let some (ts, r) := w.sigs.lookup g | throw s!"no function {n}"
  if ts.length ≠ es.length then throw s!"{n}: {es.length} arguments"
  return ⟨← mk (.call g (← (ts.zip es).mapM fun (t, e) => return (← value e t).id)) r, r⟩
/-- What a class makes of its fields, in order. A generic class makes values of several types: the one that is due, or the
first that has fields of these types. -/
def newOf (value : Value) (n : String) (es : List X) (want : Option Ty) : M (Option Val) := do
  let all := (← classNamed n)
  let due := match ← held want with | some (.data l) => all.filter (·.1 == l) | _ => []
  let of (c : String × Data × String × List (String × Ty)) (vs : List Val) : M (Option Val) := return some (← made c.1 c.2.1 c.2.2.1 c.2.2.2 (vs.map (·.id)))
  let fits (c : String × Data × String × List (String × Ty)) (vs : List Val) : Bool :=
    (c.2.2.2.zip vs).all fun ((_, t), v) => match v.ty with | none => true | some u => t == u || (isNumber t && isNumber u)
  if all.isEmpty then return none
  if all.any (·.2.2.2.length != es.length) then throw s!"{n}: {es.length} fields"
  match if due.isEmpty then all else due with
  | [c] => of c (← (c.2.2.2.zip es).mapM fun ((_, t), e) => value e t)
  | cs => do
    let vs ← es.mapM (value · none)
    match cs.find? (fits · vs) with | some c => of c vs | none => throw s!"no {n} of these fields"
/-- The logic that all of them have. -/
def logic (value : Value) (e : X) (want : Option Ty) : M (Option Val) := do
  let b (e : X) : M Id := return (← value e (some bool)).id
  match e with
  | .un "!" a => return some ⟨← not (← b a), bool⟩
  | .bin "&&" x y => return some ⟨← both (← b x) (b y), bool⟩
  | .bin "||" x y => return some ⟨← either (← b x) (b y), bool⟩
  | .cond q x y => do
    let i ← pick (← b q) (do return (← value x want).id) (do return (← value y want).id)
    return some ⟨i, want <|> (← told i)⟩
  | .isA e cls none => return some ⟨← isAny (← value e none) cls, bool⟩
  | .isNull e => return some ⟨← isNull (← value e none).id, bool⟩
  | _ => return none

/-! ## Statements -/

structure Sem where
  /-- An expression's value; the type is the one that is due, if one is. -/
  value : Vals → X → Option Ty → M Val
  /-- Whether a value is what a `case` names. -/
  isCase : Val → List X → M Id
  /-- A function's variables are all its own, and live as long as it runs. -/
  oneScope : Bool := false

partial def assigns : List S → List String
  | [] => []
  | s :: r => (match s with
    | .set x _ | .setF x _ _ => [x]
    | .block b | .loop b => assigns b
    | .ifS _ a b => assigns a ++ assigns b
    | .switch _ cs d => cs.flatMap (assigns ·.2.2) ++ assigns (d.getD [])
    | _ => []) ++ assigns r
/-- Those of them that were there before the statements: `own` are the ones declared since. -/
partial def escaping (own : List String) : List S → List String
  | [] => []
  | s :: r =>
    let own' := match s with | .decl x _ _ => x :: own | _ => own
    (match s with
    | .set x _ | .setF x _ _ => if own.contains x then [] else [x]
    | .block b | .loop b => escaping own b
    | .ifS _ a b => escaping own a ++ escaping own b
    | .switch _ cs d => cs.flatMap (escaping own ·.2.2) ++ escaping own (d.getD [])
    | _ => []) ++ escaping own' r
partial def X.uses (x : String) (e : X) : Bool :=
  let go := X.uses x
  match e with
  | .id y => x == y
  | .un _ e | .mem e _ | .dots e | .kw _ e | .isA e _ _ | .cast _ e | .isNull e => go e
  | .bin _ a b | .idx a b => go a || go b
  | .cond a b c | .slice a b c => go a || go b || go c
  | .call f es => go f || es.any go
  | .tup es | .arr es | .new _ es => es.any go
  | .obj _ fs => fs.any (go ·.2)
  | _ => false
partial def S.uses (x : String) (s : S) : Bool :=
  match s with
  | .decl _ _ e => e.any (X.uses x)
  | .set y e => X.uses x e || x == y
  | .setF y _ e => x == y || X.uses x e
  | .ret e | .run e => X.uses x e
  | .cont => false
  | .block b | .loop b => b.any (uses x)
  | .ifS q a b => X.uses x q || a.any (uses x) || b.any (uses x)
  | .switch e cs d => X.uses x e || cs.any (·.2.2.any (uses x)) || (d.getD []).any (uses x)

def putVal (ρ : Vals) (x : String) (v : Val) : Vals :=
  match ρ with | [] => [] | (y, w) :: ρ => if x == y then (y, v) :: ρ else (y, w) :: putVal ρ x v

structure Of where
  sem : Sem
  args : Nat
  ret : Ty

mutual
/-- `q` as a test, where what is after `&&` runs only if it has to; a name that it gives a value is there where it holds. -/
partial def tests (o : Of) (ρ : Vals) (q : X) (yes no : Vals → M T) : M T := do
  match q with
  | .un "!" q => tests o ρ q no yes
  | .bin "&&" a b => tests o ρ a (fun ρ => tests o ρ b yes no) no
  | .bin "||" a b => tests o ρ a yes (fun ρ => tests o ρ b yes no)
  | .cond c a b => tests o ρ c (fun ρ => tests o ρ a yes no) (fun ρ => tests o ρ b yes no)
  | .isA e cls (some y) => do
    let v ← o.sem.value ρ e none
    test (← isAny v cls) (yes ((y, v) :: ρ)) (do no ((y, ⟨← mk .undef, none⟩) :: ρ))
  | q => do test (← o.sem.value ρ q (some bool)).id (yes ρ) (no ρ)
partial def tree (o : Of) (ρ : Vals) (e : X) (want : Option Ty) (k : Val → M T) : M T := do
  match e with
  | .cond q a b => tests o ρ q (fun ρ => tree o ρ a want k) (fun ρ => tree o ρ b want k)
  | .bin "&&" .. | .bin "||" .. | .un "!" _ => do
    match ← branching (do return (← o.sem.value ρ e want).id) with
    | some v => k ⟨v, bool⟩
    | none => tests o ρ e (fun _ => do k ⟨← mk (.bool true) bool, bool⟩) (fun _ => do k ⟨← mk (.bool false) bool, bool⟩)
  | e => do k (← o.sem.value ρ e want)
/-- `e`, whose value gets a name in what `k` does. -/
partial def giving (o : Of) (ρ : Vals) (e : X) (want : Option Ty) (k : Val → M T) : M T := do
  match e with
  | .cond .. => return .bind want (← tree o ρ e want fun v => leaf .val v.id) fun i => (do k ⟨i, want <|> (← told i)⟩ : M T)
  | .bin "&&" .. | .bin "||" .. | .un "!" _ => return .bind (some bool) (← tree o ρ e want fun v => leaf .val v.id) fun i => k ⟨i, bool⟩
  | e => do
    let v ← o.sem.value ρ e want
    let t := want <|> v.ty
    return .bind t (← leaf .val v.id) fun i => (do k ⟨i, t <|> (← told i)⟩ : M T)
partial def runs (o : Of) (ρ : Vals) (ss : List S) (k : Vals → M T) : M T := do
  let scope (ρ ρ' : Vals) : Vals := if o.sem.oneScope then ρ' else ρ'.drop (ρ'.length - ρ.length)
  let inner (ρ : Vals) (b : List S) (r : List S) : M T := runs o ρ b fun ρ' => runs o (scope ρ ρ') r k
  /- `s` gives `x` a value, in one way or another. -/
  let one (x : String) (t : Option Ty) (ρ : Vals) (s : S) (r : List S) : M T := do
    let t' ← runs o ρ [s] fun ρ => match ρ.lookup x with | some v => leaf .val v.id | none => throw s!"{x} without a value"
    return .bind t t' fun i => (do runs o (putVal ρ x ⟨i, t <|> (← told i)⟩) r k : M T)
  match ss with
  | [] => k ρ
  | .decl x ty (some e) :: r => giving o ρ e ((← read).typed ty) fun v => runs o ((x, v) :: ρ) r k
  | .decl x ty none :: s :: r => do
    let t := (← read).typed ty
    let ρ := (x, ⟨← mk .undef, t⟩) :: ρ
    if (escaping [] [s]).any (· == x) && (escaping [] [s]).all (· == x) then one x t ρ s r else runs o ρ (s :: r) k
  | .decl .. :: [] => k ρ
  | .set x e :: r => do
    let old := ρ.lookup x
    if old.isNone && !o.sem.oneScope then throw s!"no variable {x}"
    giving o ρ e (old.bind (·.ty)) fun v => runs o (if old.isSome then putVal ρ x v else (x, v) :: ρ) r k
  | .setF x f e :: r => do
    let some v := ρ.lookup x | throw s!"no variable {x}"
    let some ⟨_, .struct, _, _, [(_, fs)]⟩ ← shape v | throw s!"{x}.{f} = of no structure"
    let w ← read
    let [(f, t)] := fs.filter (w.field ·.1 == f) | throw s!"no one field {f}"
    let e ← o.sem.value ρ e t
    runs o (putVal ρ x ⟨← spread v.id [(f, e.id)], v.ty⟩) r k
  | .ret e :: _ => tree o ρ e o.ret fun v => leaf .ret v.id
  | .cont :: _ => return .cont ((ρ.drop (ρ.length - o.args)).map (·.2.id)) (← get).trace
  | .block b :: r => inner ρ b r
  | s@(.ifS q a b) :: r => do
    if let some x ← only ρ s r then return ← one x none ((x, ⟨← mk .undef, none⟩) :: ρ) s r
    tests o ρ q (inner · a r) (inner · b r)
  | s@(.switch e cs d) :: r => do
    if let some x ← only ρ s r then return ← one x none ((x, ⟨← mk .undef, none⟩) :: ρ) s r
    let v ← o.sem.value ρ e none
    let rec cases : List (List X × Option String × List S) → M T
      | [] => match d with | some d => inner ρ d r | none => return .unreachable
      | (ls, y, b) :: cs => do
        test (← o.sem.isCase v ls) (match y with | some y => runs o ((y, v) :: ρ) b fun ρ' => runs o (scope ρ ρ') r k | none => inner ρ b r) (cases cs)
    cases cs
  | .loop _ :: _ => throw "a loop that isn't the whole function"
  | .run _ :: _ => throw "a value that nothing keeps"
where
  /-- The new variable that `s` gives a value, if what follows needs just one. -/
  only (ρ : Vals) (s : S) (r : List S) : M (Option String) := do
    if !o.sem.oneScope then return none
    let xs := (assigns [s]).eraseDups
    if xs.any fun x => (ρ.lookup x).isSome then return none
    match xs.filter fun x => r.any (S.uses x) with | [x] => return some x | _ => return none
end

/-- `g`, which was read from a text, does what `f` does, or why it might not. -/
def checkFn (sem : Sem) (w : World) (name : String) (f : JFn) (g : Fun) : Except String Unit := do
  if some g.name != w.fns.lookup name then throw s!"the function is {g.name}"
  let some (ts, r) := w.sigs.lookup name | throw s!"no function {name}"
  if g.params.length ≠ f.params.length || ts.length ≠ f.params.length then throw "another number of arguments"
  let (loop, body) := match g.body with | [.loop b] => (true, b) | b => (false, b)
  if loop != f.loop then throw "a loop"
  let go : M Unit := do
    let args ← ts.mapM fun t => fresh (some t)
    let a ← jrun f.params.length (f.params.zip args).reverse f.body fun _ => throw "proved code without an end"
    modify ({ · with trace := [] })
    let ρ : Vals := ((g.params.map (·.1)).zip ((args.zip ts).map fun (i, t) => ⟨i, some t⟩)).reverse
    let b ← runs ⟨sem, args.length, r⟩ ρ body fun ρ =>
      if loop then return .cont ((ρ.drop (ρ.length - args.length)).map (·.2.id)) (← get).trace else throw "no result"
    compare a b
  discard <| (go.run { w with ints := true }).run {}

end Leanto.Backend.Check
