import Leanto.Backend.Go.GoPrint
import Leanto.Backend.Rust.RustRead
/-!
# Whether generated Rust is the program it was written from

`check` reads the text of a function (RustRead.lean) and compares it with the proved tree (Leanto/Verification/JS.lean),
without looking at how the printer (RustPrint.lean) chose what to write. Both are run on unknown arguments, which gives
each a tree of tests with the results at its leaves, and the two trees are walked together: at every leaf that a value can
reach, the results, and the calls of host functions before them, have to be the same.

Values never change, so a reference, a copy and the value are one here (rustc checks who owns what), and a name that a
pattern gives a field is that field. Types are not checked: rustc does that.
-/
namespace Leanto.Backend.Rust
open Lean Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
namespace Check
open Read (RE St B Pat)

deriving instance Hashable for Ty
deriving instance Hashable for Op

/-! ## Values, not yet known -/

abbrev Id := Nat
inductive Node where
  /-- an argument, or what a branch before gave -/
  | var (n : Nat)
  /-- a number or a character -/
  | lit (i : Int) (t : Ty)
  | str (s : String) | bool (b : Bool) | null | undef
  | obj (fs : List (String × Id)) | tup (es : List Id)
  /-- a field of what constructor `k` made -/
  | mem (e : Id) (k f : String)
  /-- the name of the constructor that made it -/
  | tag (e : Id)
  | idx (e : Id) (i : Nat)
  | isNull (e : Id) | eqs (e : Id) (s : String)
  | not (e : Id) | and (a b : Id) | or (a b : Id) | ite (q a b : Id)
  | call (f : String) (es : List Id) | prim (o : Op) (es : List Id)
  /-- the `n`th call of a host function -/
  | host (n : Nat) (f : Id) (es : List Id)
  deriving BEq, Hashable, Repr, Inhabited

/-- What the tests so far say. -/
structure Facts where
  bools : List (Id × Bool) := []
  /-- the names that a constructor's name can still be -/
  tags : List (Id × List String) := []
  deriving Inhabited

structure World where
  types : List (String × Data)
  sigs : Sigs
  /-- a function's name in Rust -/
  fns : List (String × String)
  field : String → String
  variant : String → String

structure State where
  nodes : Array (Node × Option Ty) := #[]
  ids : Std.HashMap Node Id := {}
  vars : Nat := 0
  steps : Nat := 0
  facts : Facts := {}
  /-- the host calls so far, the last first -/
  trace : List Id := []
  deriving Inhabited
abbrev M := ReaderT World (StateT State (Except String))

def node (i : Id) : M Node := do return (← get).nodes[i]!.1
def ty? (i : Id) : M (Option Ty) := do return (← get).nodes[i]!.2
def mk (n : Node) (t : Option Ty := none) : M Id := do
  let s ← get
  match s.ids[n]? with
  | some i =>
    if s.nodes[i]!.2.isNone && t.isSome then modify fun s => { s with nodes := s.nodes.set! i (n, t) }
    return i
  | none =>
    let i := s.nodes.size
    set { s with nodes := s.nodes.push (n, t), ids := s.ids.insert n i }
    return i
def fresh (t : Option Ty) : M Id := do
  let n := (← get).vars
  modify ({ · with vars := n + 1 })
  mk (.var n) t
def bool := Ty.data "Bool"

partial def showId (depth : Nat) (i : Id) : M String := do
  if depth == 0 then return "…"
  let s := showId (depth - 1)
  let many (es : List Id) : M String := return ", ".intercalate (← es.mapM s)
  match ← node i with
  | .var n => return s!"v{n}" | .lit i t => return s!"{i}:{t.key}" | .str x => return repr x |>.pretty | .bool b => return toString b
  | .null => return "null" | .undef => return "undefined"
  | .obj fs => return s!"\{{", ".intercalate (← fs.mapM fun (f, e) => return s!"{f}: {← s e}")}}"
  | .tup es => return s!"({← many es})" | .mem e _ f => return s!"{← s e}.{f}" | .tag e => return s!"{← s e}.tag" | .idx e i => return s!"{← s e}.{i}"
  | .isNull e => return s!"null?({← s e})" | .eqs e k => return s!"({← s e} is {k})" | .not e => return s!"!{← s e}"
  | .and a b => return s!"({← s a} && {← s b})" | .or a b => return s!"({← s a} || {← s b})" | .ite q a b => return s!"({← s q} ? {← s a} : {← s b})"
  | .call f es => return s!"{f}({← many es})" | .prim o es => return s!"{repr o}({← many es})" | .host n f es => return s!"host{n}:{← s f}({← many es})"

def dataOf (l : String) : M Data := do match (← read).types.lookup l with | some d => return d | none => throw s!"no type {l}"
def dataAt (e : Id) : M Data := do match ← ty? e with | some (.data l) => dataOf l | t => throw s!"no data at {← showId 4 e}: {repr t}"

/-- The names that a constructor's name can be. -/
def names (e : Id) : M (List String) := do
  match (← get).facts.tags.lookup e with
  | some ks => return ks
  | none => match ← node e with
    | .tag x => return (← dataAt x).ctors.map (·.1)
    | _ => return (← dataAt e).ctors.map (·.1)
def not (e : Id) : M Id := do match ← node e with | .bool b => mk (.bool !b) bool | .not e => return e | _ => mk (.not e) bool
def known (e : Id) : M Id := do match (← get).facts.bools.lookup e with | some b => mk (.bool b) bool | none => return e
def isNull (e : Id) : M Id := do
  match ← node e with
  | .null => mk (.bool true) bool
  | .obj _ => mk (.bool false) bool
  | _ => known (← mk (.isNull e) bool)
/-- `e`, a constructor's name, is `s`. -/
def eqs (e : Id) (s : String) : M Id := do
  if let .str t := ← node e then return ← mk (.bool (s == t)) bool
  let ks ← names e
  if !ks.contains s then return ← mk (.bool false) bool
  if ks.length == 1 then return ← mk (.bool true) bool
  -- of two, one test
  let all ← match ← node e with | .tag x => pure (← dataAt x).ctors | _ => pure (← dataAt e).ctors
  if let [(a, _), (b, _)] := all then if s == b then return ← mk (.not (← mk (.eqs e a) bool)) bool
  mk (.eqs e s) bool
def tag (e : Id) : M Id := do
  match ← node e with
  | .obj fs => match fs.lookup "tag" with | some t => return t | none => throw "an object without a tag"
  | _ => mk (.tag e)
/-- Field `f` of `e`, which constructor `k` made if it is given. -/
def mem (e : Id) (f : String) (k : Option String := none) : M Id := do
  if f == "tag" then return ← tag e
  match ← node e with
  | .obj fs => match fs.lookup f with | some x => return x | none => throw s!"no field {f}"
  | _ =>
    let d ← dataAt e
    let k ← match k, d.shape with
      | some k, _ => pure k
      | none, .union => do match ← names (← tag e) with | [k] => pure k | _ => throw s!"{f} of {← showId 4 e}, whose constructor isn't known"
      | none, .nul => match d.ctors with | [_, (k, _)] => pure k | _ => throw "two constructors"
      | none, _ => match d.ctors with | [(k, _)] => pure k | _ => throw "one constructor"
    match (d.ctors.lookup k).bind (·.lookup f) with
    | some t => mk (.mem e k f) t
    | none => throw s!"{d.base}.{k} has no field {f}"
def idx (e : Id) (i : Nat) : M Id := do
  match ← node e with
  | .tup es => match es[i]? with | some x => return x | none => throw "a pair"
  | _ => match (← dataAt e).ctors with
    | [(_, fs)] => match fs[i]? with | some (_, t) => mk (.idx e i) t | none => throw "a pair"
    | _ => throw "not a pair"
def obj (fs : List (String × Id)) (t : Option Ty := none) : M Id := mk (.obj (fs.mergeSort fun a b => a.1 ≤ b.1)) t
/-- `e` with other values for some fields. -/
def spread (e : Id) (fs : List (String × Id)) : M Id := do
  let [(_, all)] := (← dataAt e).ctors | throw "a copy of no structure"
  unless fs.all (fun f => (all.lookup f.1).isSome) do throw "a field that isn't there"
  obj (← all.mapM fun (f, _) => do match fs.lookup f with | some x => return (f, x) | none => return (f, ← mem e f)) (← ty? e)

/-- The numbers that `e`, a `Nat`, is less than two to the power of, if that is known. -/
def bits (e : Id) : M (Option Nat) := do
  match ← node e with | .prim (.uToNat v) _ => return some v | .prim .charToNat _ => return some 21 | _ => return none
/-- An operation; what a number is as another type and back is the number. -/
partial def prim (o : Op) (es : List Id) (t : Option Ty := none) : M Id := do
  let ns ← es.mapM node
  let lit (i : Int) (t : Ty) : M Id := mk (.lit i t) t
  let out (t : Ty) : M Id := mk (.prim o es) t
  match o, es, ns with
  | .natLt, _, [.lit a _, .lit b _] | .intLt, _, [.lit a _, .lit b _] => mk (.bool (a < b)) bool
  | .natLe, _, [.lit a _, .lit b _] | .intLe, _, [.lit a _, .lit b _] => mk (.bool (a ≤ b)) bool
  | .natEq, _, [.lit a _, .lit b _] | .intEq, _, [.lit a _, .lit b _] => mk (.bool (a == b)) bool
  | .natLt, _, _ | .natLe, _, _ | .natEq, _, _ | .intLt, _, _ | .intLe, _, _ | .intEq, _, _ | .strEq, _, _ | .strLt, _, _ => do known (← out bool)
  | .natAdd, _, _ | .natSub, _, _ | .natMul, _, _ | .natDiv, _, _ | .natMod, _, _ | .intToNat, _, _ | .arrSize, _, _ => out .nat
  | .intAdd, _, _ | .intSub, _, _ | .intMul, _, _ | .intDiv, _, _ | .intMod, _, _ => out .int
  | .intOfNat, _, [.lit a _] => lit a .int
  | .intOfNat, _, _ => out .int
  | .charToNat, _, [.lit a _] | .uToNat _, _, [.lit a _] => lit a .nat
  | .charToNat, _, _ => out .nat
  | .uToNat w, _, [.prim (.uOfNat w') [y]] => do
    if w == w' then if let some b ← bits y then if b ≤ w then return y
    out .nat
  | .uToNat _, _, _ => out .nat
  | .uOfNat w, _, [.lit a _] => lit (a % 2 ^ w) (.u w)
  | .uOfNat w, _, [.prim (.uToNat v) [x]] => do
    if v == w then return x
    if let .prim (.uOfNat v') [y] := ← node x then if v == v' && w ≤ v then return ← prim (.uOfNat w) [y]
    out (.u w)
  | .uShr w, [a, _], [_, .lit b _] => do mk (.prim o [a, ← lit (b % w) (.u w)]) (some (.u w))
  | .uOfNat w, _, _ | .uAdd w, _, _ | .uSub w, _, _ | .uMul w, _, _ | .uXor w, _, _ | .uShr w, _, _ => out (.u w)
  | .strAppend, _, _ | .strOfChars, _, _ | .natRepr, _, _ | .jsonQuote, _, _ => out .str
  | .strChars, _, _ => out (.data "List<Char>")
  | .jsonTokens, _, _ => out (.data "List<String>")
  | .charOfNat, _, _ => out .char
  -- (rustc knows of what type an empty array is)
  | .arrEmpty _, _, _ => mk (.prim (.arrEmpty .nat) []) t
  | .arrGet, a :: _, _ => do match ← ty? a with | some (.arr t) => mk (.prim o es) (some t) | _ => mk (.prim o es) t
  | .arrToList, a :: _, _ => do match ← ty? a with | some (.arr t) => mk (.prim o es) (some (.data s!"List<{t.key}>")) | _ => mk (.prim o es) t
  | .arrOfList, a :: _, _ => do
    let t' ← match ← ty? a with | some (.data l) => pure (((← dataOf l).ctors[1]?.bind (·.2.head?)).map fun p => Ty.arr p.2) | _ => pure none
    mk (.prim o es) (t' <|> t)
  | .arrSet, a :: _, _ | .arrPush, a :: _, _ | .arrAppend, a :: _, _ | .arrSlice, a :: _, _ | .listRevAppend, a :: _, _ => do mk (.prim o es) ((← ty? a) <|> t)
  | _, _, _ => mk (.prim o es) t
/-- A number of any type, or a character, as a `Nat`. -/
def toNat (e : Id) : M Id := do
  match ← ty? e with
  | some .nat => return e | some .char => prim .charToNat [e] | some (.u w) => prim (.uToNat w) [e]
  | t => throw s!"not a number: {← showId 4 e}: {repr t}"

/-- What a test's outcome says. -/
partial def learn (q : Id) (b : Bool) : M Unit := do
  match ← node q with
  | .not q => learn q !b
  | .and x y => if b then learn x b; learn y b else say q b
  | .or x y => if b then say q b else learn x b; learn y b
  | .eqs e s => do
    let ks ← names e
    let ks := if b then [s] else ks.filter (· != s)
    modify fun st => { st with facts := { st.facts with tags := (e, ks) :: st.facts.tags } }
  | _ => say q b
where say (q : Id) (b : Bool) : M Unit := modify fun st => { st with facts := { st.facts with bools := (q, b) :: st.facts.bools } }

def hostInBranch := "a host function called in one branch of a value"
/-- `x`, unless it calls a host function in one of its branches: then it has to be run as tests. -/
def branching (x : M Id) : M (Option Id) :=
  tryCatch (do return some (← x)) fun e => if e == hostInBranch then return none else throw e

mutual
/-- `e`, with what is known now. -/
partial def again (e : Id) : M Id := do known (← again' (← known e))
partial def again' (e : Id) : M Id := do
  let t ← ty? e
  match ← node e with
  | .isNull x => isNull (← again x)
  | .eqs x s => eqs (← again x) s
  | .not x => not (← again x)
  | .and a b => both (← again a) (again b)
  | .or a b => either (← again a) (again b)
  | .ite q a b => pick (← again q) (again a) (again b)
  | .obj fs => obj (← fs.mapM fun (f, x) => return (f, ← again x)) t
  | .tup es => do mk (.tup (← es.mapM again)) t
  | .mem x k f => mem (← again x) f (some k)
  | .tag x => tag (← again x)
  | .idx x i => idx (← again x) i
  | .call f es => do mk (.call f (← es.mapM again)) t
  | .prim o es => do prim o (← es.mapM again) t
  | .host n f es => do mk (.host n f (← es.mapM again)) t
  | _ => return e
/-- What `x` is where `q` is `b`. No host function may be called there: whether it is called would be lost. -/
partial def under (q : Id) (b : Bool) (x : M Id) : M Id := do
  let s ← get
  learn q b
  let r ← x
  unless (← get).trace == s.trace do throw hostInBranch
  modify ({ · with facts := s.facts })
  return r
partial def both (a : Id) (b : M Id) : M Id := do
  match ← node a with
  | .bool true => b | .bool false => return a
  | _ => let b ← under a true b; match ← node b with | .bool true => return a | _ => mk (.and a b) bool
partial def either (a : Id) (b : M Id) : M Id := do
  match ← node a with
  | .bool false => b | .bool true => return a
  | _ => let b ← under a false b; match ← node b with | .bool false => return a | _ => mk (.or a b) bool
partial def pick (q : Id) (a b : M Id) : M Id := do
  match ← node q with
  | .bool true => a | .bool false => b
  | .not q => pick q b a
  | _ =>
    let a ← under q true a; let b ← under q false b
    if a == b then return a
    match ← node a, ← node b with
    | .bool true, .bool false => return q
    | .bool false, .bool true => not q
    | _, _ => mk (.ite q a b) ((← ty? a) <|> (← ty? b))
end

/-! ## Runs -/

/-- What some code does: how it ends, or a test and what it does after, or a value that is given a name. -/
inductive T where
  /-- the function's result, after these host calls -/
  | ret (e : Id) (trace : List Id)
  /-- the value of a block -/
  | val (e : Id) (trace : List Id)
  /-- the next round of the loop, with these arguments -/
  | cont (es : List Id) (trace : List Id)
  | unreachable
  | br (q : Id) (yes no : World → State → Except String (T × State))
  /-- `rhs`'s value goes to `k` -/
  | bind (t : Option Ty) (rhs : T) (k : Id → World → State → Except String (T × State))
instance : Inhabited T := ⟨.unreachable⟩

def leaf (c : Id → List Id → T) (e : Id) : M T := do return c e (← get).trace
/-- `x`, run later, after the calls so far and with what is known then. -/
def later (x : M T) : M (M T) := do let tr := (← get).trace; return do modify ({ · with trace := tr }); x
/-- One of two, as `q` says. -/
partial def test (q : Id) (yes no : M T) : M T := do
  match ← node q with
  | .bool true => yes | .bool false => no
  | .not q => test q no yes
  | .and a b => test a (do test (← again b) yes no) no
  | .or a b => test a yes (do test (← again b) yes no)
  | .ite c a b => test c (do test (← again a) yes no) (do test (← again b) yes no)
  | _ => return .br q (← later yes) (← later no)

/-! ### The proved tree -/

abbrev Env := List (String × Id)
def get' (ρ : Env) (x : String) : M Id := match ρ.lookup x with | some e => return e | none => throw s!"no variable {x}"
def put (ρ : Env) (x : String) (e : Id) : Env := match ρ with | [] => [] | (y, v) :: ρ => if x == y then (y, e) :: ρ else (y, v) :: put ρ x e
/-- The variables of a block end with it. -/
def outer (ρ ρ' : Env) : Env := ρ'.drop (ρ'.length - ρ.length)
def hostCall (f : Id) (es : List Id) : M Id := do
  let r := match ← ty? f with | some t => some t.uncurry.2 | none => none
  let e ← mk (.host (← get).trace.length f es) r
  modify fun s => { s with trace := e :: s.trace }
  return e

partial def jexpr (ρ : Env) (e : JE) : M Id := do
  let go := jexpr ρ
  match e with
  | .num n _ => mk (.lit n .char) (some .char)
  | .ncmp o a b => do
    let side : JE → M Id | .num n _ => mk (.lit n .nat) (some .nat) | e => do toNat (← go e)
    prim (match o with | .lt => .natLt | .le => .natLe | .eq => .natEq) [← side a, ← side b]
  | .big i nat => let t := if nat then Ty.nat else .int; mk (.lit i t) t
  | .var x => get' ρ x
  | .str s => mk (.str s) | .bool b => mk (.bool b) bool | .null => mk .null
  | .obj fs es => do
    if fs.length ≠ es.length then throw "an object"
    obj (fs.zip (← es.mapM go))
  | .arr es => do mk (.tup (← es.mapM go))
  | .spread e fs es => do let e ← go e; spread e (fs.zip (← es.mapM go))
  | .mem e f => do mem (← go e) f
  | .idx e i => do idx (← go e) i
  | .isNull e => do isNull (← go e)
  | .eqs e s => do eqs (← go e) s
  | .not e => do not (← go e)
  | .and a b => do both (← go a) (go b)
  | .or a b => do either (← go a) (go b)
  | .cond q a b => do pick (← go q) (go a) (go b)
  | .call f es => do mk (.call f (← es.mapM go)) (((← read).sigs.lookup f).map (·.2))
  | .prim o es => do prim o (← es.mapM go) (match o with | .arrEmpty t => some (.arr t) | _ => none)
  | .host f es => do let f ← go f; hostCall f (← es.mapM go)

mutual
/-- `q` as a test, where what is after `&&` runs only if it has to. -/
partial def jtest (ρ : Env) (q : JE) (yes no : M T) : M T := do
  match q with
  | .not q => jtest ρ q no yes
  | .and a b => jtest ρ a (jtest ρ b yes no) no
  | .or a b => jtest ρ a yes (jtest ρ b yes no)
  | .cond c a b => jtest ρ c (jtest ρ a yes no) (jtest ρ b yes no)
  | q => test (← jexpr ρ q) yes no
partial def jtree (ρ : Env) (e : JE) (k : Id → M T) : M T := do
  match e with
  | .cond q a b => jtest ρ q (jtree ρ a k) (jtree ρ b k)
  | .and .. | .or .. => do
    match ← branching (jexpr ρ e) with
    | some v => k v
    | none => jtest ρ e (do k (← mk (.bool true) bool)) (do k (← mk (.bool false) bool))
  | e => k (← jexpr ρ e)
end
/-- The variables that statements give new values. -/
partial def jsets : List JS → List String
  | [] => []
  | .set x _ :: r => x :: jsets r
  | .block b :: r => jsets b ++ jsets r
  | .ifS _ a b :: r => jsets a ++ jsets b ++ jsets r
  | .switch _ cs d :: r => cs.flatMap (jsets ·.2) ++ jsets d ++ jsets r
  | _ :: r => jsets r
partial def jrun (args : Nat) (ρ : Env) (ss : List JS) (k : Env → M T) : M T := do
  match ss with
  | [] => k ρ
  | .const x t e :: r => return .bind t (← jtree ρ e (leaf .val)) fun v => jrun args ((x, v) :: ρ) r k
  | .decl x t :: s :: r => do
    let u ← mk .undef
    let ρ := (x, u) :: ρ
    if (jsets [s]).all (· == x) then
      return .bind t (← jrun args ρ [s] fun ρ => do leaf .val (← get' ρ x)) fun v => jrun args (put ρ x v) r k
    jrun args ρ (s :: r) k
  | .decl _ _ :: [] => k ρ
  | .set x e :: r => return .bind none (← jtree ρ e (leaf .val)) fun v => jrun args (put ρ x v) r k
  | .ret e :: _ => jtree ρ e (leaf .ret)
  | .cont :: _ => return .cont ((ρ.drop (ρ.length - args)).map (·.2)) (← get).trace
  | .block b :: r => jrun args ρ b fun ρ' => jrun args (outer ρ ρ') r k
  | .ifS q a b :: r =>
    let go (b : List JS) : M T := jrun args ρ b fun ρ' => jrun args (outer ρ ρ') r k
    jtest ρ q (go a) (go b)
  | .switch e cs d :: r => do
    let go (b : List JS) : M T := jrun args ρ b fun ρ' => jrun args (outer ρ ρ') r k
    let e ← jexpr ρ e
    let rec cases : List (String × List JS) → M T
      | [] => go d
      | (n, b) :: cs => do test (← eqs e n) (go b) (cases cs)
    cases cs

/-! ### The Rust -/

/-- The type whose Rust name is `n`. -/
def typeNamed (n : String) : M (String × Data) := do
  match (← read).types.find? (·.2.base == n) with | some d => return d | none => throw s!"no type {n}"
def ctorNamed (d : Data) (k : String) : M (String × List (String × Ty)) := do
  let w ← read
  match d.ctors.filter (w.variant ·.1 == k) with | [c] => return c | _ => throw s!"no one constructor {k} of {d.base}"
def fieldNamed (fs : List (String × Ty)) (f : String) : M (String × Ty) := do
  let w ← read
  match fs.filter (w.field ·.1 == f) with | [c] => return c | _ => throw s!"no one field {f}"

/-- The test that a pattern is, and the names it gives. -/
def matching (e : Id) : Pat → M (Id × (M Env))
  | .wild => do return (← mk (.bool true) bool, pure [])
  | .path ["None"] => do return (← isNull e, pure [])
  | .tuple ["Some"] x => do
    return (← not (← isNull e), match x with | none => pure [] | some x => do return [(x, ← mem e "val")])
  | .path [t, k] => do
    let (_, d) ← typeNamed t
    let (k, _) ← ctorNamed d k
    let of ← if d.shape == .enum then pure e else tag e
    return (← eqs of k, pure [])
  | .struct [t, k] fs => do
    let (_, d) ← typeNamed t
    let (k, all) ← ctorNamed d k
    unless d.shape == .union do throw s!"a pattern of {t}"
    return (← eqs (← tag e) k, fs.mapM fun (f, x) => do return (x, ← mem e (← fieldNamed all f).1 (some k)))
  | p => throw s!"the pattern {repr p}"
/-- Any of some patterns; more than one give no names. -/
def matchingAny (e : Id) (ps : List Pat) : M (Id × (M Env)) := do
  match ps with
  | [p] => matching e p
  | ps => do
    let mut q ← mk (.bool false) bool
    for p in ps do
      if p matches .struct _ (_ :: _) | .tuple _ (some _) then throw "names in one of several patterns"
      let (t, _) ← matching e p
      q ← either q (again t)
    return (q, pure [])

partial def assigns : List St → List String
  | [] => []
  | .assign x e :: r => x :: inE e ++ assigns r
  | .letS _ _ (some e) :: r | .run e :: r => inE e ++ assigns r
  | .letElse _ e b :: r => inE e ++ inB b ++ assigns r
  | _ :: r => assigns r
where
  inB : B → List String | .mk ss e => assigns ss ++ (e.map inE).getD []
  inE : RE → List String
    | .ifE _ a b | .ifLet _ _ a b => inB a ++ (b.map inB).getD []
    | .matchE _ as => as.flatMap (inE ·.2)
    | .block b => inB b
    | _ => []

def rtCalls : List (String × (Op × List Nat)) :=
  [("str_lt", .strLt, [0, 1]), ("chars", .strChars, [0]), ("string", .strOfChars, [0]), ("json_tokens", .jsonTokens, [0]), ("json_quote", .jsonQuote, [0]),
   ("char_of_nat", .charOfNat, [0]), ("set", .arrSet, [2, 0, 1]), ("push", .arrPush, [1, 0]), ("append", .arrAppend, [0, 1]), ("slice", .arrSlice, [0, 1, 2]),
   ("array", .arrOfList, [0]), ("list_of", .arrToList, [0]), ("reverse_onto", .listRevAppend, [0, 1])]

mutual
/-- `want`: the type that is due, for a number that doesn't say its own. -/
partial def rexpr (ρ : Env) (e : RE) (want : Option Ty := none) : M Id := do
  let go (e : RE) (want : Option Ty := none) : M Id := rexpr ρ e want
  let nat (e : RE) : M Id := go e (some .nat)
  match e with
  | .path [x] =>
    if let some e := ρ.lookup x then return e
    match x with
    | "true" => mk (.bool true) bool | "false" => mk (.bool false) bool | "None" => mk .null
    | x => do
      let (_, d) ← typeNamed x
      unless d.shape == .struct && d.ctors.all (·.2.isEmpty) do throw s!"{x} without its fields"
      obj []
  | .path ["Nat", "ZERO"] => mk (.lit 0 .nat) (some .nat) | .path ["Int", "ZERO"] => mk (.lit 0 .int) (some .int)
  | .path [t, k] => do
    let (l, d) ← typeNamed t
    let (k, fs) ← ctorNamed d k
    unless fs.isEmpty do throw s!"{t}::{k} without its fields"
    if d.shape == .enum then mk (.str k) else obj [("tag", ← mk (.str k))] (some (.data l))
  | .int n (some w) => if n < 2 ^ w then mk (.lit n (.u w)) (some (.u w)) else throw "a number too large"
  | .int n none => match want with
    | some (.u w) => if n < 2 ^ w then mk (.lit n (.u w)) want else throw "a number too large"
    | some .nat | some .int => mk (.lit n want.get!) want
    | _ => throw s!"the number {n}, of no known type"
  | .un "-" (.int n none) => match want with | some .int => mk (.lit (-n) .int) want | _ => throw s!"-{n}, of no known type"
  | .chr n => mk (.lit n .char) (some .char)
  | .str s => mk (.str s) (some .str)
  | .un "&" e | .un "*" e => go e want
  | .un "!" e => do not (← go e)
  | .bin "&&" a b => do both (← go a) (go b)
  | .bin "||" a b => do either (← go a) (go b)
  | .bin ">>" a b => do
    let x ← go a want
    let some (.u w) ← ty? x | throw ">> of another type"
    let y ← match b with
      | .int n none => mk (.lit n (.u w)) (some (.u w))
      | .bin "&" y (.int m none) => if m + 1 == w then go y (some (.u w)) else throw s!"& {m}"
      | _ => throw "a shift that may be too far"
    prim (.uShr w) [x, y]
  | .bin o a b => do
    -- a number takes its type from the other side
    let plain : RE → Bool | .int _ none | .un "-" (.int _ none) => true | _ => false
    let (x, y) ← if plain a then (do let y ← go b want; return (← go a (← ty? y), y)) else (do let x ← go a want; return (x, ← go b (← ty? x)))
    let t := (← ty? x) <|> (← ty? y)
    let cmp (n i : Op) : M Id := do
      match t with
      | some .int => prim i [x, y]
      | _ => prim n [← toNat x, ← toNat y]
    match o, t with
    | "==", some .str => prim .strEq [x, y]
    | "!=", some .str => do not (← prim .strEq [x, y])
    | "==", some (.data _) => do
      let .str k ← node y | throw "== of data"
      eqs x k
    | "!=", some (.data _) => do
      let .str k ← node y | throw "!= of data"
      not (← eqs x k)
    | "==", _ => cmp .natEq .intEq | "!=", _ => do not (← cmp .natEq .intEq)
    | "<", _ => cmp .natLt .intLt | ">=", _ => do not (← cmp .natLt .intLt)
    | "<=", _ => cmp .natLe .intLe | ">", _ => do not (← cmp .natLe .intLe)
    | "+", some .str => prim .strAppend [x, y]
    | "+", some .nat => prim .natAdd [x, y] | "-", some .nat => prim .natSub [x, y] | "*", some .nat => prim .natMul [x, y]
    | "/", some .nat => prim .natDiv [x, y] | "%", some .nat => prim .natMod [x, y]
    | "+", some .int => prim .intAdd [x, y] | "-", some .int => prim .intSub [x, y] | "*", some .int => prim .intMul [x, y]
    | "/", some .int => prim .intDiv [x, y] | "%", some .int => prim .intMod [x, y]
    | "^", some (.u w) => prim (.uXor w) [x, y]
    | o, t => throw s!"{o} of {repr t}"
  | .cast e t => do
    let w ← match t with | "u8" => pure 8 | "u16" => pure 16 | "u32" => pure 32 | "u64" => pure 64 | t => throw s!"as {t}"
    prim (.uOfNat w) [← toNat (← go e)]
  | .tuple es => do mk (.tup (← es.mapM go))
  | .field (.method e "node" []) f => do mem (← go e) f
  | .field e f => do
    let x ← go e
    if f.toList.all Char.isDigit then return ← idx x f.toNat!
    match ← node x with
    | .obj fs => do let w ← read; match fs.filter (w.field ·.1 == f) with | [(_, x)] => return x | _ => throw s!"no one field {f}"
    | _ =>
      let d ← dataAt x
      let (.struct, [(_, fs)]) := (d.shape, d.ctors) | throw s!".{f} of {d.base}"
      mem x (← fieldNamed fs f).1
  | .index a i => do
    let a ← go a
    let i ← match i with | .call (.path ["rt", "index"]) [i] => nat i | .int n none => nat (.int n none) | _ => throw "an index"
    prim .arrGet [a, i]
  | .isMatch e ps => do return (← matchingAny (← go e) ps).1
  | .struct [t] fs base => do
    let (l, d) ← typeNamed t
    let (.struct, [(_, all)]) := (d.shape, d.ctors) | throw s!"{t} is no structure"
    fields ρ l all [] fs base
  | .struct ["rt", t] fs base => do
    let (l, d) ← typeNamed s!"rt::{t}"
    let (.struct, [(_, all)]) := (d.shape, d.ctors) | throw s!"{t} is no structure"
    fields ρ l all [] fs base
  | .struct [t, k] fs none => do
    let (l, d) ← typeNamed t
    let (k, all) ← ctorNamed d k
    unless d.shape == .union do throw s!"{t} has no such constructors"
    fields ρ l all [("tag", ← mk (.str k))] fs none
  | .method (.method e "as_ref" []) "unwrap" [] => do mem (← go e) "val"
  | .method e m es => do
    let x ← go e
    let t ← ty? x
    let tail (n : Nat) : M Id := (List.range n).foldlM (fun x _ => mem x "tail") x
    match m, es, t with
    | "clone", [], _ | "to_owned", [], _ => return x
    | "to_string", [], some .str => return x
    | "to_string", [], some .nat => prim .natRepr [x]
    | "is_empty", [], some .str => do prim .strEq [x, ← mk (.str "") (some .str)]
    | "is_empty", [], _ | "is_none", [], _ => isNull x
    | "is_some", [], _ => do not (← isNull x)
    | "head", [], _ => mem x "head"
    | "tail", [], _ => mem x "tail"
    | "nth", [.int n none], _ => do mem (← tail n) "head"
    | "ends_at", [.int n none], _ => do isNull (← tail n)
    | "size", [], _ => prim .arrSize [x]
    | "to_nat", [], _ => prim .intToNat [x]
    | "to_u8_wrapping", [], _ => prim (.uOfNat 8) [x] | "to_u16_wrapping", [], _ => prim (.uOfNat 16) [x]
    | "to_u32_wrapping", [], _ => prim (.uOfNat 32) [x] | "to_u64_wrapping", [], _ => prim (.uOfNat 64) [x]
    | "wrapping_add", [y], some (.u w) => do prim (.uAdd w) [x, ← go y t]
    | "wrapping_sub", [y], some (.u w) => do prim (.uSub w) [x, ← go y t]
    | "wrapping_mul", [y], some (.u w) => do prim (.uMul w) [x, ← go y t]
    | m, _, t => throw s!".{m}() of {repr t}"
  | .call (.path p) es => match p, es with
    | ["Some"], [e] => do obj [("val", ← go e want)]
    | ["Nat", "from"], [.int n none] => nat (.int n none)
    | ["Nat", "from"], [e] => do toNat (← go e)
    | ["Int", "from"], [.int n none] => go (.int n none) (some .int)
    | ["Int", "from"], [.un "-" (.int n none)] => go (.un "-" (.int n none)) (some .int)
    | ["Int", "from"], [e] => do
      let x ← go e
      if (← ty? x) != some .nat then throw "Int::from"
      prim .intOfNat [x]
    | ["Nat", "lit"], [.str s] => match s.toNat? with | some n => mk (.lit n .nat) (some .nat) | none => throw "Nat::lit"
    | ["Int", "lit"], [.str s] => match s.toInt? with | some n => mk (.lit n .int) (some .int) | none => throw "Int::lit"
    | ["rt", "List", "new"], [] | ["rt", "Map", "new"], [] => mk .null
    | ["rt", "Array", "new"], [] => prim (.arrEmpty .nat) []
    | ["rt", "cons"], [x, y] => do let x ← go x; obj [("head", x), ("tail", ← go y)]
    | ["rt", "node"], es => do
      let some (_, d) := (← read).types.find? (·.2.kind == .map) | throw "no map"
      let some (_, fs) := d.ctors[1]? | throw "no map"
      if fs.length ≠ es.length then throw "rt::node"
      obj ((fs.map (·.1)).zip (← (fs.zip es).mapM fun ((_, t), e) => go e (match t with | .nat => some .nat | _ => none)))
    | ["rt", "reverse"], [x] => do prim .listRevAppend [← go x, ← mk .null]
    | ["rt", f], es => do
      let some (o, order) := rtCalls.lookup f | throw s!"rt::{f}"
      if order.length ≠ es.length then throw s!"rt::{f}"
      let xs ← es.mapM (go · (some .nat))
      prim o (order.map (xs[·]!))
    | [f], es => do
      if let some g := ρ.lookup f then
        let some t ← ty? g | throw s!"{f} is no function"
        if t.uncurry.1.length ≠ es.length then throw s!"{f}: arguments"
        return ← hostCall g (← (t.uncurry.1.zip es).mapM fun (t, e) => go e t)
      let w ← read
      let [(g, _)] := w.fns.filter (·.2 == f) | throw s!"no one function {f}"
      let some (ts, r) := w.sigs.lookup g | throw s!"no function {g}"
      if ts.length ≠ es.length then throw s!"{f}: arguments"
      mk (.call g (← (ts.zip es).mapM fun (t, e) => go e t)) r
    | p, _ => throw s!"a call of {"::".intercalate p}"
  -- a value that depends on a test
  | .ifE q a (some b) => do pick (← go q) (rblock ρ a want) (rblock ρ b want)
  | .ifLet p e a (some b) => do
    let (q, names) ← matching (← go e) p
    pick q (do rblock ((← names) ++ ρ) a want) (rblock ρ b want)
  | .matchE e as => do
    let x ← go e
    let rec arms : List (List Pat × RE) → M Id
      | [] => throw "a match that may find nothing"
      | (ps, e) :: r => do
        let (q, names) ← matchingAny x ps
        pick (← again q) (do rexpr ((← names) ++ ρ) e want) (arms r)
    arms as
  | .block b => rblock ρ b want
  | .unreachable => throw "unreachable!() that may be reached"
  | _ => throw "not a value"
partial def rblock (ρ : Env) (b : B) (want : Option Ty) : M Id := match b with | .mk [] (some e) => rexpr ρ e want | _ => throw "statements in a value"
partial def fields (ρ : Env) (l : String) (all : List (String × Ty)) (more : List (String × Id)) (fs : List (String × RE)) (base : Option RE) : M Id := do
  let fs ← fs.mapM fun (f, e) => do let (f, t) ← fieldNamed all f; return (f, ← rexpr ρ e t)
  match base with
  | some b => spread (← rexpr ρ b) fs
  | none =>
    if fs.length ≠ all.length then throw "fields that are missing"
    obj (more ++ fs) (some (.data l))
end

/-- What a function's code needs to know of it. -/
structure Of where
  args : Nat
  ret : Ty
mutual
partial def rtest (o : Of) (ρ : Env) (q : RE) (yes no : M T) : M T := do
  match q with
  | .un "!" q => rtest o ρ q no yes
  | .bin "&&" a b => rtest o ρ a (rtest o ρ b yes no) no
  | .bin "||" a b => rtest o ρ a yes (rtest o ρ b yes no)
  | q => test (← rexpr ρ q) yes no
/-- What `e` does; `k` gets the variables after it, and its value if it has one. -/
partial def rtree (o : Of) (ρ : Env) (e : RE) (want : Option Ty) (k : Env → Option Id → M T) : M T := do
  match e with
  | .ifE q a b => rtest o ρ q (rrun o ρ a want k) (match b with | some b => rrun o ρ b want k | none => k ρ none)
  | .ifLet p e a b => do
    let (q, names) ← matching (← rexpr ρ e) p
    test q (do rrun o ((← names) ++ ρ) a want fun ρ' v => k (outer ρ ρ') v) (match b with | some b => rrun o ρ b want k | none => k ρ none)
  | .matchE e as => do
    let x ← rexpr ρ e
    let rec arms : List (List Pat × RE) → M T
      | [] => throw "a match that may find nothing"
      | (ps, e) :: r => do
        let (q, names) ← matchingAny x ps
        test q (do rtree o ((← names) ++ ρ) e want fun ρ' v => k (outer ρ ρ') v) (arms r)
    arms as
  | .block b => rrun o ρ b want k
  | .ret e => rtree o ρ e o.ret fun _ v => match v with | some v => leaf .ret v | none => throw "return of nothing"
  | .cont => return .cont ((ρ.drop (ρ.length - o.args)).map (·.2)) (← get).trace
  | .unreachable => return .unreachable
  | .bin "&&" .. | .bin "||" .. => do
    match ← branching (rexpr ρ e) with
    | some v => k ρ v
    | none => rtest o ρ e (do k ρ (← mk (.bool true) bool)) (do k ρ (← mk (.bool false) bool))
  | e => do k ρ (← rexpr ρ e want)
partial def rrun (o : Of) (ρ : Env) (b : B) (want : Option Ty) (k : Env → Option Id → M T) : M T := do
  let .mk ss last := b
  stmts o ρ ss fun ρ' => match last with
    | some e => rtree o ρ' e want fun ρ' v => k (outer ρ ρ') v
    | none => k (outer ρ ρ') none
partial def stmts (o : Of) (ρ : Env) (ss : List St) (k : Env → M T) : M T := do
  let given (v : Option Id) (k : Id → M T) : M T := match v with | some v => k v | none => throw "no value"
  match ss with
  | [] => k ρ
  | .letS x ty (some e) :: r =>
    let want : Option Ty := match ty with
      | ["u8"] => some (.u 8) | ["u16"] => some (.u 16) | ["u32"] => some (.u 32) | ["u64"] => some (.u 64) | ["Nat"] => some .nat | ["Int"] => some .int | _ => none
    if (assigns [.run e]).isEmpty then
      return .bind none (← rtree o ρ e want fun _ v => given v (leaf .val)) fun v => stmts o ((x, v) :: ρ) r k
    rtree o ρ e want fun ρ v => given v fun v => stmts o ((x, v) :: ρ) r k
  | .letS x _ none :: s :: r => do
    let ρ := (x, ← mk .undef) :: ρ
    if (assigns [s]).all (· == x) then
      return .bind none (← stmts o ρ [s] fun ρ => do leaf .val (← get' ρ x)) fun v => stmts o (put ρ x v) r k
    stmts o ρ (s :: r) k
  | .letS _ _ none :: [] => throw "a variable without a use"
  | .letElse p e b :: r => do
    let (q, names) ← matching (← rexpr ρ e) p
    test q (do stmts o ((← names) ++ ρ) r k) (rrun o ρ b none fun _ _ => throw "let-else that goes on")
  | .assign x e :: r => do
    let t ← ty? (← get' ρ x)
    return .bind none (← rtree o ρ e t fun _ v => given v (leaf .val)) fun v => stmts o (put ρ x v) r k
  | .run e :: r => rtree o ρ e none fun ρ _ => stmts o ρ r k
end

/-! ## Comparing -/

def maxSteps := 200000
/-- What `t` does next, with what is known now. -/
partial def step (t : T) : M T := do
  modify fun s => { s with steps := s.steps + 1 }
  if (← get).steps > maxSteps then throw "too long to compare"
  match t with
  | .br q yes no => do
    match ← node (← again q) with
    | .bool true => step (← yes) | .bool false => step (← no)
    | _ => return t
  | .bind t rhs k => do
    match ← step rhs with
    | .val e tr => modify ({ · with trace := tr }); step (← k e)
    | .bind t' rhs' k' => return .bind t' rhs' fun v => (do return .bind t (← k' v) k : M T)
    | r@(.br ..) => return .bind t r k
    | r => return r
  | t => return t

/-- A test that a value depends on. -/
partial def openTest (e : Id) : M (Option Id) := do
  match ← node e with
  | .ite q _ _ => return some (← atom q)
  | .and a _ | .or a _ => return some (← atom a)
  | .not e | .isNull e | .eqs e _ | .mem e _ _ | .tag e | .idx e _ => openTest e
  | .obj fs => fs.findSomeM? (openTest ·.2)
  | .tup es | .call _ es | .prim _ es | .host _ _ es => es.findSomeM? openTest
  | _ => return none
where atom (q : Id) : M Id := do match ← node q with | .not q | .and q _ | .or q _ | .ite q _ _ => atom q | _ => return q
def both' (q : Id) (go : M Unit) : M Unit := do
  let f := (← get).facts
  learn q true; go; modify ({ · with facts := f })
  learn q false; go; modify ({ · with facts := f })
/-- The same values, whatever the tests in them say. -/
partial def same (xs ys : List Id) : M Unit := do
  if xs == ys then return
  modify fun s => { s with steps := s.steps + 1 }
  if (← get).steps > maxSteps then throw "too long to compare"
  let xs ← xs.mapM again; let ys ← ys.mapM again
  if xs == ys then return
  if xs.length ≠ ys.length then throw "another number of values"
  match ← (xs ++ ys).findSomeM? openTest with
  | some q => both' q (same xs ys)
  | none =>
    -- a boolean is its own test
    match (← (xs.zip ys).findM? fun (x, y) => return x != y) with
    | some (x, y) =>
      let plain (e : Id) : M Bool := return !((← node e) matches .bool _)
      if (← ty? x) == some bool && (← ty? y) == some bool && (← plain x) && !(← plain y) then return ← both' x (same xs ys)
      if (← ty? x) == some bool && (← ty? y) == some bool && (← plain y) && !(← plain x) then return ← both' y (same xs ys)
      throw s!"proved: {← showId 7 x}\nwritten: {← showId 7 y}"
    | none => return

/-- `a`, the proved code, does what `b` does. -/
partial def compare (a b : T) : M Unit := do
  let a ← step a; let b ← step b
  let split (q : Id) : M Unit := both' q (compare a b)
  let into (t : T) : T := match t with
    | .bind t (.br q y n) k => .br q (do return .bind t (← y) k : M T) (do return .bind t (← n) k : M T)
    | t => t
  match a, b with
  | .ret x tr, .ret y tr' | .val x tr, .val y tr' => same (x :: tr) (y :: tr')
  | .cont xs tr, .cont ys tr' => same (xs ++ tr) (ys ++ tr')
  | .bind t r k, .bind t' r' k' => do
    -- values that are the same get one name; if they aren't, what is after them may still tell
    let s ← get
    match ← tryCatch (do compare r r'; return none) (fun e => return some e) with
    | none =>
      modify ({ · with facts := s.facts })
      let v ← fresh (t <|> t')
      modify ({ · with trace := [v] })
      let x ← k v
      modify ({ · with trace := [v] })
      compare x (← k' v)
    | some e =>
      let n := (← get).steps
      set { s with steps := n }
      try compare (into a) (into b) catch e' => throw (if e'.startsWith "too long" then e else e')
  | .bind .., _ | _, .bind .. => compare (into a) (into b)
  | .br q .., _ | _, .br q .. => do split (← atomNow q)
  | .unreachable, .unreachable => return
  | _, .unreachable => throw "unreachable!() that is reached"
  | .cont .., _ => throw "proved: the next round; written: a result"
  | _, _ => throw "proved: a result; written: something else"
where atomNow (q : Id) : M Id := do openTest.atom (← again q)

/-- `text` does what `f` does, or why it might not. -/
def checkFn (w : World) (name : String) (f : JFn) (g : Read.Fn) : Except String Unit := do
  if some g.name != w.fns.lookup name then throw s!"the function is {g.name}"
  let some (ts, r) := w.sigs.lookup name | throw s!"no function {name}"
  if g.params.length ≠ f.params.length || ts.length ≠ f.params.length then throw "another number of arguments"
  if g.loop != f.loop then throw "a loop"
  let go : M Unit := do
    let args ← ts.mapM fun t => fresh (some t)
    let a ← jrun f.params.length (f.params.zip args).reverse f.body fun _ => throw "proved code without an end"
    modify ({ · with trace := [] })
    let ρ := (g.params.zip args).reverse
    let o : Of := ⟨args.length, r⟩
    let b ← rrun o ρ g.body (if g.loop then none else some r) fun ρ' v =>
      if g.loop then (match v with | none => return .cont (ρ'.map (·.2)) (← get).trace | some _ => throw "a loop with a value")
      else match v with | some v => leaf .ret v | none => throw "no result"
    compare a b
  discard <| (go.run w).run {}
def check (w : World) (name : String) (f : JFn) (text : String) : Except String Unit := do checkFn w name f (← Read.readFn text)

end Check
end Leanto.Backend.Rust
