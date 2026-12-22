import Leanto.Backend.Data
/-!
# Whether generated code is the program it was written from

A function's text is read back and compared with the proved tree (Leanto/Verification/JS.lean), without looking at how its
printer chose what to write. Both are run on unknown arguments, which gives each a tree of tests with the results at its
leaves, and the two trees are walked together: at every leaf that a value can reach, the results, and the calls of host
functions before them, have to be the same.

Here are the values, the runs of the proved tree, and the comparison. What a language's text means is in its own
directory (`*Check.lean`); Run.lean has what all of them but Rust share.
-/
namespace Leanto.Backend.Check
open Lean Meta Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)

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

/-- What is known of a module: its types and functions, and the names that its text gives them. -/
structure World where
  types : List (String × Data)
  sigs : Sigs
  fns : List (String × String)
  field : String → String
  /-- a constructor's name; Run.lean has `cls` -/
  variant : String → String := id
  /-- the class of a constructor of a type that has several -/
  cls : Data → String → String := fun d k => d.base ++ k
  /-- a constructor of a type whose constructors have no fields -/
  name : Data → String → String := fun _ k => k
  /-- the type that some text says, if it is one that matters -/
  typed : String → Option Ty := fun _ => none
  /-- Numbers are whole numbers, whatever type holds them: `Nat.add` and `Int.add` are one operation, what turns one type
  into another is nothing, and `w` bits are what is left of a number modulo `2 ^ w`. -/
  ints : Bool := false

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
/-- What is held where a `t` is: an option that is `null` or the value itself holds the value. -/
partial def held (t : Option Ty) : M (Option Ty) := do
  match t with
  | some (.data l) => match (← read).types.lookup l with
    | some ⟨_, .opt, _, _, [_, (_, [(_, t)])]⟩ => held (some t)
    | _ => return t
  | t => return t
def dataAt (e : Id) : M Data := do match ← held (← ty? e) with | some (.data l) => dataOf l | t => throw s!"no data at {← showId 4 e}: {repr t}"

/-- The names that a constructor's name can be. -/
def names (e : Id) : M (List String) := do
  match (← get).facts.tags.lookup e with
  | some ks => return ks
  | none => match ← node e with
    | .str k => return [k]
    | .tag x => return (← dataAt x).ctors.map (·.1)
    | _ => return (← dataAt e).ctors.map (·.1)
def not (e : Id) : M Id := do match ← node e with | .bool b => mk (.bool !b) bool | .not e => return e | _ => mk (.not e) bool
def known (e : Id) : M Id := do match (← get).facts.bools.lookup e with | some b => mk (.bool b) bool | none => return e
def isNull (e : Id) : M Id := do
  match ← node e with
  | .null => mk (.bool true) bool
  | .obj _ | .tup _ | .str _ | .lit .. | .bool _ => mk (.bool false) bool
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
/-- The value all of whose fields these are, if there is one. -/
def whole? (fs : List (String × Id)) : M (Option Id) := do
  let some (_, x) := fs.find? (·.1 != "tag") | return none
  let .mem e k _ ← node x | return none
  let mut n := 0
  for (f, x) in fs do
    if f == "tag" then
      if (← node x) != .str k then return none
    else
      if (← node x) != .mem e k f then return none
      n := n + 1
  let d ← dataAt e
  unless ((d.ctors.lookup k).map (·.length)) == some n && (d.shape == .union) == (fs.any (·.1 == "tag")) do return none
  return some e
def obj (fs : List (String × Id)) (t : Option Ty := none) : M Id := do
  if (← read).ints then if let some e ← whole? fs then return e
  mk (.obj (fs.mergeSort fun a b => a.1 ≤ b.1)) t
/-- `e` with other values for some fields. -/
def spread (e : Id) (fs : List (String × Id)) : M Id := do
  if let .obj es := ← node e then
    unless fs.all (fun f => f.1 != "tag" && (es.lookup f.1).isSome) do throw "a field that isn't there"
    return ← obj (es.map fun (f, x) => (f, (fs.lookup f).getD x)) (← ty? e)
  let [(_, all)] := (← dataAt e).ctors | throw "a copy of no structure"
  unless fs.all (fun f => (all.lookup f.1).isSome) do throw "a field that isn't there"
  obj (← all.mapM fun (f, _) => do match fs.lookup f with | some x => return (f, x) | none => return (f, ← mem e f)) (← ty? e)

/-- The numbers that `e`, a `Nat`, is less than two to the power of, if that is known. -/
def bits (e : Id) : M (Option Nat) := do
  match ← node e with | .prim (.uToNat v) _ => return some v | .prim .charToNat _ => return some 21 | _ => return none
/-- `x` modulo `2 ^ w`. -/
def low (w : Nat) (x : Id) : M Id := do
  let fits : Bool ← match ← ty? x with | some (.u v) => pure (v ≤ w) | some .char => pure (21 ≤ w) | _ => pure false
  if fits then return x
  match ← node x with
  | .lit i _ => mk (.lit (i % 2 ^ w) .int) (some .int)
  | .prim (.uOfNat v) [y] => mk (.prim (.uOfNat (min v w)) [y]) (some (.u (min v w)))
  | _ => mk (.prim (.uOfNat w) [x]) (some (.u w))
/-- An operation on whole numbers (`World.ints`), if it is one. -/
partial def whole (o : Op) (es : List Id) : M (Option Id) := do
  let out (o : Op) (t : Ty) : M (Option Id) := return some (← mk (.prim o es) t)
  let lits ← es.mapM fun e => return match ← node e with | .lit i _ => some i | _ => none
  match o, es, lits with
  | .natAdd, _, _ | .intAdd, _, _ => out .intAdd .int
  | .natMul, _, _ | .intMul, _, _ => out .intMul .int
  | .intSub, _, _ => out .intSub .int
  | .natDiv, _, _ | .intDiv, _, _ => out .intDiv .int
  | .natMod, _, _ | .intMod, _, _ => out .intMod .int
  | .intOfNat, [a], _ | .uToNat _, [a], _ | .charToNat, [a], _ => return some a
  | .uOfNat w, [a], _ => return some (← low w a)
  | .uAdd w, _, _ => return some (← low w (← mk (.prim .intAdd es) (some .int)))
  | .uSub w, _, _ => return some (← low w (← mk (.prim .intSub es) (some .int)))
  | .uMul w, _, _ => return some (← low w (← mk (.prim .intMul es) (some .int)))
  | .uXor w, _, _ => return some (← mk (.prim (.uXor w) es) (some (.u w)))
  | .uShr w, [a, b], _ => return some (← mk (.prim (.uShr w) [a, ← low w.log2 b]) (some (.u w)))
  | .natLt, _, [some a, some b] | .intLt, _, [some a, some b] => return some (← mk (.bool (a < b)) (some bool))
  | .natLt, _, _ | .intLt, _, _ => return some (← known (← mk (.prim .intLt es) (some bool)))
  | .natLe, [a, b], _ | .intLe, [a, b], _ => do
    let some x ← whole .intLt [b, a] | return none
    return some (← not x)
  | .natEq, _, [some a, some b] | .intEq, _, [some a, some b] => return some (← mk (.bool (a == b)) (some bool))
  | .natEq, _, _ | .intEq, _, _ => return some (← known (← mk (.prim .intEq es) (some bool)))
  | .strEq, [a, b], _ => match ← node a, ← node b with
    | .str x, .str y => return some (← mk (.bool (x == y)) (some bool))
    | _, _ => return none
  | _, _, _ => return none
/-- A number, which has no type of its own where numbers are whole numbers. -/
def number (i : Int) (t : Ty) : M Id := do let t := if (← read).ints then .int else t; mk (.lit i t) (some t)
/-- An operation; what a number is as another type and back is the number. -/
partial def prim (o : Op) (es : List Id) (t : Option Ty := none) : M Id := do
  if (← read).ints then if let some e ← whole o es then return e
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
  | .arrGet, a :: _, _ => do match ← held (← ty? a) with | some (.arr t) => mk (.prim o es) (some t) | _ => mk (.prim o es) t
  | .arrToList, a :: _, _ => do match ← held (← ty? a) with | some (.arr t) => mk (.prim o es) (some (.data s!"List<{t.key}>")) | _ => mk (.prim o es) t
  | .arrOfList, a :: _, _ => do
    let t' ← match ← held (← ty? a) with | some (.data l) => pure (((← dataOf l).ctors[1]?.bind (·.2.head?)).map fun p => Ty.arr p.2) | _ => pure none
    mk (.prim o es) (t' <|> t)
  | .arrSet, a :: _, _ | .arrPush, a :: _, _ | .arrAppend, a :: _, _ | .arrSlice, a :: _, _ | .listRevAppend, a :: _, _ => do mk (.prim o es) ((← held (← ty? a)) <|> t)
  | _, _, _ => mk (.prim o es) t
/-- A number of any type, or a character, as a `Nat`. -/
def toNat (e : Id) : M Id := do
  if (← read).ints then return e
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

abbrev Vars := List (String × Id)
def get' (ρ : Vars) (x : String) : M Id := match ρ.lookup x with | some e => return e | none => throw s!"no variable {x}"
def put (ρ : Vars) (x : String) (e : Id) : Vars := match ρ with | [] => [] | (y, v) :: ρ => if x == y then (y, e) :: ρ else (y, v) :: put ρ x e
/-- The variables of a block end with it. -/
def outer (ρ ρ' : Vars) : Vars := ρ'.drop (ρ'.length - ρ.length)
def hostCall (f : Id) (es : List Id) : M Id := do
  let r := match ← ty? f with | some t => some t.uncurry.2 | none => none
  let e ← mk (.host (← get).trace.length f es) r
  modify fun s => { s with trace := e :: s.trace }
  return e

partial def jexpr (ρ : Vars) (e : JE) : M Id := do
  let go := jexpr ρ
  match e with
  | .num n _ => number n .char
  | .ncmp o a b => do
    let side : JE → M Id | .num n _ => number n .nat | e => do toNat (← go e)
    prim (match o with | .lt => .natLt | .le => .natLe | .eq => .natEq) [← side a, ← side b]
  | .big i nat => number i (if nat then .nat else .int)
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
partial def jtest (ρ : Vars) (q : JE) (yes no : M T) : M T := do
  match q with
  | .not q => jtest ρ q no yes
  | .and a b => jtest ρ a (jtest ρ b yes no) no
  | .or a b => jtest ρ a yes (jtest ρ b yes no)
  | .cond c a b => jtest ρ c (jtest ρ a yes no) (jtest ρ b yes no)
  | q => test (← jexpr ρ q) yes no
partial def jtree (ρ : Vars) (e : JE) (k : Id → M T) : M T := do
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
/-- Those of them that were there before the statements: `own` are the ones declared since. -/
partial def jescape (own : List String) : List JS → List String
  | [] => []
  | .const x _ _ :: r | .decl x _ :: r => jescape (x :: own) r
  | .set x _ :: r => (if own.contains x then [] else [x]) ++ jescape own r
  | .block b :: r => jescape own b ++ jescape own r
  | .ifS _ a b :: r => jescape own a ++ jescape own b ++ jescape own r
  | .switch _ cs d :: r => cs.flatMap (jescape own ·.2) ++ jescape own d ++ jescape own r
  | _ :: r => jescape own r
partial def jrun (args : Nat) (ρ : Vars) (ss : List JS) (k : Vars → M T) : M T := do
  match ss with
  | [] => k ρ
  | .const x t e :: r => return .bind t (← jtree ρ e (leaf .val)) fun v => jrun args ((x, v) :: ρ) r k
  | .decl x t :: s :: r => do
    -- (nothing is known of it but its type)
    let ρ := (x, ← fresh (some t)) :: ρ
    if (jescape [] [s]).all (· == x) then
      return .bind t (← jrun args ρ [s] fun ρ => do leaf .val (← get' ρ x)) fun v => jrun args (put ρ x v) r k
    jrun args ρ (s :: r) k
  | .decl _ _ :: [] => k ρ
  | .set x e :: r => do return .bind (← ty? (← get' ρ x)) (← jtree ρ e (leaf .val)) fun v => jrun args (put ρ x v) r k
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

/-! ## For the printers -/

/-- What a printer does with the text of each function, given its proved tree: `insist`, but for the tests, which do more. -/
abbrev Look := World → String → JFn → String → MetaM Unit
/-- It is an error if a text might not do what the proved code does. -/
def insist (language : String) (check : World → String → JFn → String → Except String Unit) : Look := fun w name f text => do
  if let .error e := check w name f text then
    throwError "leanto wrote {name} as {language} that it can't show to be the proved code, which is a bug in leanto:\n{e}\n{text}"
/-- The types that a module's types and functions have, by their text without spaces. A printer makes this once: the check
of each declaration looks in it. -/
def typeTable (text : Ty → String) (types : List (String × Data)) (sigs : Sigs) : Std.HashMap String Ty :=
  let base : List Ty := [.int, .nat, .str, .char, .u 8, .u 16, .u 32, .u 64] ++ types.map fun (l, _) => .data l
  let more := types.flatMap (fun (_, d) => d.ctors.flatMap fun (_, fs) => fs.map (·.2)) ++ sigs.flatMap fun (_, ts, r) => r :: ts
  -- (of two with one text, the first)
  (base ++ more ++ base.map Ty.arr).foldl (fun m t => m.insertIfNew ((text t).replace " " "") t) {}

end Leanto.Backend.Check
