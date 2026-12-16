import Leanto.IR
import Leanto.IR.Value
import Leanto.Bounded
import Std.Data.HashMap
import Std.Data.TreeMap

/-!
# The meaning of each primitive (`proposals/ir-eval.md`, "Primitives")

`evalPrim apply p args` is the value of `p` applied to `args`. Each case is
the Lean function `Leanto/Lower/Prims.lean` maps the primitive to, on the
values of the arguments in the order that function takes them: `nat_sub` is
`Nat.sub`, `list_take` is `List.take n xs` (count first, as Lean 4.36 has it),
`uint8_add` is `UInt8.add`, `string_split_on` is `String.splitOn`.

Fixed-width arithmetic is done in Lean's own types: `uint 8 "add"` converts
its canonical values to `UInt8`, applies `UInt8.add` and converts back. A
`*_boxed` primitive is the same Lean function as its unboxed twin: boxing is
a representation, not a meaning.

Higher-order primitives apply their closures through `apply`, which the
evaluator passes in. Closures are pure, so the order of their calls does not
change a result. A `Std.HashMap` operation whose function takes the map's
contents (`alter`, `modify`, `filter`) is computed by evaluating the closure
on the values first and then calling Lean's own map function with the
decided results, so the map's bucket structure (and so its `toList` order)
is Lean's.

Anything without such a meaning is refused by name.
-/

namespace Leanto.IR.Eval

open Leanto.IR

/-! ## Helpers -/

/-- The `Nat` of a value of the expected kind (the IR is well typed; a
mismatch is a fault). -/
def natOf (v : Val) : EvalM Nat :=
  match v with
  | .nat n => pure n
  | v => failWith s!"expected a Nat, got {v.describe}"

def intOf (v : Val) : EvalM Int :=
  match v with
  | .int i => pure i
  | .nat n => pure (Int.ofNat n)
  | v => failWith s!"expected an Int, got {v.describe}"

def boolOf (v : Val) : EvalM Bool :=
  match v with
  | .bool b => pure b
  | v => failWith s!"expected a Bool, got {v.describe}"

def strOf (v : Val) : EvalM String :=
  match v with
  | .str s => pure s
  | v => failWith s!"expected a String, got {v.describe}"

def charOf (v : Val) : EvalM Char :=
  match v with
  | .char c => pure c
  | v => failWith s!"expected a Char, got {v.describe}"

def listOf (v : Val) : EvalM (List Val) :=
  match v with
  | .list xs => pure xs
  | .array xs => pure xs.toList
  | v => failWith s!"expected a List, got {v.describe}"

def arrayOf (v : Val) : EvalM (Array Val) :=
  match v with
  | .array xs => pure xs
  | .list xs => pure xs.toArray
  | v => failWith s!"expected an Array, got {v.describe}"

/-- A sequence argument: its elements, and whether it is an Array. -/
def seqOf (v : Val) : EvalM (List Val × Bool) :=
  match v with
  | .list xs => pure (xs, false)
  | .array xs => pure (xs.toList, true)
  | v => failWith s!"expected a sequence, got {v.describe}"

/-- A sequence of the kind `arr` says (an Array, or a List). -/
def seqVal (arr : Bool) (xs : List Val) : Val :=
  if arr then .array xs.toArray else .list xs

def optOf (v : Val) : EvalM (Option Val) :=
  match v with
  | .opt o => pure o
  | v => failWith s!"expected an Option, got {v.describe}"

def mapOf (v : Val) : EvalM (Std.HashMap.Raw Key Val) :=
  match v with
  | .map m => pure m
  | v => failWith s!"expected a HashMap, got {v.describe}"

def floatOf (v : Val) : EvalM Float :=
  match v with
  | .float x => pure x
  | v => failWith s!"expected a Float, got {v.describe}"

def uintOf (v : Val) : EvalM (Nat × Nat) :=
  match v with
  | .uint b n => pure (b, n)
  | v => failWith s!"expected a UInt, got {v.describe}"

def sintOf (v : Val) : EvalM (Nat × Int) :=
  match v with
  | .sint b i => pure (b, i)
  | v => failWith s!"expected an Int8..Int64, got {v.describe}"

/-- A key of a native map, or a refusal naming the type. Builtin scalars, pairs,
and structures and enums whose fields are keys (derived `BEq`, `Hashable`). -/
def keyOf (k : Val) : EvalM Key := do
  match k.toKeyL (← read).layouts with
  | some key => pure key
  | none => refuse s!"a map keyed by {k.describe}" "only builtin scalars, pairs, and structures or enums of keys are evaluated"

/-- An ordered map of the evaluator, by its handle. -/
def tmapOf (v : Val) : EvalM (Std.TreeMap.Raw Key Val Key.cmp) :=
  match v with
  | .tmap m => pure m
  | v => failWith s!"expected a TreeMap, got {v.describe}"

/-- A key of an ordered map: a scalar (`Ty.orderedKind?`). -/
def orderedKeyOf (k : Val) : EvalM Key := do
  match k.toKeyL (← read).layouts with
  | some (.prod _ _) => refuse "an ordered map keyed by a pair" "Lean's order on pairs is not a builtin compare (the lowering refuses these)"
  | some (.obj ..) => refuse "an ordered map keyed by a structure or enum" "the lowering translates only the builtin compare"
  | some key => pure key
  | none => refuse s!"an ordered map keyed by {k.describe}" "only builtin scalar keys are evaluated"

/-- A key of an ordered map whose kind the lowering named (`"nat"`, `"string"`, …):
it must be of that kind. -/
def orderedKeyOfKind (kind : Val) (k : Val) : EvalM Key := do
  let key ← orderedKeyOf k
  let ok := match kind, key with
    | .str "nat", .nat _ | .str "int", .int _ | .str "string", .str _ | .str "char", .char _
    | .str "bool", .bool _ => true
    | .str "uint8", .uint 8 _ | .str "uint16", .uint 16 _ | .str "uint32", .uint 32 _
    | .str "uint64", .uint 64 _ => true
    | _, _ => false
  if ok then pure key else failWith s!"an ordered map of kind {kind.describe} got a key of another kind"

/-- Decide each element with a closure, keeping the element's position. -/
def decideAll (apply : Val → List Val → EvalM Val) (f : Val) (xs : List Val) : EvalM (List Bool) :=
  xs.mapM fun x => do boolOf (← apply f [x])

/-- `Lean`'s `merge`: the left head goes first when `le` holds of it and the right head.
Well-founded on the total length (each step drops one element). -/
def mergeM (apply : Val → List Val → EvalM Val) (le : Val) :
    List Val → List Val → EvalM (List Val)
  | [], ys => pure ys
  | xs, [] => pure xs
  | x :: xs, y :: ys => do
    if ← boolOf (← apply le [x, y]) then
      return x :: (← mergeM apply le xs (y :: ys))
    else
      return y :: (← mergeM apply le (x :: xs) ys)
termination_by xs ys => xs.length + ys.length
decreasing_by
  all_goals (try simp_wf)
  all_goals omega

/-- Lean's `List.mergeSort` (`Init/Data/List/Sort/Basic.lean`): split at
`(n+1)/2`, sort both halves, merge taking the left element when `le` says so.
The runtime's faster version is proven equal to it (csimp), so this is the
same function. Lists of fewer than two elements are returned as they are. -/
def mergeSortM (apply : Val → List Val → EvalM Val) (le : Val) (xs : List Val) :
    EvalM (List Val) :=
  if h : xs.length < 2 then pure xs else do
    let n := xs.length
    let l' ← mergeSortM apply le (xs.take ((n + 1) / 2))
    let r' ← mergeSortM apply le (xs.drop ((n + 1) / 2))
    mergeM apply le l' r'
termination_by xs.length
decreasing_by
  all_goals (try simp_wf)
  all_goals (try simp only [List.length_take, List.length_drop] at *)
  all_goals omega

/-- `n` as a fixed-width unsigned value of `bits` (Lean's `UIntN.ofNat`). -/
def uintOfNat (bits n : Nat) : EvalM Val :=
  match bits with
  | 8 => pure (.uint 8 (UInt8.ofNat n).toNat)
  | 16 => pure (.uint 16 (UInt16.ofNat n).toNat)
  | 32 => pure (.uint 32 (UInt32.ofNat n).toNat)
  | 64 => pure (.uint 64 (UInt64.ofNat n).toNat)
  | _ => refuse s!"UInt{bits}" "no such width"

/-! ## Fixed-width arithmetic in Lean's types -/

/-- The operations of `UIntN` on `Nat`s (canonical values below `2^bits`). -/
structure UOps where
  ofNat : Nat → Nat
  add : Nat → Nat → Nat
  sub : Nat → Nat → Nat
  mul : Nat → Nat → Nat
  div : Nat → Nat → Nat
  mod : Nat → Nat → Nat
  land : Nat → Nat → Nat
  lor : Nat → Nat → Nat
  xor : Nat → Nat → Nat
  shl : Nat → Nat → Nat
  shr : Nat → Nat → Nat
  cpl : Nat → Nat
  lt : Nat → Nat → Bool
  le : Nat → Nat → Bool

def mkUOps {α : Type} (ofNat : Nat → α) (toNat : α → Nat)
    (add sub mul div mod land lor xor shl shr : α → α → α) (cpl : α → α)
    (lt le : α → α → Bool) : UOps :=
  { ofNat := fun n => toNat (ofNat n)
    add := fun a b => toNat (add (ofNat a) (ofNat b))
    sub := fun a b => toNat (sub (ofNat a) (ofNat b))
    mul := fun a b => toNat (mul (ofNat a) (ofNat b))
    div := fun a b => toNat (div (ofNat a) (ofNat b))
    mod := fun a b => toNat (mod (ofNat a) (ofNat b))
    land := fun a b => toNat (land (ofNat a) (ofNat b))
    lor := fun a b => toNat (lor (ofNat a) (ofNat b))
    xor := fun a b => toNat (xor (ofNat a) (ofNat b))
    shl := fun a b => toNat (shl (ofNat a) (ofNat b))
    shr := fun a b => toNat (shr (ofNat a) (ofNat b))
    cpl := fun a => toNat (cpl (ofNat a))
    lt := fun a b => lt (ofNat a) (ofNat b)
    le := fun a b => le (ofNat a) (ofNat b) }

def uops : Nat → Option UOps
  | 8 => some (mkUOps UInt8.ofNat UInt8.toNat UInt8.add UInt8.sub UInt8.mul UInt8.div UInt8.mod
      UInt8.land UInt8.lor UInt8.xor UInt8.shiftLeft UInt8.shiftRight UInt8.complement
      (fun a b => decide (a < b)) (fun a b => decide (a ≤ b)))
  | 16 => some (mkUOps UInt16.ofNat UInt16.toNat UInt16.add UInt16.sub UInt16.mul UInt16.div UInt16.mod
      UInt16.land UInt16.lor UInt16.xor UInt16.shiftLeft UInt16.shiftRight UInt16.complement
      (fun a b => decide (a < b)) (fun a b => decide (a ≤ b)))
  | 32 => some (mkUOps UInt32.ofNat UInt32.toNat UInt32.add UInt32.sub UInt32.mul UInt32.div UInt32.mod
      UInt32.land UInt32.lor UInt32.xor UInt32.shiftLeft UInt32.shiftRight UInt32.complement
      (fun a b => decide (a < b)) (fun a b => decide (a ≤ b)))
  | 64 => some (mkUOps UInt64.ofNat UInt64.toNat UInt64.add UInt64.sub UInt64.mul UInt64.div UInt64.mod
      UInt64.land UInt64.lor UInt64.xor UInt64.shiftLeft UInt64.shiftRight UInt64.complement
      (fun a b => decide (a < b)) (fun a b => decide (a ≤ b)))
  | _ => none

/-- The operations of `IntN` on `Int`s (canonical values in range). -/
structure SOps where
  ofInt : Int → Int
  add : Int → Int → Int
  sub : Int → Int → Int
  mul : Int → Int → Int
  div : Int → Int → Int
  mod : Int → Int → Int
  land : Int → Int → Int
  lor : Int → Int → Int
  xor : Int → Int → Int
  shl : Int → Int → Int
  shr : Int → Int → Int
  neg : Int → Int
  abs : Int → Int
  cpl : Int → Int
  pow : Int → Nat → Int
  lt : Int → Int → Bool
  le : Int → Int → Bool
  toNatClamp : Int → Nat
  toUIntNat : Int → Nat

def mkSOps {α : Type} (ofInt : Int → α) (toInt : α → Int)
    (add sub mul div mod land lor xor shl shr : α → α → α) (neg abs cpl : α → α)
    (pow : α → Nat → α) (lt le : α → α → Bool) (toNatClamp toUIntNat : α → Nat) : SOps :=
  { ofInt := fun i => toInt (ofInt i)
    add := fun a b => toInt (add (ofInt a) (ofInt b))
    sub := fun a b => toInt (sub (ofInt a) (ofInt b))
    mul := fun a b => toInt (mul (ofInt a) (ofInt b))
    div := fun a b => toInt (div (ofInt a) (ofInt b))
    mod := fun a b => toInt (mod (ofInt a) (ofInt b))
    land := fun a b => toInt (land (ofInt a) (ofInt b))
    lor := fun a b => toInt (lor (ofInt a) (ofInt b))
    xor := fun a b => toInt (xor (ofInt a) (ofInt b))
    shl := fun a b => toInt (shl (ofInt a) (ofInt b))
    shr := fun a b => toInt (shr (ofInt a) (ofInt b))
    neg := fun a => toInt (neg (ofInt a))
    abs := fun a => toInt (abs (ofInt a))
    cpl := fun a => toInt (cpl (ofInt a))
    pow := fun a n => toInt (pow (ofInt a) n)
    lt := fun a b => lt (ofInt a) (ofInt b)
    le := fun a b => le (ofInt a) (ofInt b)
    toNatClamp := fun a => toNatClamp (ofInt a)
    toUIntNat := fun a => toUIntNat (ofInt a) }

def sops : Nat → Option SOps
  | 8 => some (mkSOps Int8.ofInt Int8.toInt Int8.add Int8.sub Int8.mul Int8.div Int8.mod
      Int8.land Int8.lor Int8.xor Int8.shiftLeft Int8.shiftRight Int8.neg Int8.abs Int8.complement
      Int8.pow (fun a b => decide (a < b)) (fun a b => decide (a ≤ b)) Int8.toNatClampNeg
      (fun a => (Int8.toUInt8 a).toNat))
  | 16 => some (mkSOps Int16.ofInt Int16.toInt Int16.add Int16.sub Int16.mul Int16.div Int16.mod
      Int16.land Int16.lor Int16.xor Int16.shiftLeft Int16.shiftRight Int16.neg Int16.abs Int16.complement
      Int16.pow (fun a b => decide (a < b)) (fun a b => decide (a ≤ b)) Int16.toNatClampNeg
      (fun a => (Int16.toUInt16 a).toNat))
  | 32 => some (mkSOps Int32.ofInt Int32.toInt Int32.add Int32.sub Int32.mul Int32.div Int32.mod
      Int32.land Int32.lor Int32.xor Int32.shiftLeft Int32.shiftRight Int32.neg Int32.abs Int32.complement
      Int32.pow (fun a b => decide (a < b)) (fun a b => decide (a ≤ b)) Int32.toNatClampNeg
      (fun a => (Int32.toUInt32 a).toNat))
  | 64 => some (mkSOps Int64.ofInt Int64.toInt Int64.add Int64.sub Int64.mul Int64.div Int64.mod
      Int64.land Int64.lor Int64.xor Int64.shiftLeft Int64.shiftRight Int64.neg Int64.abs Int64.complement
      Int64.pow (fun a b => decide (a < b)) (fun a b => decide (a ≤ b)) Int64.toNatClampNeg
      (fun a => (Int64.toUInt64 a).toNat))
  | _ => none

/-- The signed value of width `bits` that `i` wraps to (Lean's `IntN.ofInt`). -/
def wrapSigned (bits : Nat) (i : Int) : Option Int :=
  (sops bits).map (·.ofInt i)

/-! ## Strings and positions

A position is its byte offset (`Leanto/Impl.lean`, "Positions"). -/

/-- `Nat` byte offsets as Lean's `String.Pos.Raw`. -/
def posOf (p : Nat) : String.Pos.Raw := ⟨p⟩

/-- Lean's forward search (`Pos.find?`): the first offset `p ≥ q` at which
`hit p` holds, offset by offset over the character boundaries, up to the end
of the string (the end itself is tried, which is where an empty pattern
matches). `q` must be a character boundary. -/
def searchFwdGo (s : String) (hit : Nat → EvalM Bool) (p : Nat) : EvalM (Option Nat) := do
  if ← hit p then return some p
  else if _h : p ≥ String.utf8ByteSize s then return none
  else searchFwdGo s hit (String.Pos.Raw.next s (posOf p)).byteIdx
termination_by String.utf8ByteSize s - p
decreasing_by
  have h2 : p < (String.Pos.Raw.next s (posOf p)).byteIdx := String.Pos.Raw.lt_next s (posOf p)
  omega

/-- Lean's forward search (`Pos.find?`): the first offset `p ≥ q` at which
`hit p` holds, offset by offset over the character boundaries, up to the end
of the string (the end itself is tried, which is where an empty pattern
matches). `q` must be a character boundary. -/
def searchFwd (s : String) (q : Nat) (hit : Nat → EvalM Bool) : EvalM (Option Nat) := do
  unless String.Pos.Raw.isValid s (posOf q) do
    refuse "a string search" s!"the start {q} is not a character boundary"
  searchFwdGo s hit q

/-- Lean's backward search (`Pos.revFind?`): the last character that ends at or
before `q` and satisfies the predicate, as the offset it starts at; the
search goes from `q` towards the start of the string. -/
def searchRevGo (s : String) (hit : Nat → EvalM Bool) (cur : Nat) : EvalM (Option Nat) := do
  if _h : cur = 0 then return none
  else
    let p := (String.Pos.Raw.prev s (posOf cur)).byteIdx
    if ← hit p then return some p
    else searchRevGo s hit p
termination_by cur
decreasing_by
  have hne : (posOf cur) ≠ 0 := by
    intro e
    exact _h (congrArg String.Pos.Raw.byteIdx e)
  have h2 : (String.Pos.Raw.prev s (posOf cur)).byteIdx < cur := String.Pos.Raw.prev_lt_of_pos s (posOf cur) hne
  omega

/-- Lean's backward search (`Pos.revFind?`): the last character that ends at or
before `q` and satisfies the predicate, as the offset it starts at; the
search goes from `q` towards the start of the string. -/
def searchRev (s : String) (q : Nat) (hit : Nat → EvalM Bool) : EvalM (Option Nat) := do
  unless String.Pos.Raw.isValid s (posOf q) do
    refuse "a string search" s!"the end {q} is not a character boundary"
  searchRevGo s hit q


/-! ## Map keys: a literal numeral is a plain `Nat` -/

/- A numeral in the IR is a plain `Nat` literal, whatever type the context
gives it: the lowering writes `5` for a `UInt8` key (see `literalsAs` below,
for fixed-width arithmetic). A map therefore meets the same key as `.nat 5`
(from the literal) and as `.uint 8 5` (from a value), and `Key` keeps them
apart, so `HashMap UInt8 Nat` would hold two entries for `5`. The map
operations below normalize keys to one kind: the kind a stored key or the
incoming key already has, when one is unambiguous (a `UInt8`, an `Int8`, an
`Int` -- never a literal, which is a `Nat` at every numeric type). -/

/-- The numeric value of a key, if it is a plain number. -/
def keyInt? : Key → Option Int
  | .nat n => some (Int.ofNat n)
  | .int i => some i
  | .uint _ n => some (Int.ofNat n)
  | .sint _ i => some i
  | _ => none

/-- `k` read as the kind `tmpl` is of (componentwise for pairs and structures).
Well-founded on the template: a field of the template is a smaller key. -/
def convertKeyLike : Key → Key → Key
  | .nat _, k => match keyInt? k with | some i => .nat i.toNat | none => k
  | .uint b _, k => match keyInt? k with | some i => .uint b (i % (2 ^ b : Int)).toNat | none => k
  | .sint b _, k => match keyInt? k with | some i => .sint b ((wrapSigned b i).getD 0) | none => k
  | .int _, k => match keyInt? k with | some i => .int i | none => k
  | .prod ta tb, .prod a b => .prod (convertKeyLike ta a) (convertKeyLike tb b)
  | .obj _ _ _ fs, .obj ty c idx ks =>
    -- the key keeps its own constructor and index (a `Kind` field's `short`
    -- is not the template's `long`); the template only kinds each field
    .obj ty c idx (ks.map fun (n, kv) =>
      match _h : fs.lookup n with
      | some t => (n, convertKeyLike t kv)
      | none => (n, kv))
  | _, k => k
termination_by tmpl _ => sizeOf tmpl
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have := lookup_sizeOf_lt _ _ _ ‹List.lookup _ _ = _›; omega)
    | omega

mutual
/-- Whether a key contains a component whose kind a literal cannot spell. -/
def keySample? : Key → Bool
  | .uint _ _ | .sint _ _ | .int _ => true
  | .prod a b => keySample? a || keySample? b
  | .obj _ _ _ fs => keySampleFields fs
  | _ => false

/-- `keySample?` over a structure's fields (`List.any`, in order). -/
def keySampleFields : List (String × Key) → Bool
  | [] => false
  | (_, k) :: rest => keySample? k || keySampleFields rest
end

/-- The map `m` and the key `k` in `m`'s kind: stored literal keys are
converted to that kind (once), and `k` is read in it. -/
def mapKeyIn (m : Std.HashMap.Raw Key Val) (k : Key) : Std.HashMap.Raw Key Val × Key :=
  let rebuild (tmpl : Key) : Std.HashMap.Raw Key Val × Key :=
    (if m.toList.any (fun (s, _) => !(convertKeyLike tmpl s == s)) then
      Std.HashMap.Raw.ofList (m.toList.map fun (s, v) => (convertKeyLike tmpl s, v))
    else m, convertKeyLike tmpl k)
  match m.keys.find? keySample? with
  | some tmpl => rebuild tmpl
  | none => if keySample? k then rebuild k else (m, k)

/-- `mapKeyIn` for a value key, in the evaluator. -/
def mapKeyOf (m : Std.HashMap.Raw Key Val) (kv : Val) : EvalM (Std.HashMap.Raw Key Val × Key) := do
  pure (mapKeyIn m (← keyOf kv))

/-- `Std.HashMap.alter` on a map of the evaluator: the `Raw₀` function
`HashMap.alter` runs (`DHashMap.Const.alter`). `Std.HashMap.Raw.alter` runs it
too, but its signature asks for `EquivBEq Key`, which `HashMap.alter` does not;
the branch with no buckets is `Raw`'s, and a map the evaluator builds from `∅`
always has buckets. -/
def rawAlter (m : Std.HashMap.Raw Key Val) (a : Key) (f : Option Val → Option Val) : Std.HashMap.Raw Key Val :=
  if h : 0 < m.inner.buckets.size then ⟨Std.DHashMap.Internal.Raw₀.Const.alter ⟨m.inner, h⟩ a f⟩ else ∅

/-- `Std.HashMap.modify` on a map of the evaluator (as `rawAlter`). -/
def rawModify (m : Std.HashMap.Raw Key Val) (a : Key) (f : Val → Val) : Std.HashMap.Raw Key Val :=
  if h : 0 < m.inner.buckets.size then ⟨Std.DHashMap.Internal.Raw₀.Const.modify ⟨m.inner, h⟩ a f⟩ else ∅

/-- Insert `(k, v)` into `acc`, in `acc`'s key kind (see `mapKeyIn`). -/
def insertNorm (acc : Std.HashMap.Raw Key Val) (k : Key) (v : Val) : Std.HashMap.Raw Key Val :=
  let (acc', kk) := mapKeyIn acc k
  acc'.insert kk v

/-- Whether two values are the same key, up to a literal numeral's missing
width (a list element `5` and the `UInt8` `5` it is compared with). An element
with no key (a `Float`, an `Option`, a function, a structure the program's
layouts do not key) cannot be compared this way: that is a refusal ("not
evaluated"), never a silent `false`, which would agree with Lean whenever
its answer happens to be `false` too. -/
def keyEqM (x a : Val) : EvalM Bool := do
  let lay := (← read).layouts
  match x.toKeyL lay, a.toKeyL lay with
  | some kx, some ka => pure (kx == ka || convertKeyLike ka kx == ka || convertKeyLike kx ka == kx)
  | _, _ => refuse s!"a list compared by key ({x.describe} against {a.describe})" "not evaluated yet: the elements have no key (only builtin scalars, pairs, and structures or enums of keys are compared)"

/-! ## The primitives -/

/-- The value of primitive `p` on `args`, by its arms. `apply` applies a
closure value. An op with no arm, an op at the wrong arity and an op whose
arguments are of the wrong kind all end in the same refusal;
`evalPrim` below tells the middle one apart. -/
def evalPrimArms (apply : Val → List Val → EvalM Val) (p : Prim) (args : List Val) : EvalM Val := do
  match p, args with
  -- Bool
  -- (`evalExprD` evaluates `bool_and`/`bool_or` lazily and never reaches these
  -- two arms with their operands: see Leanto/IR/Eval.lean, "Short-circuit")
  | .bool_and, [a, b] => return .bool ((← boolOf a) && (← boolOf b))
  | .bool_or, [a, b] => return .bool ((← boolOf a) || (← boolOf b))
  | .bool_not, [a] => return .bool !(← boolOf a)
  | .bool_eq, [a, b] => return .bool ((← boolOf a) == (← boolOf b))
  -- Nat
  | .nat_add, [a, b] => return .nat ((← natOf a) + (← natOf b))
  | .nat_sub, [a, b] => return .nat ((← natOf a) - (← natOf b))
  | .nat_mul, [a, b] => return .nat ((← natOf a) * (← natOf b))
  | .nat_div, [a, b] => return .nat ((← natOf a) / (← natOf b))
  | .nat_mod, [a, b] => return .nat ((← natOf a) % (← natOf b))
  | .nat_pow, [a, b] => return .nat (Nat.pow (← natOf a) (← natOf b))
  | .nat_land, [a, b] => return .nat (Nat.land (← natOf a) (← natOf b))
  | .nat_lor, [a, b] => return .nat (Nat.lor (← natOf a) (← natOf b))
  | .nat_xor, [a, b] => return .nat (Nat.xor (← natOf a) (← natOf b))
  | .nat_shl, [a, b] => return .nat (Nat.shiftLeft (← natOf a) (← natOf b))
  | .nat_shr, [a, b] => return .nat (Nat.shiftRight (← natOf a) (← natOf b))
  | .nat_max, [a, b] => return .nat (Nat.max (← natOf a) (← natOf b))
  | .nat_min, [a, b] => return .nat (Nat.min (← natOf a) (← natOf b))
  | .nat_eq, [a, b] => return .bool (decide ((← natOf a) = (← natOf b)))
  | .nat_lt, [a, b] => return .bool (decide ((← natOf a) < (← natOf b)))
  | .nat_le, [a, b] => return .bool (decide ((← natOf a) ≤ (← natOf b)))
  | .nat_repr, [a] => return .str (Nat.repr (← natOf a))
  -- Int
  | .int_add, [a, b] => return .int ((← intOf a) + (← intOf b))
  | .int_sub, [a, b] => return .int ((← intOf a) - (← intOf b))
  | .int_mul, [a, b] => return .int ((← intOf a) * (← intOf b))
  | .int_div, [a, b] => return .int (Int.ediv (← intOf a) (← intOf b))
  | .int_mod, [a, b] => return .int (Int.emod (← intOf a) (← intOf b))
  | .int_neg, [a] => return .int (Int.neg (← intOf a))
  | .int_of_nat, [a] => return .int (Int.ofNat (← natOf a))
  | .int_to_nat, [a] => return .nat (Int.toNat (← intOf a))
  | .int_nat_abs, [a] => return .nat (Int.natAbs (← intOf a))
  | .int_eq, [a, b] => return .bool (decide ((← intOf a) = (← intOf b)))
  | .int_lt, [a, b] => return .bool (decide ((← intOf a) < (← intOf b)))
  | .int_le, [a, b] => return .bool (decide ((← intOf a) ≤ (← intOf b)))
  | .int_repr, [a] => return .str (Int.repr (← intOf a))
  -- Bounded numbers: `Leanto.Nat53`/`Int53` saturate on construction
  | .n53_lit, [a] => return .nat (Leanto.Nat53.ofNat (← natOf a)).val
  | .n53_of_nat, [a] => return .nat (Leanto.Nat53.ofNat (← natOf a)).val
  | .n53_to_nat, [a] => return .nat (← natOf a)
  | .n53_to_i53, [a] => return .int (Int.ofNat (← natOf a))
  | .n53_add, [a, b] => return .nat (Leanto.Nat53.add (Leanto.Nat53.ofNat (← natOf a)) (Leanto.Nat53.ofNat (← natOf b))).val
  | .n53_sub, [a, b] => return .nat (Leanto.Nat53.sub (Leanto.Nat53.ofNat (← natOf a)) (Leanto.Nat53.ofNat (← natOf b))).val
  | .n53_mul, [a, b] => return .nat (Leanto.Nat53.mul (Leanto.Nat53.ofNat (← natOf a)) (Leanto.Nat53.ofNat (← natOf b))).val
  | .n53_div, [a, b] => return .nat (Leanto.Nat53.div (Leanto.Nat53.ofNat (← natOf a)) (Leanto.Nat53.ofNat (← natOf b))).val
  | .n53_mod, [a, b] => return .nat (Leanto.Nat53.mod (Leanto.Nat53.ofNat (← natOf a)) (Leanto.Nat53.ofNat (← natOf b))).val
  | .n53_min, [a, b] => return .nat (Leanto.Nat53.min (Leanto.Nat53.ofNat (← natOf a)) (Leanto.Nat53.ofNat (← natOf b))).val
  | .n53_max, [a, b] => return .nat (Leanto.Nat53.max (Leanto.Nat53.ofNat (← natOf a)) (Leanto.Nat53.ofNat (← natOf b))).val
  | .n53_eq, [a, b] => return .bool (decide ((← natOf a) = (← natOf b)))
  | .n53_lt, [a, b] => return .bool (decide ((← natOf a) < (← natOf b)))
  | .n53_le, [a, b] => return .bool (decide ((← natOf a) ≤ (← natOf b)))
  | .i53_lit, [a] => return .int (Leanto.Int53.ofInt (← intOf a)).val
  | .i53_of_int, [a] => return .int (Leanto.Int53.ofInt (← intOf a)).val
  | .i53_of_nat, [a] => return .int (Leanto.Int53.ofInt (Int.ofNat (← natOf a))).val
  | .i53_to_int, [a] => return .int (← intOf a)
  | .i53_to_n53, [a] => return .nat (Leanto.Int53.toNat53 (Leanto.Int53.ofInt (← intOf a))).val
  | .i53_neg, [a] => return .int (Leanto.Int53.neg (Leanto.Int53.ofInt (← intOf a))).val
  | .i53_add, [a, b] => return .int (Leanto.Int53.add (Leanto.Int53.ofInt (← intOf a)) (Leanto.Int53.ofInt (← intOf b))).val
  | .i53_sub, [a, b] => return .int (Leanto.Int53.sub (Leanto.Int53.ofInt (← intOf a)) (Leanto.Int53.ofInt (← intOf b))).val
  | .i53_mul, [a, b] => return .int (Leanto.Int53.mul (Leanto.Int53.ofInt (← intOf a)) (Leanto.Int53.ofInt (← intOf b))).val
  | .i53_div, [a, b] => return .int (Leanto.Int53.div (Leanto.Int53.ofInt (← intOf a)) (Leanto.Int53.ofInt (← intOf b))).val
  | .i53_mod, [a, b] => return .int (Leanto.Int53.mod (Leanto.Int53.ofInt (← intOf a)) (Leanto.Int53.ofInt (← intOf b))).val
  | .i53_min, [a, b] => return .int (Leanto.Int53.min (Leanto.Int53.ofInt (← intOf a)) (Leanto.Int53.ofInt (← intOf b))).val
  | .i53_max, [a, b] => return .int (Leanto.Int53.max (Leanto.Int53.ofInt (← intOf a)) (Leanto.Int53.ofInt (← intOf b))).val
  | .i53_eq, [a, b] => return .bool (decide ((← intOf a) = (← intOf b)))
  | .i53_lt, [a, b] => return .bool (decide ((← intOf a) < (← intOf b)))
  | .i53_le, [a, b] => return .bool (decide ((← intOf a) ≤ (← intOf b)))
  -- Index and list cursors (`Leanto/IR.lean`, "List cursors")
  | .index_zero, [] => return .nat 0
  | .index_add, [i, k] => return .nat ((← natOf i) + (← natOf k))
  | .index_lt, [i, k] => return .bool (decide ((← natOf i) < (← natOf k)))
  | .list_done, [xs, i] => return .bool (decide ((← listOf xs).length ≤ (← natOf i)))
  -- `List.get?Internal`: the element `i` cells in, if there is one (`xs[i]?`)
  | .list_get_opt, [xs, i] => return .opt ((← listOf xs)[← natOf i]?)
  | .list_at, [xs, i] => do
    match (← listOf xs)[← natOf i]? with
    | some v => return v
    | none => failWith "list_at past the end"
  | .list_drop, [xs, i] => return .list ((← listOf xs).drop (← natOf i))
  -- Stacks (`Leanto/Unrecurse.lean`): a list whose top is its head
  | .stack_new, [] => return .list []
  | .stack_push, [s, x] => return .list (x :: (← listOf s))
  | .stack_top, [s] => do
    match (← listOf s) with
    | x :: _ => return x
    | [] => failWith "stack_top of an empty stack"
  | .stack_pop, [s] => do
    match (← listOf s) with
    | _ :: rest => return .list rest
    | [] => failWith "stack_pop of an empty stack"
  -- Char
  | .char_of_nat, [a] => return .char (Char.ofNat (← natOf a))
  | .char_to_nat, [a] => return .nat (Char.toNat (← charOf a))
  | .char_val, [a] => return .uint 32 (Char.val (← charOf a)).toNat
  | .char_eq, [a, b] => return .bool (decide ((← charOf a) = (← charOf b)))
  | .char_lt, [a, b] => return .bool (decide ((← charOf a) < (← charOf b)))
  | .char_le, [a, b] => return .bool (decide ((← charOf a) ≤ (← charOf b)))
  | .enum_eq, [a, b] => do
    match a, b with
    | .rec_ _ c _, .rec_ _ d _ => return .bool (c == d)
    | _, _ => failWith "enum_eq of values that are not constructors"
  -- Strings
  | .string_append, [a, b] => return .str ((← strOf a) ++ (← strOf b))
  | .string_length, [a] => return .nat (String.length (← strOf a))
  | .string_eq, [a, b] => return .bool (decide ((← strOf a) = (← strOf b)))
  | .string_lt, [a, b] => return .bool (decide ((← strOf a) < (← strOf b)))
  | .string_intercalate, [sep, xs] => do
    let parts ← (← listOf xs).mapM strOf
    return .str (String.intercalate (← strOf sep) parts)
  | .string_to_list, [a] => return .list ((← strOf a).toList.map .char)
  | .string_of_list, [xs] => do
    let cs ← (← listOf xs).mapM charOf
    return .str (String.ofList cs)
  | .string_push, [s, c] => return .str ((← strOf s).push (← charOf c))
  | .string_singleton, [c] => return .str (String.singleton (← charOf c))
  | .string_split_on, [s, sep] => return .list ((String.splitOn (← strOf s) (← strOf sep)).map .str)
  | .string_to_utf8, [s] => return .array ((← strOf s).toUTF8.toList.map fun b => .uint 8 b.toNat).toArray
  | .string_utf8_size, [s] => return .nat (String.utf8ByteSize (← strOf s))
  | .string_get, [s, p] => return .char (String.Pos.Raw.get (← strOf s) (posOf (← natOf p)))
  | .string_prev, [s, p] => return .nat (String.Pos.Raw.prev (← strOf s) (posOf (← natOf p))).byteIdx
  | .string_extract, [s, b, e] =>
    return .str (String.Pos.Raw.extract (← strOf s) (posOf (← natOf b)) (posOf (← natOf e)))
  | .string_is_valid, [s, p] => return .bool (String.Pos.Raw.isValid (← strOf s) (posOf (← natOf p)))
  | .string_contains, [s, pat] => return .bool (String.contains (← strOf s) (← strOf pat))
  | .string_replace, [s, pat, rep] => return .str (String.replace (← strOf s) (← strOf pat) (← strOf rep))
  -- Pattern searches. A `Char → Bool` pattern tests the character at the
  -- offset (none at the end); a `String` pattern matches where the rest of the
  -- string starts with it.
  | .string_find, [s, pred, q] => do
    let str ← strOf s
    let r ← searchFwd str (← natOf q) fun p =>
      if p ≥ String.utf8ByteSize str then pure false
      else do boolOf (← apply pred [.char (String.Pos.Raw.get str (posOf p))])
    return .opt (r.map .nat)
  | .string_find_str, [s, pat, q] => do
    let str ← strOf s
    let pt ← strOf pat
    let r ← searchFwd str (← natOf q) fun p =>
      pure ((String.Pos.Raw.extract str (posOf p) (String.rawEndPos str)).startsWith pt)
    return .opt (r.map .nat)
  | .string_rev_find, [s, pred, q] => do
    let str ← strOf s
    let r ← searchRev str (← natOf q) fun p =>
      do boolOf (← apply pred [.char (String.Pos.Raw.get str (posOf p))])
    return .opt (r.map .nat)
  -- Float (`Float.*`; `Float.beq` is `==`, `Float.decLt`/`decLe` decide `<`/`≤`)
  | .float .add, [a, b] => return .float ((← floatOf a) + (← floatOf b))
  | .float .sub, [a, b] => return .float ((← floatOf a) - (← floatOf b))
  | .float .mul, [a, b] => return .float ((← floatOf a) * (← floatOf b))
  | .float .div, [a, b] => return .float ((← floatOf a) / (← floatOf b))
  | .float .neg, [a] => return .float (Float.neg (← floatOf a))
  | .float .abs, [a] => return .float (Float.abs (← floatOf a))
  | .float .sqrt, [a] => return .float (Float.sqrt (← floatOf a))
  | .float .pow, [a, b] => return .float (Float.pow (← floatOf a) (← floatOf b))
  | .float .floor, [a] => return .float (Float.floor (← floatOf a))
  | .float .ceil, [a] => return .float (Float.ceil (← floatOf a))
  | .float .round, [a] => return .float (Float.round (← floatOf a))
  | .float .min, [a, b] => return .float (Float.minimum (← floatOf a) (← floatOf b))
  | .float .max, [a, b] => return .float (Float.maximum (← floatOf a) (← floatOf b))
  | .float .eq, [a, b] => return .bool (Float.beq (← floatOf a) (← floatOf b))
  | .float .lt, [a, b] => return .bool (decide ((← floatOf a) < (← floatOf b)))
  | .float .le, [a, b] => return .bool (decide ((← floatOf a) ≤ (← floatOf b)))
  | .float .is_nan, [a] => return .bool (Float.isNaN (← floatOf a))
  | .float .is_inf, [a] => return .bool (Float.isInf (← floatOf a))
  | .float .is_finite, [a] => return .bool (Float.isFinite (← floatOf a))
  | .float .to_string, [a] => return .str (Float.toString (← floatOf a))
  | .float .of_nat, [a] => return .float (Float.ofNat (← natOf a))
  | .float .of_int, [a] => return .float (Float.ofInt (← intOf a))
  | .float .of_bits, [a] => do
    let (_, n) ← uintOf a
    return .float (Float.ofBits (UInt64.ofNat n))
  | .float .to_bits, [a] => return .uint 64 (Float.toBits (← floatOf a)).toNat
  | .float .of_scientific, [m, s, e] => do
    return .float (Float.ofScientific (← natOf m) (← boolOf s) (← natOf e))
  | .float .to_uint8, [a] => return .uint 8 (Float.toUInt8 (← floatOf a)).toNat
  | .float .to_uint16, [a] => return .uint 16 (Float.toUInt16 (← floatOf a)).toNat
  | .float .to_uint32, [a] => return .uint 32 (Float.toUInt32 (← floatOf a)).toNat
  | .float .to_uint64, [a] => return .uint 64 (Float.toUInt64 (← floatOf a)).toNat
  | .float .to_int8, [a] => return .sint 8 (Float.toInt8 (← floatOf a)).toInt
  | .float .to_int16, [a] => return .sint 16 (Float.toInt16 (← floatOf a)).toInt
  | .float .to_int32, [a] => return .sint 32 (Float.toInt32 (← floatOf a)).toInt
  | .float .to_int64, [a] => return .sint 64 (Float.toInt64 (← floatOf a)).toInt
  | .float .from_uint8, [a] => return .float (UInt8.toFloat (UInt8.ofNat (← uintOf a).2))
  | .float .from_uint16, [a] => return .float (UInt16.toFloat (UInt16.ofNat (← uintOf a).2))
  | .float .from_uint32, [a] => return .float (UInt32.toFloat (UInt32.ofNat (← uintOf a).2))
  | .float .from_uint64, [a] => return .float (UInt64.toFloat (UInt64.ofNat (← uintOf a).2))
  | .float .from_int8, [a] => return .float (Int8.toFloat (Int8.ofInt (← sintOf a).2))
  | .float .from_int16, [a] => return .float (Int16.toFloat (Int16.ofInt (← sintOf a).2))
  | .float .from_int32, [a] => return .float (Int32.toFloat (Int32.ofInt (← sintOf a).2))
  | .float .from_int64, [a] => return .float (Int64.toFloat (Int64.ofInt (← sintOf a).2))
  -- Panics: `panic msg dflt` is `dflt`; `panic_unless ok msg e` is `e` (Lean
  -- prints the message and carries on with the same value)
  | .panic, [_, d] => return d
  | .panic_unless, [ok, _, e] => do
    let _ ← boolOf ok
    return e
  -- Sequences. The lowering uses list primitives on arrays too (`Array.map`
  -- is `list_map`: the same Lean function on either), so a sequence argument
  -- is a list or an array, and the result has the same kind as the sequence
  -- (`seqOf`, `seqVal`). The IR's declared types coerce a value where it is
  -- bound (`Eval.coerce`), which is where a list and an array are told apart.
  | .list_nil, [] => return .list []
  | .list_cons, [h, t] => do
    let (xs, arr) ← seqOf t
    return seqVal arr (h :: xs)
  | .list_length, [xs] => return .nat (← seqOf xs).1.length
  | .list_is_empty, [xs] => return .bool (← seqOf xs).1.isEmpty
  | .list_reverse, [xs] => do
    let (ys, arr) ← seqOf xs
    return seqVal arr ys.reverse
  | .list_append, [xs, ys] => do
    let (as, arr1) ← seqOf xs
    let (bs, arr2) ← seqOf ys
    return seqVal (arr1 && arr2) (as ++ bs)
  | .list_head, [xs] => return .opt (← seqOf xs).1.head?
  | .list_head_boxed, [xs] => return .opt (← seqOf xs).1.head?
  | .list_head_d, [xs, d] => return (← seqOf xs).1.headD d
  | .list_last, [xs] => return .opt (← seqOf xs).1.getLast?
  | .list_last_boxed, [xs] => return .opt (← seqOf xs).1.getLast?
  | .list_take, [n, xs] => do
    let (ys, arr) ← seqOf xs
    return seqVal arr (ys.take (← natOf n))
  | .list_dropn, [n, xs] => do
    let (ys, arr) ← seqOf xs
    return seqVal arr (ys.drop (← natOf n))
  | .list_range, [n] => return .list ((List.range (← natOf n)).map .nat)
  | .list_replicate, [n, a] => return .list (List.replicate (← natOf n) a)
  | .list_zip, [xs, ys] => do
    let pairs := (← seqOf xs).1.zip (← seqOf ys).1
    return .list (pairs.map fun (a, b) => .prod a b)
  | .list_zip_idx, [xs, s] => do
    let (ys, arr) ← seqOf xs
    let s ← natOf s
    return seqVal arr ((ys.zipIdx s).map fun (a, i) => .prod a (.nat i))
  | .list_erase_idx, [xs, i] => do
    let (ys, arr) ← seqOf xs
    return seqVal arr (ys.eraseIdx (← natOf i))
  | .list_contains, [xs, a] => do
    let ys := (← seqOf xs).1
    -- an empty list contains nothing, whatever the element type: no comparison is made
    if ys.isEmpty then return .bool false
    return .bool ((← ys.mapM fun x => keyEqM x a).any id)
  | .list_elem, [a, xs] => do
    let ys := (← seqOf xs).1
    if ys.isEmpty then return .bool false
    return .bool ((← ys.mapM fun x => keyEqM x a).any id)
  | .list_sum, [xs] => do
    let ys := (← seqOf xs).1
    match ys with
    | [] => return .nat 0
    | .nat _ :: _ => return .nat ((← ys.mapM natOf).foldl (· + ·) 0)
    | .int _ :: _ => return .int ((← ys.mapM intOf).foldl (· + ·) 0)
    | v :: _ => refuse s!"List.sum of {v.describe}" "only Nat and Int sums are evaluated"
  | .list_get_bang, [inst, xs, i] => do
    let ys := (← seqOf xs).1
    match ys[← natOf i]? with
    | some v => return v
    | none => match inst with
      | .rec_ _ _ fs => match fs.lookup "default" with
        | some d => return d
        | none => failWith "an Inhabited dictionary without default"
      | v => failWith s!"an Inhabited dictionary is {v.describe}"
  | .list_map, [f, xs] => do
    let (ys, arr) ← seqOf xs
    return seqVal arr (← ys.mapM fun x => apply f [x])
  | .list_map_idx, [f, xs] => do
    let (ys, arr) ← seqOf xs
    let rec go (i : Nat) : List Val → EvalM (List Val)
      | [] => pure []
      | x :: rest => do return (← apply f [.nat i, x]) :: (← go (i + 1) rest)
    return seqVal arr (← go 0 ys)
  | .list_filter, [f, xs] => do
    let (ys, arr) ← seqOf xs
    let keep ← decideAll apply f ys
    return seqVal arr ((ys.zip keep).filter (·.2) |>.map (·.1))
  | .list_filter_map, [f, xs] => do
    let (ys, arr) ← seqOf xs
    let rs ← ys.mapM fun x => do optOf (← apply f [x])
    return seqVal arr (rs.filterMap id)
  | .list_filter_map_boxed, [f, xs] => do
    let (ys, arr) ← seqOf xs
    let rs ← ys.mapM fun x => do optOf (← apply f [x])
    return seqVal arr (rs.filterMap id)
  | .list_foldl, [f, init, xs] => do
    (← seqOf xs).1.foldlM (fun acc x => apply f [acc, x]) init
  | .list_foldr, [f, init, xs] => do
    (← seqOf xs).1.foldrM (fun x acc => apply f [x, acc]) init
  | .list_all, [xs, p] => do
    let ys := (← seqOf xs).1
    return .bool ((← decideAll apply p ys).all id)
  | .list_any, [xs, p] => do
    let ys := (← seqOf xs).1
    return .bool ((← decideAll apply p ys).any id)
  | .list_find, [p, xs] => do
    let ys := (← seqOf xs).1
    let keep ← decideAll apply p ys
    return .opt ((ys.zip keep).find? (·.2) |>.map (·.1))
  | .list_find_boxed, [p, xs] => do
    let ys := (← seqOf xs).1
    let keep ← decideAll apply p ys
    return .opt ((ys.zip keep).find? (·.2) |>.map (·.1))
  | .list_partition, [p, xs] => do
    let (ys, arr) ← seqOf xs
    let keep ← decideAll apply p ys
    let yes := (ys.zip keep).filter (·.2) |>.map (·.1)
    let no := (ys.zip keep).filter (!·.2) |>.map (·.1)
    return .prod (seqVal arr yes) (seqVal arr no)
  | .list_zip_with, [f, xs, ys] => do
    let (as, arr) ← seqOf xs
    let bs := (← seqOf ys).1
    return seqVal arr (← (as.zip bs).mapM fun (a, b) => apply f [a, b])
  | .list_merge_sort, [xs, le] => do
    let (ys, arr) ← seqOf xs
    return seqVal arr (← mergeSortM apply le ys)
  -- Option, Except, Prod
  | .option_none, [] => return .opt none
  | .option_some, [a] => return .opt (some a)
  | .option_some_boxed, [a] => return .opt (some a)
  | .option_is_some, [o] => return .bool (← optOf o).isSome
  | .option_is_none, [o] => return .bool (← optOf o).isNone
  | .option_get_d, [o, d] => return ((← optOf o).getD d)
  | .option_get_d_boxed, [o, d] => return ((← optOf o).getD d)
  | .option_map, [f, o] => do
    match (← optOf o) with
    | some a => return .opt (some (← apply f [a]))
    | none => return .opt none
  | .option_map_boxed_both, [f, o] => do
    match (← optOf o) with
    | some a => return .opt (some (← apply f [a]))
    | none => return .opt none
  | .option_map_boxed_out, [f, o] => do
    match (← optOf o) with
    | some a => return .opt (some (← apply f [a]))
    | none => return .opt none
  | .option_map_boxed_in, [f, o] => do
    match (← optOf o) with
    | some a => return .opt (some (← apply f [a]))
    | none => return .opt none
  | .except_ok, [a] => return .exc (.ok a)
  | .except_error, [e] => return .exc (.error e)
  | .prod_mk, [a, b] => return .prod a b
  | .prod_fst, [p] => match p with
    | .prod a _ => return a
    | v => failWith s!"Prod.fst of {v.describe}"
  | .prod_snd, [p] => match p with
    | .prod _ b => return b
    | v => failWith s!"Prod.snd of {v.describe}"
  -- Arrays. `Array.size`, `push`, `set!` (out of range: unchanged, as Lean)
  | .array_empty, [] => return .array #[]
  | .array_size, [a] => return .nat (← arrayOf a).size
  | .array_push, [a, v] => return .array ((← arrayOf a).push v)
  | .array_get, [a, i] => do
    match (← arrayOf a)[← natOf i]? with
    | some v => return v
    | none => failWith "Array.getInternal past the end"
  | .array_get_d, [a, i, d] => return ((← arrayOf a)[← natOf i]?.getD d)
  | .array_set, [a, i, v] => do
    let xs ← arrayOf a
    let k ← natOf i
    return .array (if k < xs.size then xs.set! k v else xs)
  | .array_modify, [a, i, f] => do
    let xs ← arrayOf a
    let k ← natOf i
    if h : k < xs.size then
      return .array (xs.set! k (← apply f [xs[k]]))
    else return .array xs
  | .array_erase_idx_bang, [a, i] => do
    let xs ← arrayOf a
    let k ← natOf i
    -- out of range, `panic! "invalid index"` returns `default`, which for an
    -- Array is the empty one (`Array.instInhabited`), whatever its elements are
    if k < xs.size then return .array (xs.eraseIdx! k) else return .array #[]
  | .array_extract, [a, s, e] => return .array ((← arrayOf a).extract (← natOf s) (← natOf e))
  | .array_to_list, [a] => match a with
    | .array xs => return .list xs.toList
    | .list xs => return .array xs.toArray
    | v => failWith s!"array_to_list of {v.describe}"
  | .array_foldl, [f, init, a, s, e] => do
    let xs ← arrayOf a
    let sub := (xs.toList.drop (← natOf s)).take ((← natOf e) - (← natOf s))
    sub.foldlM (fun acc x => apply f [acc, x]) init
  | .array_all, [a, p, s, e] => do
    let sub := ((← arrayOf a).toList.drop (← natOf s)).take ((← natOf e) - (← natOf s))
    return .bool ((← decideAll apply p sub).all id)
  | .array_any, [a, p, s, e] => do
    let sub := ((← arrayOf a).toList.drop (← natOf s)).take ((← natOf e) - (← natOf s))
    return .bool ((← decideAll apply p sub).any id)
  | .array_filter, [p, a, s, e] => do
    let sub := ((← arrayOf a).toList.drop (← natOf s)).take ((← natOf e) - (← natOf s))
    let keep ← decideAll apply p sub
    return .array ((sub.zip keep).filter (·.2) |>.map (·.1)).toArray
  -- Maps (`Std.HashMap`), and sets (`Std.HashSet`, a map to `Unit`)
  | .map_empty, [] => return Val.map ∅
  | .map_size, [m] => return .nat (← mapOf m).size
  | .map_is_empty, [m] => return .bool (← mapOf m).isEmpty
  | .map_contains, [m, k] => do
    let (mm, kk) ← mapKeyOf (← mapOf m) k
    return .bool (mm.contains kk)
  | .map_get, [m, k] => do
    let (mm, kk) ← mapKeyOf (← mapOf m) k
    return .opt (mm.get? kk)
  | .map_get_boxed, [m, k] => do
    let (mm, kk) ← mapKeyOf (← mapOf m) k
    return .opt (mm.get? kk)
  | .map_get_present, [m, k] => do
    let (mm, kk) ← mapKeyOf (← mapOf m) k
    match mm.get? kk with
    | some v => return v
    | none => failWith "HashMap.get of an absent key"
  | .map_get_d, [m, k, d] => do
    let (mm, kk) ← mapKeyOf (← mapOf m) k
    return (mm.getD kk d)
  | .map_insert, [m, k, v] => do
    let (mm, kk) ← mapKeyOf (← mapOf m) k
    return .map (mm.insert kk v)
  | .map_insert_if_new, [m, k, v] => do
    let (mm, kk) ← mapKeyOf (← mapOf m) k
    return .map (mm.insertIfNew kk v)
  | .map_erase, [m, k] => do
    let (mm, kk) ← mapKeyOf (← mapOf m) k
    return .map (mm.erase kk)
  | .map_insert_many, [m, xs] => do
    let mut acc ← mapOf m
    for x in ← listOf xs do
      match x with
      | .prod k v => acc := insertNorm acc (← keyOf k) v
      | v => failWith s!"HashMap.insertMany of {v.describe}"
    return .map acc
  | .map_of_list, [xs] => do
    let mut acc : Std.HashMap.Raw Key Val := {}
    for x in ← listOf xs do
      match x with
      | .prod k v => acc := insertNorm acc (← keyOf k) v
      | v => failWith s!"HashMap.ofList of {v.describe}"
    return .map acc
  | .map_to_list, [m] => return .list ((← mapOf m).toList.map fun (k, v) => .prod k.toVal v)
  | .map_keys, [m] => return .list ((← mapOf m).keys.map Key.toVal)
  | .map_values, [m] => return .list (← mapOf m).values
  | .map_union, [m, n] => do
    let mut acc ← mapOf m
    for (k, v) in (← mapOf n).toList do
      acc := insertNorm acc k v
    return .map acc
  | .map_inter, [m, n] => do
    let b ← mapOf n
    let a ← mapOf m
    return .map (a.filter fun k _ => b.contains (mapKeyIn b k).2)
  | .map_diff, [m, n] => do
    let b ← mapOf n
    let a ← mapOf m
    return .map (a.filter fun k _ => !b.contains (mapKeyIn b k).2)
  | .map_alter, [m, k, f] => do
    let (mm, kk) ← mapKeyOf (← mapOf m) k
    let r ← optOf (← apply f [.opt (mm.get? kk)])
    return .map (rawAlter mm kk (fun _ => r))
  | .map_alter_boxed, [m, k, f] => do
    let (mm, kk) ← mapKeyOf (← mapOf m) k
    let r ← optOf (← apply f [.opt (mm.get? kk)])
    return .map (rawAlter mm kk (fun _ => r))
  | .map_modify, [m, k, f] => do
    let (mm, kk) ← mapKeyOf (← mapOf m) k
    match mm.get? kk with
    | some v =>
      let r ← apply f [v]
      return .map (rawModify mm kk (fun _ => r))
    | none => return .map mm
  | .map_filter, [f, m] => do
    let mm ← mapOf m
    let ds ← mm.toList.mapM fun (k, v) => do return (k, ← boolOf (← apply f [k.toVal, v]))
    let keep : Std.HashMap Key Bool := Std.HashMap.ofList ds
    return .map (mm.filter fun k _ => keep.getD k false)
  | .map_all, [m, p] => do
    let mm ← mapOf m
    let ds ← mm.toList.mapM fun (k, v) => do boolOf (← apply p [k.toVal, v])
    return .bool (ds.all id)
  | .map_any, [m, p] => do
    let mm ← mapOf m
    let ds ← mm.toList.mapM fun (k, v) => do boolOf (← apply p [k.toVal, v])
    return .bool (ds.any id)
  -- sets
  | .set_of_list, [xs] => do
    let mut acc : Std.HashMap.Raw Key Val := {}
    for x in ← listOf xs do
      acc := insertNorm acc (← keyOf x) Val.unit
    return .map acc
  | .set_insert_many, [s, xs] => do
    let mut acc ← mapOf s
    for x in ← listOf xs do
      acc := insertNorm acc (← keyOf x) Val.unit
    return .map acc
  | .set_eq, [s, t] => do
    let a ← mapOf s
    let b ← mapOf t
    match (a.keys ++ b.keys).find? keySample? with
    | some tmpl =>
      let conv (mm : Std.HashMap.Raw Key Val) : Std.HashMap.Raw Key Val :=
        Std.HashMap.Raw.ofList (mm.toList.map fun (k, v) => (convertKeyLike tmpl k, v))
      let a' := conv a
      let b' := conv b
      return .bool (a'.size == b'.size && a'.toList.all fun (k, _) => b'.contains k)
    | none =>
      return .bool (a.size == b.size && a.toList.all fun (k, _) => b.contains k)
  | .set_filter, [p, s] => do
    let mm ← mapOf s
    let ds ← mm.toList.mapM fun (k, _) => do return (k, ← boolOf (← apply p [k.toVal]))
    let keep : Std.HashMap Key Bool := Std.HashMap.ofList ds
    return .map (mm.filter fun k _ => keep.getD k false)
  | .set_all, [s, p] => do
    let mm ← mapOf s
    let ds ← mm.toList.mapM fun (k, _) => do boolOf (← apply p [k.toVal])
    return .bool (ds.all id)
  | .set_any, [s, p] => do
    let mm ← mapOf s
    let ds ← mm.toList.mapM fun (k, _) => do boolOf (← apply p [k.toVal])
    return .bool (ds.any id)
  -- Ordered maps and sets (`Std.TreeMap`, `Std.TreeSet` = a map to `Unit`)
  -- The constructors take the key kind first (`"nat"`, `"string"`, … from
  -- `Ty.orderedKind?`, `Leanto/Lower/Expr.lean`, `lowerOrderedPrim`); the
  -- comparator is dropped, since the map orders keys by their type's builtin
  -- `compare` (`Leanto/Lower/Basic.lean`, `orderedKeyError?`: no other is
  -- translated). Keys are checked against the kind.
  | .tmap .empty, [_] => return (← pure <| Val.tmap <| ((∅ : Std.TreeMap.Raw Key Val Key.cmp)))
  | .tmap .insert, [m, k, v] => do pure <| Val.tmap <| ((← tmapOf m).insert (← orderedKeyOf k) v)
  | .tmap .erase, [m, k] => do pure <| Val.tmap <| ((← tmapOf m).erase (← orderedKeyOf k))
  | .tmap .get, [m, k] => return .opt ((← tmapOf m).get? (← orderedKeyOf k))
  | .tmap .get_d, [m, k, d] => return ((← tmapOf m).getD (← orderedKeyOf k) d)
  | .tmap .contains, [m, k] => return .bool ((← tmapOf m).contains (← orderedKeyOf k))
  | .tmap .size, [m] => return .nat (← tmapOf m).size
  | .tmap .is_empty, [m] => return .bool (← tmapOf m).isEmpty
  | .tmap .to_list, [m] => return .list ((← tmapOf m).toList.map fun (k, v) => .prod k.toVal v)
  | .tmap .keys, [m] => return .list ((← tmapOf m).keys.map Key.toVal)
  | .tmap .values, [m] => return .list (← tmapOf m).values
  | .tmap .min_key, [m] => return .opt ((← tmapOf m).minKey?.map Key.toVal)
  | .tmap .max_key, [m] => return .opt ((← tmapOf m).maxKey?.map Key.toVal)
  | .tmap .of_list, [kind, xs] => do
    let ps ← (← listOf xs).mapM fun x => match x with
      | .prod k v => do pure ((← orderedKeyOfKind kind k), v)
      | v => failWith s!"TreeMap.ofList of {v.describe}"
    return (← pure <| Val.tmap <| (Std.TreeMap.Raw.ofList ps Key.cmp))
  | .tmap .foldl, [f, init, m] => do
    (← tmapOf m).toList.foldlM (fun acc (k, v) => apply f [acc, k.toVal, v]) init
  | .tmap .set_foldl, [f, init, s] => do
    (← tmapOf s).toList.foldlM (fun acc (k, _) => apply f [acc, k.toVal]) init
  | .tmap .filter, [p, m] => do
    let t ← tmapOf m
    let ds ← t.toList.mapM fun (k, v) => do return (k, ← boolOf (← apply p [k.toVal, v]))
    let keep : Std.HashMap Key Bool := Std.HashMap.ofList ds
    pure <| Val.tmap <| (t.filter fun k _ => keep.getD k false)
  | .tmap .set_filter, [p, s] => do
    let t ← tmapOf s
    let ds ← t.toList.mapM fun (k, _) => do return (k, ← boolOf (← apply p [k.toVal]))
    let keep : Std.HashMap Key Bool := Std.HashMap.ofList ds
    pure <| Val.tmap <| (t.filter fun k _ => keep.getD k false)
  | .tmap .any, [m, p] => do
    let ds ← (← tmapOf m).toList.mapM fun (k, v) => do boolOf (← apply p [k.toVal, v])
    return .bool (ds.any id)
  | .tmap .all, [m, p] => do
    let ds ← (← tmapOf m).toList.mapM fun (k, v) => do boolOf (← apply p [k.toVal, v])
    return .bool (ds.all id)
  | .tmap .set_any, [s, p] => do
    let ds ← (← tmapOf s).toList.mapM fun (k, _) => do boolOf (← apply p [k.toVal])
    return .bool (ds.any id)
  | .tmap .set_all, [s, p] => do
    let ds ← (← tmapOf s).toList.mapM fun (k, _) => do boolOf (← apply p [k.toVal])
    return .bool (ds.all id)
  | .tmap .set_of_list, [kind, xs] => do
    let ks ← (← listOf xs).mapM (orderedKeyOfKind kind)
    return (← pure <| Val.tmap <| (Std.TreeMap.Raw.ofList (ks.map fun k => (k, Val.unit)) Key.cmp))
  -- Fixed-width integers: `UIntN` and `IntN` in Lean's own operations
  | .uint bits op, args => uintPrim bits op (literalsAs (fun n => .uint bits (n % 2 ^ bits)) (fun i => .uint bits (Int.toNat (i % 2 ^ bits))) op args)
  | .sint bits op, args => sintPrim bits op (literalsAsSint bits op args)
  | _, _ =>
    refuse s!"{p.name}" s!"not evaluated yet, or its arguments are not of the types it takes ({args.length} given)"
where
  /-- A numeral operand of a fixed-width primitive is a literal of its width
  (the lowering writes `uint32_sub (lit 65) (lit 97)`), as Lean's `OfNat` gives it:
  the number mod `2^bits`. `of_nat` takes a `Nat`, so it keeps its argument. -/
  literalsAs (ofNat : Nat → Val) (ofInt : Int → Val) (op : String) (args : List Val) : List Val :=
    if op == "of_nat" then args
    else args.map fun v => match v with
      | .nat n => ofNat n
      | .int i => ofInt i
      | v => v
  literalsAsSint (bits : Nat) (op : String) (args : List Val) : List Val :=
    let wrapN (n : Nat) : Val := .sint bits ((sops bits).map (·.ofInt (Int.ofNat n)) |>.getD 0)
    let wrapI (i : Int) : Val := .sint bits ((sops bits).map (·.ofInt i) |>.getD 0)
    match op with
    | "of_nat" | "of_int" | "of_bool" | "of_uint" => args
    | "pow" => match args with
      | [a, n] => [(match a with | .nat k => wrapN k | .int i => wrapI i | v => v), n]
      | _ => args
    | _ => args.map fun v => match v with
      | .nat n => wrapN n
      | .int i => wrapI i
      | v => v
  uintPrim (bits : Nat) (op : String) (args : List Val) : EvalM Val := do
    let some o := uops bits | refuse s!"uint{bits}_{op}" "no such width"
    match op, args with
    | "add", [a, b] => return .uint bits (o.add (← uintOf a).2 (← uintOf b).2)
    | "sub", [a, b] => return .uint bits (o.sub (← uintOf a).2 (← uintOf b).2)
    | "mul", [a, b] => return .uint bits (o.mul (← uintOf a).2 (← uintOf b).2)
    | "div", [a, b] => return .uint bits (o.div (← uintOf a).2 (← uintOf b).2)
    | "mod", [a, b] => return .uint bits (o.mod (← uintOf a).2 (← uintOf b).2)
    | "and", [a, b] => return .uint bits (o.land (← uintOf a).2 (← uintOf b).2)
    | "or", [a, b] => return .uint bits (o.lor (← uintOf a).2 (← uintOf b).2)
    | "xor", [a, b] => return .uint bits (o.xor (← uintOf a).2 (← uintOf b).2)
    | "shl", [a, b] => return .uint bits (o.shl (← uintOf a).2 (← uintOf b).2)
    | "shr", [a, b] => return .uint bits (o.shr (← uintOf a).2 (← uintOf b).2)
    | "not", [a] => return .uint bits (o.cpl (← uintOf a).2)
    | "eq", [a, b] => return .bool (decide ((← uintOf a).2 = (← uintOf b).2))
    | "lt", [a, b] => return .bool (o.lt (← uintOf a).2 (← uintOf b).2)
    | "le", [a, b] => return .bool (o.le (← uintOf a).2 (← uintOf b).2)
    | "to_nat", [a] => return .nat (← uintOf a).2
    | "of_nat", [a] => uintOfNat bits (← natOf a)
    | "to_sint8", [a] => sintBitcast bits 8 (← uintOf a).2
    | "to_sint16", [a] => sintBitcast bits 16 (← uintOf a).2
    | "to_sint32", [a] => sintBitcast bits 32 (← uintOf a).2
    | "to_sint64", [a] => sintBitcast bits 64 (← uintOf a).2
    | _, _ => refuse s!"uint{bits}_{op}" "not evaluated yet, or its arguments are not of the types it takes"
  /-- The same bits read as a signed value of the same width (`UInt8.toInt8`
  and its siblings; Lean has them only at one width). -/
  sintBitcast (from_ to_ n : Nat) : EvalM Val :=
    if from_ != to_ then refuse s!"uint{from_} to sint{to_}" "Lean has the conversion only at the same width"
    else match wrapSigned to_ (Int.ofNat n) with
      | some i => pure (.sint to_ i)
      | none => refuse s!"sint{to_}" "no such width"
  sintPrim (bits : Nat) (op : String) (args : List Val) : EvalM Val := do
    let some o := sops bits | refuse s!"sint{bits}_{op}" "no such width"
    match op, args with
    | "add", [a, b] => return .sint bits (o.add (← sintOf a).2 (← sintOf b).2)
    | "sub", [a, b] => return .sint bits (o.sub (← sintOf a).2 (← sintOf b).2)
    | "mul", [a, b] => return .sint bits (o.mul (← sintOf a).2 (← sintOf b).2)
    | "div", [a, b] => return .sint bits (o.div (← sintOf a).2 (← sintOf b).2)
    | "mod", [a, b] => return .sint bits (o.mod (← sintOf a).2 (← sintOf b).2)
    | "and", [a, b] => return .sint bits (o.land (← sintOf a).2 (← sintOf b).2)
    | "or", [a, b] => return .sint bits (o.lor (← sintOf a).2 (← sintOf b).2)
    | "xor", [a, b] => return .sint bits (o.xor (← sintOf a).2 (← sintOf b).2)
    | "shl", [a, b] => return .sint bits (o.shl (← sintOf a).2 (← sintOf b).2)
    | "shr", [a, b] => return .sint bits (o.shr (← sintOf a).2 (← sintOf b).2)
    | "neg", [a] => return .sint bits (o.neg (← sintOf a).2)
    | "abs", [a] => return .sint bits (o.abs (← sintOf a).2)
    | "not", [a] => return .sint bits (o.cpl (← sintOf a).2)
    | "pow", [a, n] => return .sint bits (o.pow (← sintOf a).2 (← natOf n))
    | "eq", [a, b] => return .bool (decide ((← sintOf a).2 = (← sintOf b).2))
    | "lt", [a, b] => return .bool (o.lt (← sintOf a).2 (← sintOf b).2)
    | "le", [a, b] => return .bool (o.le (← sintOf a).2 (← sintOf b).2)
    | "to_int", [a] => return .int (← sintOf a).2
    | "to_nat", [a] => return .nat (o.toNatClamp (← sintOf a).2)
    | "of_nat", [a] => return .sint bits (o.ofInt (Int.ofNat (← natOf a)))
    | "of_int", [a] => return .sint bits (o.ofInt (← intOf a))
    | "of_bool", [a] => return .sint bits (if (← boolOf a) then 1 else 0)
    | "of_uint", [a] => return .sint bits (o.ofInt (Int.ofNat (← uintOf a).2))
    | "to_uint", [a] => uintOfNat bits (o.toUIntNat (← sintOf a).2)
    | "to_sint8", [a] => sintTo bits 8 (← sintOf a).2
    | "to_sint16", [a] => sintTo bits 16 (← sintOf a).2
    | "to_sint32", [a] => sintTo bits 32 (← sintOf a).2
    | "to_sint64", [a] => sintTo bits 64 (← sintOf a).2
    | _, _ => refuse s!"sint{bits}_{op}" "not evaluated yet, or its arguments are not of the types it takes"
  /-- A conversion between signed widths: the value wrapped to the target
  width (`Int16.ofInt` of the value, which is what `Int8.toInt16` is). -/
  sintTo (_from to_ : Nat) (i : Int) : EvalM Val := do
    match wrapSigned to_ i with
    | some j => pure (.sint to_ j)
    | none => refuse s!"sint{to_}" "no such width"


/-! ## Arity -/

/-- Whether `e` is `evalPrimArms`' "no such arm" refusal. -/
def isNoMeaningFault (e : Fault) : Bool :=
  e.kind == .refused &&
    (e.msg.splitOn "not evaluated yet, or its arguments are not of the types it takes").length > 1

/-- Whether `p` has an arm for `k` arguments: run its arms on `k` placeholders
(in a saved state, discarded) and see whether they matched -- anything but
the "no such arm" refusal means an arm ran. -/
def probeArity (apply : Val → List Val → EvalM Val) (p : Prim) (k : Nat) : EvalM Bool := do
  let saved ← get
  let mut matched := false
  try
    _ ← evalPrimArms apply p (List.replicate k .undef)
    matched := true
  catch e =>
    matched := !isNoMeaningFault e
  set saved
  return matched

/-- The value of primitive `p` on `args`.

A wrong-arity call of a primitive the evaluator does mean is a `failed`
fault, not a refusal: the lowering emits each op at its arity, so a call at
another arity is an IR bug, which the `ir` lane must report, not a construct
without a faithful meaning. An op with no arm at any arity (or at this one,
on arguments of the wrong kind) keeps the refusal. -/
def evalPrim (apply : Val → List Val → EvalM Val) (p : Prim) (args : List Val) : EvalM Val := do
  try
    evalPrimArms apply p args
  catch e =>
    if !isNoMeaningFault e then
      throw e
    else
      let mut found : Option Nat := none
      for k in [0, 1, 2, 3, 4, 5, 6] do
        if found.isNone && (← probeArity apply p k) then
          found := some k
      match found with
      | some k =>
        if k == args.length then
          throw e
        else
          failWith s!"{p.name} takes {k} arguments, given {args.length}"
      | none => throw e

end Leanto.IR.Eval
