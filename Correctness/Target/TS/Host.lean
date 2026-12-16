import Leanto.Backend.TSAst

/-!
# The host's meaning of the primitives written as `opq` nodes (proofs-0.8, link 3)

An `opq op args form` node (`Leanto/Backend/TSAst.lean`) is an IR primitive the
translator writes as the TypeScript `form`. Its meaning in the tree evaluator is `hostOf op`
on the values of `args`: one executable function per primitive, each a statement of what
the written TypeScript computes in terms of the values `Rep` relates to the IR's. Each is
a **model** (`-- model:`): `tests/target-ts` runs the tree evaluator and node on drawn
arguments and compares (`conform.mjs`), and `Sim.lean`'s `HostGood op` is the statement
that the model represents the IR primitive: proved for some primitives, and for the others
a hypothesis of the theorem that uses them (named by the primitive).
-/

namespace Correctness.Target.TS

open Leanto.IR

/-- A value of the host. -/
inductive TVal where
  | big (i : Int)
  | num (n : Nat)
  | bool (b : Bool)
  | str (s : String)
  | undef
  | null
  | arr (xs : List TVal)
  | obj (tag : Option String) (fs : List (String × TVal))
  deriving Inhabited

/-- The primitives the translator writes as `opq` nodes. -/
def opqOps : List Prim :=
  [.nat_repr, .int_repr, .panic_unless, .string_length, .char_to_nat, .char_of_nat, .int_neg,
   .string_utf8_size, .string_get, .string_is_valid, .string_prev, .string_extract,
   .string_push, .string_singleton, .string_to_list, .string_of_list, .char_lt, .char_le,
   .nat_max, .nat_min, .string_lt, .string_contains, .string_split_on, .list_reverse,
   .list_head_d, .list_replicate, .list_range, .string_intercalate, .list_cons, .array_push,
   .list_append, .array_set, .array_get_d, .option_none, .option_get_d, .option_some,
   .option_is_some, .option_is_none, .list_length, .array_size, .list_is_empty,
   .array_to_list]

/-- How many operands each primitive of `opqOps` takes. -/
def opArity : Prim → Nat
  | .nat_repr | .int_repr | .string_length | .char_to_nat | .char_of_nat | .int_neg
  | .string_utf8_size | .string_singleton | .string_to_list | .string_of_list
  | .list_reverse | .list_range | .option_some | .option_is_some | .option_is_none
  | .list_length | .array_size | .list_is_empty | .array_to_list => 1
  | .panic_unless | .string_extract | .array_set | .array_get_d => 3
  | .string_get | .string_is_valid | .string_prev | .string_push | .char_lt | .char_le
  | .nat_max | .nat_min | .string_lt | .string_contains | .string_split_on | .list_head_d
  | .list_replicate | .string_intercalate | .list_cons | .array_push | .list_append
  | .option_get_d => 2
  | _ => 0

/-- `op` is one of `opqOps` (by the derived `==` of `Prim`, so it computes). -/
def OpqOp (op : Prim) : Prop := opqOps.any (· == op) = true

instance (op : Prim) : Decidable (OpqOp op) := inferInstanceAs (Decidable (_ = true))

/-- -- model: a chain of cons cells (runtime.ts, `List`): `{ tag: "nil" }`, or
`{ tag: "cons", head, tail }` before the chain of the rest (an object whose properties are
those, ECMA-262 object literals). -/
def chainOf : List TVal → TVal
  | [] => .obj (some "nil") []
  | h :: t => .obj (some "cons") [("head", h), ("tail", chainOf t)]

/-- The elements of a chain of cons cells. -/
def unchain : TVal → Option (List TVal)
  | .obj (some "nil") [] => some []
  | .obj (some "cons") [("head", h), ("tail", t)] => (unchain t).map (h :: ·)
  | _ => none

/-- -- model: the elements of a sequence and whether it is a JavaScript array
(`Array.isArray`, ECMA-262): the runtime's sequence functions dispatch on it, as the IR's
`seqOf` does on a list and an array. -/
def seqT : TVal → Option (List TVal × Bool)
  | .arr xs => some (xs, true)
  | t => (unchain t).map (·, false)

/-- A sequence of the kind `arr` says, with the elements `xs` (the runtime's `sameKind`). -/
def seqValT (arr : Bool) (xs : List TVal) : TVal := if arr then .arr xs else chainOf xs

def strOfT : TVal → Option String
  | .str s => some s
  | _ => none

def strsOfT : List TVal → Option (List String)
  | [] => some []
  | .str s :: rest => (strsOfT rest).map (s :: ·)
  | _ => none

-- model: what the TypeScript the translator writes for each primitive computes (ECMAScript:
-- `String(n)` of a `bigint`, string `+`, `s.join(sep)`, `[...xs].reverse()`; the runtime
-- functions are `runtime/ts/runtime.ts`'s, which `Correctness/Runtime/TS*.lean` proves
-- equal to Lean's: the strings are Lean strings, read as JS strings by their code points).
def hostOf : Prim → List TVal → Option TVal
  | .nat_repr, [.big n] => some (.str (toString n))
  | .int_repr, [.big n] => some (.str (toString n))
  | .panic_unless, [_, _, v] => some v
  | .string_length, [.str s] => some (.big s.length)
  | .char_to_nat, [.str s] => match s.toList with
    | c :: _ => some (.big c.toNat)
    | [] => none
  | .char_of_nat, [.big n] => some (.str (String.singleton (Char.ofNat n.toNat)))
  | .int_neg, [.big a] => some (.big (-a))
  | .string_utf8_size, [.str s] => some (.big s.utf8ByteSize)
  | .string_get, [.str s, .big p] =>
    some (.str (String.singleton (String.Pos.Raw.get s ⟨p.toNat⟩)))
  | .string_is_valid, [.str s, .big p] => some (.bool (String.Pos.Raw.isValid s ⟨p.toNat⟩))
  | .string_prev, [.str s, .big p] => some (.big (String.Pos.Raw.prev s ⟨p.toNat⟩).byteIdx)
  | .string_extract, [.str s, .big b, .big e] =>
    some (.str (String.Pos.Raw.extract s ⟨b.toNat⟩ ⟨e.toNat⟩))
  | .string_push, [.str s, .str c] => some (.str (s ++ c))
  | .string_singleton, [.str c] => some (.str c)
  | .string_to_list, [.str s] => some (chainOf (s.toList.map fun c => .str (String.singleton c)))
  | .string_of_list, [x] => (seqT x).bind fun (xs, _) => (strsOfT xs).map fun ss => .str (String.join ss)
  | .char_lt, [.str a, .str b] => match a.toList, b.toList with
    | x :: _, y :: _ => some (.bool (decide (x < y)))
    | _, _ => none
  | .char_le, [.str a, .str b] => match a.toList, b.toList with
    | x :: _, y :: _ => some (.bool (decide (x ≤ y)))
    | _, _ => none
  | .nat_max, [.big a, .big b] => some (.big (max a b))
  | .nat_min, [.big a, .big b] => some (.big (min a b))
  | .string_lt, [.str a, .str b] => some (.bool (decide (a < b)))
  | .string_contains, [.str s, .str p] => some (.bool (String.contains s p))
  | .string_split_on, [.str s, .str sep] => some (chainOf ((String.splitOn s sep).map .str))
  -- the sequence functions dispatch on an array and a chain (`seqT`) and give a sequence of
  -- the same kind (runtime.ts `cons`, `listReverse`, `listAppend`, `seqPush`, `seqSet`, ...)
  | .list_reverse, [x] => (seqT x).map fun (xs, b) => seqValT b xs.reverse
  | .list_head_d, [x, d] => (seqT x).map fun (xs, _) => xs.headD d
  | .list_cons, [h, t] => (seqT t).map fun (xs, b) => seqValT b (h :: xs)
  | .array_push, [x, v] => (seqT x).map fun (xs, _) => .arr (xs ++ [v])
  | .list_append, [x, y] => (seqT x).bind fun (xs, b1) => (seqT y).map fun (ys, b2) =>
    seqValT (b1 && b2) (xs ++ ys)
  | .array_set, [x, .big i, v] => (seqT x).map fun (xs, _) => .arr (xs.set i.toNat v)
  | .array_to_list, [x] => (seqT x).map fun (xs, b) => seqValT (!b) xs
  | .array_get_d, [x, .big i, d] => (seqT x).map fun (xs, _) => xs[i.toNat]?.getD d
  | .list_length, [x] | .array_size, [x] => (seqT x).map fun (xs, _) => .big xs.length
  | .list_is_empty, [x] => (seqT x).map fun (xs, _) => .bool xs.isEmpty
  | .list_replicate, [.big n, a] => some (chainOf (List.replicate n.toNat a))
  | .list_range, [.big n] => some (chainOf ((List.range n.toNat).map fun (i : Nat) => .big (i : Int)))
  | .string_intercalate, [.str sep, x] =>
    (seqT x).bind fun (xs, _) => (strsOfT xs).map fun ss => .str (sep.intercalate ss)
  -- options (runtime.ts `none`, `some`, `optionGetD`; `o.tag === "some"`)
  | .option_none, [] => some (.obj (some "none") [])
  | .option_some, [v] => some (.obj (some "some") [("val", v)])
  | .option_get_d, [.obj (some "none") [], d] => some d
  | .option_get_d, [.obj (some "some") [("val", v)], _] => some v
  | .option_is_some, [.obj (some "none") []] => some (.bool false)
  | .option_is_some, [.obj (some "some") [("val", _)]] => some (.bool true)
  | .option_is_none, [.obj (some "none") []] => some (.bool true)
  | .option_is_none, [.obj (some "some") [("val", _)]] => some (.bool false)
  | _, _ => none

end Correctness.Target.TS
