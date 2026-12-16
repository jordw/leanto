import Leanto.IR
import Std.Data.HashMap
import Std.Data.TreeMap

open Lean (Name)

/-!
# Values of the Core IR evaluator

`proposals/ir-eval.md`: the run-time values an evaluation of the Core IR
computes with, the faults it can end in, and the monad it runs in. The
evaluator (`Leanto/IR/Eval.lean`) and the meaning of each primitive
(`Leanto/IR/EvalPrim.lean`) are built on these.

A `Val` is untyped: each constructor is one of the Lean values the IR's `Ty`
names (`Ty.nat` is `nat`, `Ty.uint 8` is `uint 8 n` with `n < 256`, and so
on), so an operation can compute with Lean's own function for that type.
Fixed-width values are kept canonical, so equality is structural.
-/

namespace Leanto.IR.Eval

open Leanto.IR

/-- A key of a native map: a value of one of the builtin types Lean compares
by value (`Leanto.Lower.isValueKey`), or a pair of keys. Separate from `Val`
so that `Std.HashMap Key _` (whose instances are on keys) does not depend on
the type it is inside. -/
inductive Key where
  | nat (n : Nat)
  | int (i : Int)
  | uint (bits n : Nat)
  | sint (bits : Nat) (i : Int)
  | bool (b : Bool)
  | str (s : String)
  | char (c : Char)
  | prod (a b : Key)
  /-- A structure or an inductive's constructor (`ctor`), with its index in
  the type's declaration and its fields in declared order: Lean's derived
  `Hashable` and `BEq` on it (`Key.hash`). -/
  | obj (ty : Name) (ctor : String) (idx : Nat) (fields : List (String × Key))

mutual
/-- Equality of keys, as `deriving BEq` would give it: the same constructor and
`==` on each field, in order. Written out because the derived one is a
`partial` function for a nested inductive (opaque to proofs), and link 1's
map correspondence needs `==` on keys as a fact (Correctness/Transcription/
MapRelabel.lean, `KeyMap`). Structural, mutual over the field list. -/
def Key.beq : Key → Key → Bool
  | .nat a, .nat b => a == b
  | .int a, .int b => a == b
  | .uint b1 a, .uint b2 b => b1 == b2 && a == b
  | .sint b1 a, .sint b2 b => b1 == b2 && a == b
  | .bool a, .bool b => a == b
  | .str a, .str b => a == b
  | .char a, .char b => a == b
  | .prod a1 b1, .prod a2 b2 => Key.beq a1 a2 && Key.beq b1 b2
  | .obj t1 c1 i1 f1, .obj t2 c2 i2 f2 => t1 == t2 && c1 == c2 && i1 == i2 && Key.beqFields f1 f2
  | _, _ => false

/-- `Key.beq` over two field lists (`List`'s `==` on pairs, in order). -/
def Key.beqFields : List (String × Key) → List (String × Key) → Bool
  | [], [] => true
  | (n1, k1) :: r1, (n2, k2) :: r2 => n1 == n2 && Key.beq k1 k2 && Key.beqFields r1 r2
  | _, _ => false
end

instance : BEq Key := ⟨Key.beq⟩

mutual
theorem Key.beq_refl : (k : Key) → Key.beq k k = true
  | .nat _ | .int _ | .bool _ | .str _ | .char _ => by simp [Key.beq]
  | .uint _ _ | .sint _ _ => by simp [Key.beq]
  | .prod a b => by simp [Key.beq, Key.beq_refl a, Key.beq_refl b]
  | .obj _ _ _ fs => by simp [Key.beq, Key.beqFields_refl fs]

theorem Key.beqFields_refl : (fs : List (String × Key)) → Key.beqFields fs fs = true
  | [] => rfl
  | (_, k) :: r => by simp [Key.beqFields, Key.beq_refl k, Key.beqFields_refl r]
end

mutual
theorem Key.eq_of_beq : (a b : Key) → Key.beq a b = true → a = b
  | .nat _, .nat _, h | .int _, .int _, h | .bool _, .bool _, h | .str _, .str _, h
  | .char _, .char _, h => by simp_all [Key.beq]
  | .uint _ _, .uint _ _, h | .sint _ _, .sint _ _, h => by simp_all [Key.beq]
  | .prod a1 b1, .prod a2 b2, h => by
    simp only [Key.beq, Bool.and_eq_true] at h
    rw [Key.eq_of_beq a1 a2 h.1, Key.eq_of_beq b1 b2 h.2]
  | .obj _ _ _ f1, .obj _ _ _ f2, h => by
    simp only [Key.beq, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hf⟩ := h
    rw [Key.eq_of_beqFields f1 f2 hf]
  | .nat _, .int _, h | .nat _, .uint _ _, h | .nat _, .sint _ _, h | .nat _, .bool _, h
  | .nat _, .str _, h | .nat _, .char _, h | .nat _, .prod _ _, h | .nat _, .obj _ _ _ _, h
  | .int _, .nat _, h | .int _, .uint _ _, h | .int _, .sint _ _, h | .int _, .bool _, h
  | .int _, .str _, h | .int _, .char _, h | .int _, .prod _ _, h | .int _, .obj _ _ _ _, h
  | .uint _ _, .nat _, h | .uint _ _, .int _, h | .uint _ _, .sint _ _, h | .uint _ _, .bool _, h
  | .uint _ _, .str _, h | .uint _ _, .char _, h | .uint _ _, .prod _ _, h | .uint _ _, .obj _ _ _ _, h
  | .sint _ _, .nat _, h | .sint _ _, .int _, h | .sint _ _, .uint _ _, h | .sint _ _, .bool _, h
  | .sint _ _, .str _, h | .sint _ _, .char _, h | .sint _ _, .prod _ _, h | .sint _ _, .obj _ _ _ _, h
  | .bool _, .nat _, h | .bool _, .int _, h | .bool _, .uint _ _, h | .bool _, .sint _ _, h
  | .bool _, .str _, h | .bool _, .char _, h | .bool _, .prod _ _, h | .bool _, .obj _ _ _ _, h
  | .str _, .nat _, h | .str _, .int _, h | .str _, .uint _ _, h | .str _, .sint _ _, h
  | .str _, .bool _, h | .str _, .char _, h | .str _, .prod _ _, h | .str _, .obj _ _ _ _, h
  | .char _, .nat _, h | .char _, .int _, h | .char _, .uint _ _, h | .char _, .sint _ _, h
  | .char _, .bool _, h | .char _, .str _, h | .char _, .prod _ _, h | .char _, .obj _ _ _ _, h
  | .prod _ _, .nat _, h | .prod _ _, .int _, h | .prod _ _, .uint _ _, h | .prod _ _, .sint _ _, h
  | .prod _ _, .bool _, h | .prod _ _, .str _, h | .prod _ _, .char _, h | .prod _ _, .obj _ _ _ _, h
  | .obj _ _ _ _, .nat _, h | .obj _ _ _ _, .int _, h | .obj _ _ _ _, .uint _ _, h
  | .obj _ _ _ _, .sint _ _, h | .obj _ _ _ _, .bool _, h | .obj _ _ _ _, .str _, h
  | .obj _ _ _ _, .char _, h | .obj _ _ _ _, .prod _ _, h => by simp [Key.beq] at h

theorem Key.eq_of_beqFields : (f1 f2 : List (String × Key)) → Key.beqFields f1 f2 = true → f1 = f2
  | [], [], _ => rfl
  | (n1, k1) :: r1, (n2, k2) :: r2, h => by
    simp only [Key.beqFields, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, hk⟩, hr⟩ := h
    rw [Key.eq_of_beq k1 k2 hk, Key.eq_of_beqFields r1 r2 hr]
  | [], _ :: _, h | _ :: _, [], h => by simp [Key.beqFields] at h
end

/-- `==` on keys is equality (so `EquivBEq Key`, which `Std.HashMap.Raw`'s
`alter`/`modify` ask for, follows). -/
instance : LawfulBEq Key where
  rfl := Key.beq_refl _
  eq_of_beq := Key.eq_of_beq _ _

mutual
/-- Lean's `hash` for a key. A derived `Hashable` (`Lean/Elab/Deriving/Hashable.lean`)
is the constructor index as a `UInt64`, mixed with the hash of each field in
order. Structural (mutual with `Key.hashFields`). -/
def Key.hash : Key → UInt64
  | .nat n => Hashable.hash n
  | .int i => Hashable.hash i
  | .uint 8 n => Hashable.hash (UInt8.ofNat n)
  | .uint 16 n => Hashable.hash (UInt16.ofNat n)
  | .uint 32 n => Hashable.hash (UInt32.ofNat n)
  | .uint _ n => Hashable.hash (UInt64.ofNat n)
  | .sint 8 i => Hashable.hash (Int8.ofInt i)
  | .sint 16 i => Hashable.hash (Int16.ofInt i)
  | .sint 32 i => Hashable.hash (Int32.ofInt i)
  | .sint _ i => Hashable.hash (Int64.ofInt i)
  | .bool b => Hashable.hash b
  | .str s => Hashable.hash s
  | .char c => Hashable.hash c
  | .prod a b => mixHash a.hash b.hash
  | .obj _ _ idx fs => Key.hashFields (UInt64.ofNat idx) fs

/-- The fold of `Key.hash` over a structure's fields, in declared order (the
`foldl` a derived `Hashable` performs): each field's hash mixed into the
running one. Structural on the field list. -/
def Key.hashFields : UInt64 → List (String × Key) → UInt64
  | h, [] => h
  | h, (_, k) :: rest => Key.hashFields (mixHash h k.hash) rest
end

instance : Hashable Key := ⟨Key.hash⟩

/-- The order of keys of one type, as `Std.TreeMap` orders them: the builtin
`compare` of the scalar (`Ty.orderedKind?` admits those). Keys of one map
have one constructor, so the other cases do not arise. -/
def Key.cmp : Key → Key → Ordering
  | .nat a, .nat b => compare a b
  | .int a, .int b => compare a b
  | .uint _ a, .uint _ b => compare a b
  | .sint _ a, .sint _ b => compare a b
  | .bool a, .bool b => compare a.toNat b.toNat
  | .str a, .str b => compare a b
  | .char a, .char b => compare a b
  | _, _ => .eq

/-- A run-time value. -/
inductive Val where
  /-- `Nat`, and a `Fin n` or a `Nat53` (the bound is a proof, not a value). -/
  | nat (n : Nat)
  /-- `Int`, and an `Int53`. -/
  | int (i : Int)
  /-- `UInt8`/`UInt16`/`UInt32`/`UInt64` (`USize`), canonical: `n < 2^bits`. -/
  | uint (bits : Nat) (n : Nat)
  /-- `Int8`/`Int16`/`Int32`/`Int64` (`ISize`), canonical: `i` in range. -/
  | sint (bits : Nat) (i : Int)
  /-- `Float`, IEEE-754 binary64. -/
  | float (x : Float)
  | bool (b : Bool)
  | str (s : String)
  /-- `Char`, a Unicode scalar value. -/
  | char (c : Char)
  | unit
  | list (xs : List Val)
  | array (xs : Array Val)
  | opt (o : Option Val)
  | exc (e : Except Val Val)
  | prod (a b : Val)
  /-- A `Std.HashMap` (keys: `Key`), as the map itself: `Std.HashMap.Raw`, the
  map without its well-formedness proof (which an inductive may not contain).
  The evaluator builds every map with `Raw`'s operations from `∅`, so each is
  well formed, and `Raw`'s operations are then `Std.HashMap`'s (each unfolds to
  the same `Raw₀` function): the same entries in the same order. -/
  | map (m : Std.HashMap.Raw Key Val)
  /-- A `Std.TreeMap` (ordered by `Key.cmp`), as the map itself (`Raw`, the same
  reason as `map`). -/
  | tmap (m : Std.TreeMap.Raw Key Val Key.cmp)
  /-- A structure or an inductive's constructor: `ty` names the type, `ctor`
  the constructor (`""` for a structure), the fields by name. -/
  | rec_ (ty : Name) (ctor : String) (fields : List (String × Val))
  /-- A closure: the parameters, the body, and the environment it was made
  in (values are immutable, so a snapshot is the capture). -/
  | fn (params : List (String × Ty)) (ret : Ty) (body : List Stmt) (env : List (String × Val))
  /-- A `declare`d name before its first assignment. -/
  | undef

/-- A fault: `refused` is a construct or primitive the evaluator has no
faithful meaning for (the name and the reason are in `msg`); `failed` is
something the IR must never do (an `unreachable_`, a missing name, running
out of fuel). -/
inductive FaultKind where
  | refused
  | failed
  deriving BEq, Repr, Inhabited

structure Fault where
  kind : FaultKind
  msg : String
  /-- The functions the fault came through, innermost first. -/
  path : List String := []
  deriving Repr

/-- The layouts of a program's types: for a constructor `ty|ctor` (a structure
is `ty|*`), its index and its fields' names in declared order. -/
abbrev Layouts := Std.HashMap String (Nat × List String)

def layoutKey (ty : Name) (ctor : String) : String := ty.toString ++ "|" ++ ctor

/-- The functions of a program, by name. -/
structure Program where
  fns : Std.HashMap Name FnDecl
  /-- The syntax size of the program's bodies (`Leanto.IR.Eval.stmtsNodes`,
  summed over the functions), which bounds the syntactic depth of any of them:
  `Program.ofModules` sets it, and `depthBound` reads it. -/
  nodes : Nat := 0
  /-- The constructors and fields of the program's types (`Layouts`). -/
  layouts : Layouts := {}

/-- The evaluator's state: the fuel left (one unit per statement and per call). -/
structure EvalState where
  fuel : Nat

/-- The evaluator's monad: the program it reads, its state, and faults. -/
abbrev EvalM := ReaderT Program (StateT EvalState (Except Fault))

/-- A fault the evaluator refuses: a construct or primitive without a faithful meaning. -/
def refuse {α : Type} (what reason : String) : EvalM α :=
  throw { kind := .refused, msg := s!"{what}: {reason}" }

/-- A fault the IR must never reach. -/
def failWith {α : Type} (msg : String) : EvalM α :=
  throw { kind := .failed, msg }

/-- Spend one unit of fuel. -/
def tick : EvalM Unit := do
  let s ← get
  if s.fuel == 0 then failWith "fuel exhausted (a non-terminating evaluation, or a budget too small)"
  set { s with fuel := s.fuel - 1 }

/-! ## Keys of a native map

`Std.HashMap` keys are the value-key types of `Leanto.Lower.isValueKey`:
the builtin scalar types and pairs of them. Their hash is Lean's own `hash` of
the underlying type, and `mixHash` for a pair (`instHashableProd`), so a
map's `toList` order is Lean's order for the same inserts. -/


/-- The value of a key. -/
instance : Inhabited Val := ⟨.unit⟩

mutual
/-- Lean's `Key` as a value: structural (mutual over the field list). -/
def Key.toVal : Key → Val
  | .nat n => .nat n
  | .int i => .int i
  | .uint b n => .uint b n
  | .sint b i => .sint b i
  | .bool b => .bool b
  | .str s => .str s
  | .char c => .char c
  | .prod a b => .prod a.toVal b.toVal
  | .obj ty c _ fs => .rec_ ty c (Key.toValFields fs)

/-- `Key.toVal` over a structure's fields, in order. -/
def Key.toValFields : List (String × Key) → List (String × Val)
  | [] => []
  | (n, k) :: rest => (n, k.toVal) :: Key.toValFields rest
end

/-- A field found by `List.lookup` is strictly smaller than the field list: the
size measure that makes a recursion through a structure's fields terminate. -/
theorem lookup_sizeOf_lt {β : Type} [SizeOf β] : ∀ (fs : List (String × β)) (n : String) (w : β),
    fs.lookup n = some w → sizeOf w < sizeOf fs
  | [], _, _, h => by simp [List.lookup] at h
  | (m, v) :: rest, n, w, h => by
    simp only [List.lookup] at h
    split at h
    · cases h
      simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec]
      omega
    · have := lookup_sizeOf_lt rest n w h
      simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec]
      omega

/-- The key a value is, if it may be one (`Layouts` are needed for structures
and enums; the builtin scalars and pairs need none). Well-founded on the
value's size: a field is a strictly smaller value than its structure. -/
def Val.toKeyL (lay : Layouts) (v : Val) : Option Key :=
  match v with
  | .nat n => some (.nat n)
  | .int i => some (.int i)
  | .uint b n => some (.uint b n)
  | .sint b i => some (.sint b i)
  | .bool b => some (.bool b)
  | .str s => some (.str s)
  | .char c => some (.char c)
  | .prod a b => do pure (.prod (← Val.toKeyL lay a) (← Val.toKeyL lay b))
  | .rec_ ty c fs => do
    -- a structure has one constructor, whatever its name is in the IR (`mk`, or
    -- "" for a literal the checker builds): its key does not carry one
    let own := lay[layoutKey ty c]?
    let some (idx, names) := own.orElse (fun _ => lay[layoutKey ty "*"]?) | none
    let ks ← names.mapM fun n =>
      match _h : fs.lookup n with
      | none => none
      | some w => do pure (n, ← Val.toKeyL lay w)
    pure (.obj ty (if own.isSome then c else "") idx ks)
  | _ => none
termination_by sizeOf v
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have := lookup_sizeOf_lt _ _ _ ‹List.lookup _ _ = _›; omega)
    | omega

/-- The scalar or pair key a value is (`Val.toKeyL` with no structures). -/
def Val.toKey? (v : Val) : Option Key := v.toKeyL (∅ : Layouts)

/-- The Lean type a value is of, for messages. -/
def Val.describe : Val → String
  | .nat _ => "Nat" | .int _ => "Int" | .uint b _ => s!"UInt{b}" | .sint b _ => s!"Int{b}"
  | .float _ => "Float" | .bool _ => "Bool" | .str _ => "String" | .char _ => "Char"
  | .unit => "Unit" | .list _ => "List" | .array _ => "Array" | .opt _ => "Option"
  | .exc _ => "Except" | .prod _ _ => "Prod" | .map _ => "HashMap" | .tmap _ => "TreeMap"
  | .rec_ t _ _ => s!"{t}"
  | .fn .. => "a function" | .undef => "an unassigned variable"

end Leanto.IR.Eval
