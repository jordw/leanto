import Lean
import Leanto.IR
import Leanto.IR.Eval

/-!
# The denotation of the plain IR (proofs-0.8, link 1 without the hypothesis)

A shallow embedding of a subset of the plain IR into Lean: `denB G Γ body r` is
the Lean function a body denotes, written as `Leanto.Transcribe` prints it (an
`if` on a comparison is a `dite` on the proposition, a `match` on a list is
Lean's `match`, each primitive is the Lean function `Lower/Prims.lean` maps it
to). It is computable and total, and refuses (`none`) whatever it does not
cover.

What it is for. `gen --validate` prints `f_ir` from the plain IR and proves
`f = f_ir`; nothing in the printer is proved. Here the link is closed in two
halves:
* once for every program (Correctness/Transcription/): whenever the IR
  evaluator's call of `f` returns, it returns the encoding (`enc`) of what the
  denotation of `f`'s body returns (`transcription_faithful`);
* per function, by the kernel: `FnOk G dec s` says the denotation of `dec`'s
  body is the printed `f_ir` (`s.fn`). `gen --validate` states it for the IR
  value itself (`ToExpr`, below, so no IR printer is trusted) and proves it by
  unfolding `f_ir` once (`f_ir.eq_def`) and `rfl`: the denotation is written to
  be definitionally the printed term.

The subset (`STy`): `Nat`, `Int`, `Bool`, `String`, `Unit` and lists, options
and pairs of them; `let`, `return`, an `if`, a `match` on a list or an option,
variables, literals, calls of functions `G` gives a meaning to, and the
primitives of `denPrim`.
-/

namespace Leanto.Denote

open Leanto.IR
open Leanto.IR.Eval (Val)
open Leanto.IR.Eval (Env)
open Lean (Name)

/-- A fixed-width integer type (`USize` is not one: the IR does not tell it
from `UInt64`). -/
inductive FW where
  | u8 | u16 | u32 | u64 | i8 | i16 | i32 | i64
  deriving DecidableEq, Repr, Inhabited

/-- Its Lean type. -/
@[reducible] def FW.T : FW → Type
  | .u8 => UInt8 | .u16 => UInt16 | .u32 => UInt32 | .u64 => UInt64
  | .i8 => Int8 | .i16 => Int16 | .i32 => Int32 | .i64 => Int64

/-- A value, as the IR's: `uint bits n` (canonical), `sint bits i` (in range). -/
def FW.val : (k : FW) → k.T → Val
  | .u8, x => .uint 8 x.toNat | .u16, x => .uint 16 x.toNat
  | .u32, x => .uint 32 x.toNat | .u64, x => .uint 64 x.toNat
  | .i8, x => .sint 8 x.toInt | .i16, x => .sint 16 x.toInt
  | .i32, x => .sint 32 x.toInt | .i64, x => .sint 64 x.toInt

/-- The width an IR `uint bits` is. -/
def FW.ofU : Nat → Option FW
  | 8 => some .u8 | 16 => some .u16 | 32 => some .u32 | 64 => some .u64 | _ => none

/-- The width an IR `sint bits` is. -/
def FW.ofS : Nat → Option FW
  | 8 => some .i8 | 16 => some .i16 | 32 => some .i32 | 64 => some .i64 | _ => none

/-- The operations of a width the denotation covers, by the IR's names, as
the transcription prints them (Lower/Prims.lean's first Lean function of each). -/
structure FOps (α : Type) where
  /-- `add`, `sub`, …: `α → α → α` -/
  bin : List (String × (α → α → α))
  /-- `not`, `neg`, `abs` -/
  un : List (String × (α → α))
  eq : α → α → Bool
  lt : α → α → Bool
  le : α → α → Bool
  toNat : α → Nat
  ofNat : Nat → α
  /-- a signed width's `to_int`, `of_int` -/
  toInt : Option (α → Int)
  ofInt : Option (Int → α)

/-- The operations of an unsigned width. -/
def mkU {α : Type} (add sub mul div mod land lor xor shl shr : α → α → α) (cpl : α → α)
    (eq lt le : α → α → Bool) (toNat : α → Nat) (ofNat : Nat → α) : FOps α :=
  ⟨[("add", add), ("sub", sub), ("mul", mul), ("div", div), ("mod", mod), ("and", land),
    ("or", lor), ("xor", xor), ("shl", shl), ("shr", shr)], [("not", cpl)], eq, lt, le, toNat, ofNat,
    none, none⟩

/-- The operations of a signed width. -/
def mkS {α : Type} (add sub mul div mod land lor xor shl shr : α → α → α) (cpl neg abs : α → α)
    (eq lt le : α → α → Bool) (toNat : α → Nat) (ofNat : Nat → α) (toInt : α → Int) (ofInt : Int → α) :
    FOps α :=
  ⟨[("add", add), ("sub", sub), ("mul", mul), ("div", div), ("mod", mod), ("and", land),
    ("or", lor), ("xor", xor), ("shl", shl), ("shr", shr)], [("not", cpl), ("neg", neg), ("abs", abs)],
    eq, lt, le, toNat, ofNat, some toInt, some ofInt⟩

/-- The operations of each width. -/
def FW.ops : (k : FW) → FOps k.T
  | .u8 => mkU UInt8.add UInt8.sub UInt8.mul UInt8.div UInt8.mod UInt8.land UInt8.lor UInt8.xor
      UInt8.shiftLeft UInt8.shiftRight UInt8.complement (fun a b => decide (a = b)) (fun a b => decide (a < b))
      (fun a b => decide (a ≤ b)) UInt8.toNat UInt8.ofNat
  | .u16 => mkU UInt16.add UInt16.sub UInt16.mul UInt16.div UInt16.mod UInt16.land UInt16.lor UInt16.xor
      UInt16.shiftLeft UInt16.shiftRight UInt16.complement (fun a b => decide (a = b)) (fun a b => decide (a < b))
      (fun a b => decide (a ≤ b)) UInt16.toNat UInt16.ofNat
  | .u32 => mkU UInt32.add UInt32.sub UInt32.mul UInt32.div UInt32.mod UInt32.land UInt32.lor UInt32.xor
      UInt32.shiftLeft UInt32.shiftRight UInt32.complement (fun a b => decide (a = b)) (fun a b => decide (a < b))
      (fun a b => decide (a ≤ b)) UInt32.toNat UInt32.ofNat
  | .u64 => mkU UInt64.add UInt64.sub UInt64.mul UInt64.div UInt64.mod UInt64.land UInt64.lor UInt64.xor
      UInt64.shiftLeft UInt64.shiftRight UInt64.complement (fun a b => decide (a = b)) (fun a b => decide (a < b))
      (fun a b => decide (a ≤ b)) UInt64.toNat UInt64.ofNat
  | .i8 => mkS Int8.add Int8.sub Int8.mul Int8.div Int8.mod Int8.land Int8.lor Int8.xor
      Int8.shiftLeft Int8.shiftRight Int8.complement Int8.neg Int8.abs (fun a b => decide (a = b))
      (fun a b => decide (a < b)) (fun a b => decide (a ≤ b)) Int8.toNatClampNeg Int8.ofNat Int8.toInt Int8.ofInt
  | .i16 => mkS Int16.add Int16.sub Int16.mul Int16.div Int16.mod Int16.land Int16.lor Int16.xor
      Int16.shiftLeft Int16.shiftRight Int16.complement Int16.neg Int16.abs (fun a b => decide (a = b))
      (fun a b => decide (a < b)) (fun a b => decide (a ≤ b)) Int16.toNatClampNeg Int16.ofNat Int16.toInt Int16.ofInt
  | .i32 => mkS Int32.add Int32.sub Int32.mul Int32.div Int32.mod Int32.land Int32.lor Int32.xor
      Int32.shiftLeft Int32.shiftRight Int32.complement Int32.neg Int32.abs (fun a b => decide (a = b))
      (fun a b => decide (a < b)) (fun a b => decide (a ≤ b)) Int32.toNatClampNeg Int32.ofNat Int32.toInt Int32.ofInt
  | .i64 => mkS Int64.add Int64.sub Int64.mul Int64.div Int64.mod Int64.land Int64.lor Int64.xor
      Int64.shiftLeft Int64.shiftRight Int64.complement Int64.neg Int64.abs (fun a b => decide (a = b))
      (fun a b => decide (a < b)) (fun a b => decide (a ≤ b)) Int64.toNatClampNeg Int64.ofNat Int64.toInt Int64.ofInt

/-- The key types of a map the denotation covers: Lean's `BEq` and `Hashable` on
each are what the evaluator's `Key` does (`KTy.toKey`). -/
inductive KTy where
  | nat | int | string | bool | char
  | fixed (k : FW)
  | prod (a b : KTy)
  deriving DecidableEq, Repr, Inhabited

/-- The Lean type of a key type. -/
@[reducible] def KTy.T : KTy → Type
  | .nat => Nat
  | .int => Int
  | .string => String
  | .bool => Bool
  | .char => Char
  | .fixed k => k.T
  | .prod a b => a.T × b.T

/-- The `BEq` instance the printed map type elaborates with. -/
@[reducible] def KTy.beqI : (k : KTy) → BEq k.T
  | .nat => inferInstance | .int => inferInstance | .string => inferInstance
  | .bool => inferInstance | .char => inferInstance
  | .fixed .u8 => inferInstance | .fixed .u16 => inferInstance
  | .fixed .u32 => inferInstance | .fixed .u64 => inferInstance
  | .fixed .i8 => inferInstance | .fixed .i16 => inferInstance
  | .fixed .i32 => inferInstance | .fixed .i64 => inferInstance
  | .prod a b => @instBEqProd _ _ a.beqI b.beqI

/-- The `Hashable` instance the printed map type elaborates with. -/
@[reducible] def KTy.hashI : (k : KTy) → Hashable k.T
  | .nat => inferInstance | .int => inferInstance | .string => inferInstance
  | .bool => inferInstance | .char => inferInstance
  | .fixed .u8 => inferInstance | .fixed .u16 => inferInstance
  | .fixed .u32 => inferInstance | .fixed .u64 => inferInstance
  | .fixed .i8 => inferInstance | .fixed .i16 => inferInstance
  | .fixed .i32 => inferInstance | .fixed .i64 => inferInstance
  | .prod a b => @instHashableProd _ _ a.hashI b.hashI

instance (k : KTy) : BEq k.T := k.beqI
instance (k : KTy) : Hashable k.T := k.hashI

/-- A key, as the evaluator's `Key` (the `Key` of `FW.val`'s value). -/
def KTy.toKey : (k : KTy) → k.T → Leanto.IR.Eval.Key
  | .nat, n => .nat n
  | .int, i => .int i
  | .string, s => .str s
  | .bool, b => .bool b
  | .char, c => .char c
  | .fixed .u8, x => .uint 8 x.toNat | .fixed .u16, x => .uint 16 x.toNat
  | .fixed .u32, x => .uint 32 x.toNat | .fixed .u64, x => .uint 64 x.toNat
  | .fixed .i8, x => .sint 8 x.toInt | .fixed .i16, x => .sint 16 x.toInt
  | .fixed .i32, x => .sint 32 x.toInt | .fixed .i64, x => .sint 64 x.toInt
  | .prod a b, x => .prod (a.toKey x.1) (b.toKey x.2)

/-- The key type an IR type is, if it is one. -/
def ofKTy : Ty → Option KTy
  | .nat => some .nat
  | .int => some .int
  | .string => some .string
  | .bool => some .bool
  | .char => some .char
  | .uint b => (FW.ofU b).map .fixed
  | .sint b => (FW.ofS b).map .fixed
  | .prod a b =>
    match ofKTy a, ofKTy b with
    | some a', some b' => some (.prod a' b')
    | _, _ => none
  | _ => none

/-- A bucket of a hash map, its keys mapped by `φ` and its values by `ψ`. -/
def relAL {α α' β β' : Type} (φ : α → α') (ψ : β → β') :
    Std.DHashMap.Internal.AssocList α (fun _ => β) → Std.DHashMap.Internal.AssocList α' (fun _ => β')
  | .nil => .nil
  | .cons a b l => .cons (φ a) (ψ b) (relAL φ ψ l)

/-- A hash map, each bucket relabelled, its layout kept: the evaluator's map of
a Lean map (Correctness/Transcription/MapRelabel.lean: every operation commutes
with it). -/
def relabel {α α' β β' : Type} (φ : α → α') (ψ : β → β') (m : Std.DHashMap.Raw α (fun _ => β)) :
    Std.DHashMap.Raw α' (fun _ => β') :=
  ⟨m.size, m.buckets.map (relAL φ ψ)⟩

/-- A Lean map as the evaluator's, its values encoded by `ψ`. -/
def encMap (k : KTy) {β : Type} (ψ : β → Val) (m : @Std.HashMap k.T β k.beqI k.hashI) : Val :=
  .map ⟨relabel k.toKey ψ m.inner.inner⟩

/-- A Lean set as the evaluator's (a map to `unit`). -/
def encSet (k : KTy) (m : @Std.HashSet k.T k.beqI k.hashI) : Val :=
  .map ⟨relabel k.toKey (fun _ => Val.unit) m.inner.inner.inner⟩

/-- The IR types the denotation covers: a user type by its name, its Lean
type and values given by a universe (`TyMap`, `Univ`). -/
inductive STy where
  | nat | int | bool | string | unit
  | list (t : STy)
  | option (t : STy)
  | prod (a b : STy)
  | user (n : Name)
  | fixed (k : FW)
  | array (t : STy)
  | float
  | char
  /-- `Std.HashMap`; a map to `Unit` is a `hset`. -/
  | hmap (k : KTy) (v : STy)
  /-- `Std.HashSet` (the IR's map to `Unit`). -/
  | hset (k : KTy)
  deriving DecidableEq, Repr, Inhabited

/-- A user type of the program: its Lean type and the IR value each of its
values is (generated per program by `gen --validate`, its facts checked by the
kernel: `UnivOk`). -/
structure UTy where
  T : Type
  enc : T → Val

/-- The user types, by the IR's name. -/
abbrev TyMap := Name → Option UTy

/-- The Lean type of a user type (`PUnit` for a name the map does not give). -/
@[reducible] def UT : Option UTy → Type
  | some u => u.T
  | none => PUnit

/-- The Lean type of an `STy`: the type the transcription prints for it. -/
@[reducible] def STy.T (M : TyMap) : STy → Type
  | .nat => Nat
  | .int => Int
  | .bool => Bool
  | .string => String
  | .unit => Unit
  | .list t => List (t.T M)
  | .option t => Option (t.T M)
  | .prod a b => a.T M × b.T M
  | .user n => UT (M n)
  | .fixed k => k.T
  | .array t => Array (t.T M)
  | .float => Float
  | .char => Char
  | .hmap k v => @Std.HashMap k.T (v.T M) k.beqI k.hashI
  | .hset k => @Std.HashSet k.T k.beqI k.hashI

/-- A key type as a covered type (the type of a key argument). -/
def KTy.toSTy : KTy → STy
  | .nat => .nat | .int => .int | .string => .string | .bool => .bool | .char => .char
  | .fixed k => .fixed k
  | .prod a b => .prod a.toSTy b.toSTy

/-- A key argument's value, as the key type's (the identity, by cases). -/
@[reducible] def KTy.ofS (M : TyMap) : (k : KTy) → (k.toSTy).T M → k.T
  | .nat, x => x | .int, x => x | .string, x => x | .bool, x => x | .char, x => x
  | .fixed _, x => x
  | .prod a b, x => (a.ofS M x.1, b.ofS M x.2)

/-- A tuple of values of the types `ts`, ending in `()`. -/
@[reducible] def Ts (M : TyMap) : List STy → Type
  | [] => Unit
  | t :: ts => t.T M × Ts M ts

/-- A constructor of a user type: its IR name, its fields (IR names and types,
in the order a `construct` gives them), and the Lean constructor, uncurried. -/
structure CtorInfo (M : TyMap) (n : Name) where
  name : String
  fields : List (String × STy)
  make : Ts M (fields.map Prod.snd) → (STy.user n).T M

/-- One alternative per constructor, from its fields: what a `match` on a user
type gives its eliminator. -/
@[reducible] def Arms (M : TyMap) (n : Name) (β : Type) : List (CtorInfo M n) → Type
  | [] => PUnit
  | c :: cs => (Ts M (c.fields.map Prod.snd) → β) × Arms M n β cs

/-- A user type's constructors, its eliminator (Lean's `match`, one
alternative per constructor in order), and, for a structure, its one
constructor and the fields of a value. -/
structure UDef (M : TyMap) (n : Name) where
  ctors : List (CtorInfo M n)
  elim : {β : Type} → (STy.user n).T M → Arms M n β ctors → β
  proj : Option ((c : CtorInfo M n) × ((STy.user n).T M → Ts M (c.fields.map Prod.snd)))

/-- A user type's constructors, by name: the first with the name `n` in `ds`. -/
def findDef {M : TyMap} : List ((m : Name) × UDef M m) → (n : Name) → Option (UDef M n)
  | [], _ => none
  | ⟨m, d⟩ :: ds, n => if h : m = n then some (h ▸ d) else findDef ds n

/-- The user types of a program: their Lean types and values (`M`) and their
constructors (`defs`). -/
structure Univ where
  M : TyMap
  defs : List ((n : Name) × UDef M n)

/-- The constructors of the user type `n`, if the universe gives them. -/
def Univ.D (U : Univ) (n : Name) : Option (UDef U.M n) := findDef U.defs n

/-- A value that is never `.undef` (a declared name before its assignment):
a user type's encoder, if it returned `.undef`, is read as `.unit`. -/
def notUndef : Val → Val
  | .undef => .unit
  | v => v

/-- A value of a user type, as an IR value, by its encoder. -/
def UEnc : (o : Option UTy) → UT o → Val
  | some u, x => notUndef (u.enc x)
  | none, _ => .unit

/-- The first constructor named `c`. -/
def ctorNamed {M : TyMap} {n : Name} : List (CtorInfo M n) → String → Option (CtorInfo M n)
  | [], _ => none
  | ci :: cs, c => if ci.name = c then some ci else ctorNamed cs c

/-- The covered type an IR type is, if it is one. -/
def ofTy : Ty → Option STy
  | .nat => some .nat
  | .int => some .int
  | .bool => some .bool
  | .string => some .string
  | .unit => some .unit
  | .list t => (ofTy t).map .list
  | .option t => (ofTy t).map .option
  | .prod a b =>
    match ofTy a, ofTy b with
    | some a', some b' => some (.prod a' b')
    | _, _ => none
  | .named n [] => some (.user n)
  | .uint b => (FW.ofU b).map .fixed
  | .array t => (ofTy t).map .array
  -- a loop's cursor is a `Nat` (Leanto/IR/EvalPrim.lean, `index_add`)
  | .index => some .nat
  | .float => some .float
  | .char => some .char
  | .sint b => (FW.ofS b).map .fixed
  | .map k .unit => (ofKTy k).map .hset
  | .map k v =>
    match ofKTy k, ofTy v with
    | some k', some v' => some (.hmap k' v')
    | _, _ => none
  | _ => none

/-- The parameters of a function, as a context of covered types. -/
def ofParams : List (String × Ty) → Option (List (String × STy))
  | [] => some []
  | (n, t) :: ps =>
    match ofTy t, ofParams ps with
    | some u, some us => some ((n, u) :: us)
    | _, _ => none

section
variable {U : Univ}

/-- A context: the locals in scope, the innermost first (as the evaluator's
environment), and their covered types. -/
abbrev Cx := List (String × STy)

/-- The values of a context's locals. -/
abbrev Ctx (M : TyMap) (Γ : Cx) : Type := Ts M (Γ.map Prod.snd)

/-! ## The denotation's values as IR values

The value correspondence of link 1 (`enc`), and the facts of a universe of
user types `gen --validate` has the kernel prove (`UnivOk`); the theorems
about them are in Correctness/Transcription/. -/

/-- A Lean value of a covered type, as an IR value. -/
def enc (M : TyMap) : (t : STy) → t.T M → Val
  | .nat, n => .nat n
  | .int, i => .int i
  | .bool, b => .bool b
  | .string, s => .str s
  | .unit, _ => .unit
  | .list t, xs => .list (xs.map (enc M t))
  | .option t, o => .opt (o.map (enc M t))
  | .prod a b, x => .prod (enc M a x.1) (enc M b x.2)
  | .user n, x => UEnc (M n) x
  | .fixed k, x => k.val x
  | .array t, xs => .array (xs.map (enc M t))
  | .float, x => .float x
  | .char, c => .char c
  | .hmap k v, m => encMap k (enc M v) m
  | .hset k, m => encSet k m

/-- A tuple of arguments, as the IR values a call passes. -/
def encs (M : TyMap) : (ts : List STy) → Ts M ts → List Val
  | [], _ => []
  | t :: ts, x => enc M t x.1 :: encs M ts x.2

/-- A context's values, as the evaluator's environment. -/
def encCtx (M : TyMap) : (Γ : Cx) → Ctx M Γ → Env
  | [], _ => []
  | (n, t) :: Γ, ρ => (n, enc M t ρ.1) :: encCtx M Γ ρ.2

/-- A constructor's field values, as `ctorOf` gives them. -/
def encFields (M : TyMap) : (fs : List (String × STy)) → Ts M (fs.map Prod.snd) → List (String × Val)
  | [], _ => []
  | (f, u) :: fs, x => (f, enc M u x.1) :: encFields M fs x.2

/-! ## The user types' facts

`gen --validate` builds the universe of a program's user types (their Lean
types, encoders, constructors, eliminators) and the kernel proves `UnivOk` of
it: each constructor's value is the IR's record of its fields, the
eliminator picks the alternative of the value's constructor, and a
structure's fields are the record's. -/

/-- `P` of every element. -/
@[reducible] def AllL.{w} {α : Type w} (P : α → Prop) : List α → Prop
  | [] => True
  | a :: as => P a ∧ AllL P as

/-- A constructor builds the IR's record of its fields. -/
@[reducible] def CtorOk (M : TyMap) (n : Name) (c : CtorInfo M n) : Prop :=
  ∀ x, enc M (.user n) (c.make x) = .rec_ n c.name (encFields M c.fields x)

/-- `r`, the eliminator's result on `t`, is the alternative of the
constructor `t` is built by, on its fields. -/
@[reducible] def ElimAt {M : TyMap} {n : Name} {β : Type} (t : (STy.user n).T M) (r : β) :
    (cs : List (CtorInfo M n)) → Arms M n β cs → Prop
  | [], _ => False
  | c :: cs, as => (∃ x, r = as.1 x ∧ t = c.make x) ∨ ElimAt t r cs as.2

/-- A structure's value is the IR's record of the fields `proj` gives. -/
@[reducible] def ProjOk (M : TyMap) (n : Name) :
    Option ((c : CtorInfo M n) × ((STy.user n).T M → Ts M (c.fields.map Prod.snd))) → Prop
  | none => True
  | some ⟨c, un⟩ => ∀ t, enc M (.user n) t = .rec_ n c.name (encFields M c.fields (un t))

/-- The facts of one user type. -/
@[reducible] def UDefOk (M : TyMap) (n : Name) (d : UDef M n) : Prop :=
  AllL (CtorOk M n) d.ctors ∧
  (∀ (t : (STy.user n).T M) (β : Type) (as : Arms M n β d.ctors), ElimAt t (d.elim t as) d.ctors as) ∧
  ProjOk M n d.proj

/-- **The facts of every user type of the universe**, which `gen --validate`
has the kernel prove. -/
@[reducible] def UnivOk (U : Univ) : Prop := AllL (fun (e : (m : Name) × UDef U.M m) => UDefOk U.M e.1 e.2) U.defs



/-- A function's meaning: its parameter types, its result type, and the Lean
function (uncurried: the arguments as one tuple). -/
structure FnSem (U : Univ) where
  ps : List STy
  r : STy
  fn : Ts U.M ps → (r.T U.M)

/-- What the functions a body calls mean. -/
abbrev Fns (U : Univ) := Name → Option (FnSem U)

/-- No function. -/
def Fns.nil : Fns U := fun _ => none

/-- `G` with `a` meaning `s`. -/
def Fns.cons (a : Name) (s : FnSem U) (G : Fns U) : Fns U := fun n => if n = a then some s else G n

/-- `G'` is part of `G`: every function `G'` gives a meaning, `G` gives the same. -/
def Sub (G' G : Fns U) : Prop := ∀ n s, G' n = some s → G n = some s

theorem Sub_nil (G : Fns U) : Sub Fns.nil G := by
  intro n s h
  cases h

theorem Sub_cons {G' G : Fns U} {a : Name} {s : FnSem U} (h : G a = some s) (t : Sub G' G) :
    Sub (Fns.cons a s G') G := by
  intro n s' h'
  unfold Fns.cons at h'
  by_cases hn : n = a
  · subst hn
    simp only [ite_true] at h'
    cases h'
    exact h
  · simp only [hn, ite_false] at h'
    exact t n s' h'

/-- The value of a local: the first binding of `n`, at type `t`. -/
def denVar : (Γ : Cx) → String → (t : STy) → Option (Ctx U.M Γ → (t.T U.M))
  | [], _, _ => none
  | (m, u) :: Γ, n, t =>
    if m = n then
      if h : u = t then some (fun ρ => cast (congrArg (STy.T U.M) h) ρ.1) else none
    else (denVar Γ n t).map (fun g ρ => g ρ.2)

/-- The value of a literal at type `t`. -/
def denLit : Lit → (t : STy) → Option (t.T U.M)
  | .nat n, .nat => some n
  | .str s, .string => some s
  | .bool b, .bool => some b
  | .unit, .unit => some ()
  | .char c, .char => some c
  -- a signed literal is its value, in range (lowering wraps it)
  | .sint b n, .fixed k =>
    if FW.ofS b = some k then
      match (k.ops).ofInt, (k.ops).toInt with
      | some ofI, some toI => if toI (ofI n) = n then some (ofI n) else none
      | _, _ => none
    else none
  | _, _ => none

/-- A primitive returning type `t`: the types of its arguments and the Lean
function it is (as the transcription prints it). -/
def denPrim (op : Prim) : (t : STy) → Option ((ts : List STy) × (Ts U.M ts → (t.T U.M)))
  | .nat =>
    if op = .nat_add then some ⟨[.nat, .nat], fun x => x.1 + x.2.1⟩
    else if op = .nat_sub then some ⟨[.nat, .nat], fun x => x.1 - x.2.1⟩
    else if op = .nat_mul then some ⟨[.nat, .nat], fun x => x.1 * x.2.1⟩
    else if op = .nat_div then some ⟨[.nat, .nat], fun x => x.1 / x.2.1⟩
    else if op = .nat_mod then some ⟨[.nat, .nat], fun x => x.1 % x.2.1⟩
    else if op = .int_to_nat then some ⟨[.int], fun x => x.1.toNat⟩
    else if op = .int_nat_abs then some ⟨[.int], fun x => x.1.natAbs⟩
    else none
  | .int =>
    if op = .int_add then some ⟨[.int, .int], fun x => x.1 + x.2.1⟩
    else if op = .int_sub then some ⟨[.int, .int], fun x => x.1 - x.2.1⟩
    else if op = .int_mul then some ⟨[.int, .int], fun x => x.1 * x.2.1⟩
    else if op = .int_div then some ⟨[.int, .int], fun x => x.1 / x.2.1⟩
    else if op = .int_mod then some ⟨[.int, .int], fun x => x.1 % x.2.1⟩
    else if op = .int_of_nat then some ⟨[.nat], fun x => Int.ofNat x.1⟩
    else none
  | .bool =>
    if op = .nat_eq then some ⟨[.nat, .nat], fun x => decide (x.1 = x.2.1)⟩
    else if op = .nat_lt then some ⟨[.nat, .nat], fun x => decide (x.1 < x.2.1)⟩
    else if op = .nat_le then some ⟨[.nat, .nat], fun x => decide (x.1 ≤ x.2.1)⟩
    else if op = .int_eq then some ⟨[.int, .int], fun x => decide (x.1 = x.2.1)⟩
    else if op = .int_lt then some ⟨[.int, .int], fun x => decide (x.1 < x.2.1)⟩
    else if op = .int_le then some ⟨[.int, .int], fun x => decide (x.1 ≤ x.2.1)⟩
    else if op = .bool_not then some ⟨[.bool], fun x => !x.1⟩
    else if op = .bool_and then some ⟨[.bool, .bool], fun x => x.1 && x.2.1⟩
    else if op = .bool_or then some ⟨[.bool, .bool], fun x => x.1 || x.2.1⟩
    else if op = .string_eq then some ⟨[.string, .string], fun x => decide (x.1 = x.2.1)⟩
    else none
  | .string =>
    if op = .string_append then some ⟨[.string, .string], fun x => x.1 ++ x.2.1⟩
    else none
  | .list u =>
    if op = .list_nil then some ⟨[], fun _ => []⟩
    else if op = .list_cons then some ⟨[u, .list u], fun x => x.1 :: x.2.1⟩
    else none
  | .prod a b =>
    if op = .prod_mk then some ⟨[a, b], fun x => (x.1, x.2.1)⟩
    else none
  | _ => none

/-- The type of the first binding of `n`. -/
def lookupTy : Cx → String → Option STy
  | [], _ => none
  | (m, u) :: Γ, n => if m = n then some u else lookupTy Γ n

/-- The primitives whose argument types are hinted (`denPrimH`). -/
def isHinted (op : Prim) : Bool :=
  op = .list_length || op = .list_is_empty || op = .prod_fst || op = .prod_snd

/-- A primitive returning `t` whose argument types `hs` are not fixed by `t`. -/
def denPrimH (op : Prim) (t : STy) : List STy → Option ((ts : List STy) × (Ts U.M ts → (t.T U.M)))
  | [.list u] =>
    match t with
    | .nat => if op = .list_length then some ⟨[.list u], fun x => x.1.length⟩ else none
    | .bool => if op = .list_is_empty then some ⟨[.list u], fun x => x.1.isEmpty⟩ else none
    | _ => none
  | [.prod a b] =>
    if op = .prod_fst then
      if h : a = t then some ⟨[.prod a b], fun x => cast (congrArg (STy.T U.M) h) x.1.1⟩ else none
    else if op = .prod_snd then
      if h : b = t then some ⟨[.prod a b], fun x => cast (congrArg (STy.T U.M) h) x.1.2⟩ else none
    else none
  | _ => none

/-- The first operation named `o` (`List.lookup` by hand: its `BEq` brings
axioms the denotation does not need). -/
def lookupOp {α : Type} : List (String × α) → String → Option α
  | [], _ => none
  | (a, f) :: l, o => if a = o then some f else lookupOp l o

/-- An operation of the width `k` at result type `t`, by its IR name. -/
def denFixedAt (k : FW) (o : String) : (t : STy) → Option ((ts : List STy) × (Ts U.M ts → (t.T U.M)))
  | .fixed k' =>
    if k' = k then
      match lookupOp k'.ops.bin o with
      | some f => some ⟨[.fixed k', .fixed k'], fun x => f x.1 x.2.1⟩
      | none =>
        match lookupOp k'.ops.un o with
        | some f => some ⟨[.fixed k'], fun x => f x.1⟩
        | none =>
          if o = "of_nat" then some ⟨[.nat], fun x => k'.ops.ofNat x.1⟩
          else if o = "of_int" then (k'.ops.ofInt).map fun g => ⟨[.int], fun x => g x.1⟩
          else none
    else none
  | .bool =>
    if o = "eq" then some ⟨[.fixed k, .fixed k], fun x => k.ops.eq x.1 x.2.1⟩
    else if o = "lt" then some ⟨[.fixed k, .fixed k], fun x => k.ops.lt x.1 x.2.1⟩
    else if o = "le" then some ⟨[.fixed k, .fixed k], fun x => k.ops.le x.1 x.2.1⟩
    else none
  | .nat => if o = "to_nat" then some ⟨[.fixed k], fun x => k.ops.toNat x.1⟩ else none
  | .int => if o = "to_int" then (k.ops.toInt).map fun g => ⟨[.fixed k], fun x => g x.1⟩ else none
  | _ => none

/-- A fixed-width primitive returning `t`. -/
def denFixed : Prim → (t : STy) → Option ((ts : List STy) × (Ts U.M ts → (t.T U.M)))
  | .uint b o, t => match FW.ofU b with | some k => denFixedAt k o t | none => none
  | .sint b o, t => match FW.ofS b with | some k => denFixedAt k o t | none => none
  | _, _ => none

/-- The `Inhabited` instance `xs[i]!` takes at `t`, as instance search finds
it for the printed type (none for a user type). -/
def STy.inh? (M : TyMap) : (t : STy) → Option (Inhabited (t.T M))
  | .nat => some inferInstance
  | .int => some inferInstance
  | .bool => some inferInstance
  | .string => some inferInstance
  | .unit => some inferInstance
  | .list _ => some inferInstance
  | .option _ => some inferInstance
  | .array _ => some inferInstance
  | .float => some inferInstance
  | .char => some inferInstance
  | .prod a b =>
    match a.inh? M, b.inh? M with
    | some ia, some ib => some (@instInhabitedProd _ _ ia ib)
    | _, _ => none
  | .fixed .u8 => some inferInstance | .fixed .u16 => some inferInstance
  | .fixed .u32 => some inferInstance | .fixed .u64 => some inferInstance
  | .fixed .i8 => some inferInstance | .fixed .i16 => some inferInstance
  | .fixed .i32 => some inferInstance | .fixed .i64 => some inferInstance
  | .user _ => none
  | .hmap _ _ => none
  | .hset _ => none

/-- An array primitive, or a loop cursor's (`index_*`, `list_done`,
`list_at`), at result type `t`; `hs`: its arguments' types, where they do
not follow from `t`. -/
def denArr (op : Prim) (t : STy) (hs : Option (List STy)) : Option ((ts : List STy) × (Ts U.M ts → (t.T U.M))) :=
  match op, t with
  | .array_push, .array u => some ⟨[.array u, u], fun x => x.1.push x.2.1⟩
  | .array_set, .array u => some ⟨[.array u, .nat, u], fun x => x.1.set! x.2.1 x.2.2.1⟩
  | .array_empty, .array _ => some ⟨[], fun _ => Array.empty⟩
  | .array_get_d, u => some ⟨[.array u, .nat, u], fun x => x.1.getD x.2.1 x.2.2.1⟩
  | .array_to_list, .list u => some ⟨[.array u], fun x => x.1.toList⟩
  | .array_extract, .array u => some ⟨[.array u, .nat, .nat], fun x => x.1.extract x.2.1 x.2.2.1⟩
  | .index_zero, .nat => some ⟨[], fun _ => 0⟩
  | .index_add, .nat => some ⟨[.nat, .nat], fun x => x.1 + x.2.1⟩
  | .index_lt, .bool => some ⟨[.nat, .nat], fun x => decide (x.1 < x.2.1)⟩
  | .array_size, .nat =>
    match hs with
    | some [.array u] => some ⟨[.array u], fun x => x.1.size⟩
    | _ => none
  | .list_done, .bool =>
    match hs with
    | some [.array u, _] => some ⟨[.array u, .nat], fun x => decide (x.1.size ≤ x.2.1)⟩
    | some [.list u, _] => some ⟨[.list u, .nat], fun x => decide (x.1.length ≤ x.2.1)⟩
    | _ => none
  | .array_get, u =>
    match hs, u.inh? U.M with
    | some [.array u', _], some inst =>
      if u' = u then some ⟨[.array u, .nat], fun x => @getElem! _ _ _ _ _ inst x.1 x.2.1⟩ else none
    | _, _ => none
  | .list_at, u =>
    match hs, u.inh? U.M with
    | some [.array u', _], some inst =>
      if u' = u then some ⟨[.array u, .nat], fun x => @getElem! _ _ _ _ _ inst x.1 x.2.1⟩ else none
    | some [.list u', _], some inst =>
      if u' = u then some ⟨[.list u, .nat], fun x => @getElem! _ _ _ _ _ inst x.1 x.2.1⟩ else none
    | _, _ => none
  | _, _ => none

/-- Primitives of `Nat`, `Int`, `String`, `List` and `Option` outside
`denPrim`'s first set, at result type `t` (`hs`: the arguments' types, where
`t` does not fix them): the Lean function `Lower/Prims.lean` maps each to
first, as the transcription prints it. `list_range`, `list_append` and
`list_reverse` on a `List` only (on an `Array` the evaluator's arm returns
another kind of sequence). -/
def denMisc (op : Prim) (t : STy) (hs : Option (List STy)) : Option ((ts : List STy) × (Ts U.M ts → (t.T U.M))) :=
  match op, t with
  | .nat_max, .nat => some ⟨[.nat, .nat], fun x => Nat.max x.1 x.2.1⟩
  | .nat_min, .nat => some ⟨[.nat, .nat], fun x => Nat.min x.1 x.2.1⟩
  | .nat_repr, .string => some ⟨[.nat], fun x => Nat.repr x.1⟩
  | .int_neg, .int => some ⟨[.int], fun x => Int.neg x.1⟩
  | .string_length, .nat => some ⟨[.string], fun x => String.length x.1⟩
  | .list_range, .list .nat => some ⟨[.nat], fun x => List.range x.1⟩
  | .list_reverse, .list u => some ⟨[.list u], fun x => List.reverse x.1⟩
  | .list_append, .list u => some ⟨[.list u, .list u], fun x => List.append x.1 x.2.1⟩
  | .option_some, .option u => some ⟨[u], fun x => Option.some x.1⟩
  | .option_get_d, u => some ⟨[.option u, u], fun x => Option.getD x.1 x.2.1⟩
  | .option_is_some, .bool =>
    match hs with
    | some [.option u] => some ⟨[.option u], fun x => Option.isSome x.1⟩
    | _ => none
  | .option_is_none, .bool =>
    match hs with
    | some [.option u] => some ⟨[.option u], fun x => Option.isNone x.1⟩
    | _ => none
  | .option_none, .option _ => some ⟨[], fun _ => Option.none⟩
  | .list_take, .list u => some ⟨[.nat, .list u], fun x => List.take x.1 x.2.1⟩
  | .list_dropn, .list u => some ⟨[.nat, .list u], fun x => List.drop x.1 x.2.1⟩
  | .list_head_d, u => some ⟨[.list u, u], fun x => List.headD x.1 x.2.1⟩
  | .string_intercalate, .string => some ⟨[.string, .list .string], fun x => String.intercalate x.1 x.2.1⟩
  | _, _ => none

/-- A signed width's conversion to another signed width, as Lean names it
(`Int64.toInt8`, `Int8.toInt64`, …): the IR's `sint<a>_to_sint<b>`. -/
def FW.sconv : (a b : FW) → Option (a.T → b.T)
  | .i8, .i16 => some Int8.toInt16 | .i8, .i32 => some Int8.toInt32 | .i8, .i64 => some Int8.toInt64
  | .i16, .i8 => some Int16.toInt8 | .i16, .i32 => some Int16.toInt32 | .i16, .i64 => some Int16.toInt64
  | .i32, .i8 => some Int32.toInt8 | .i32, .i16 => some Int32.toInt16 | .i32, .i64 => some Int32.toInt64
  | .i64, .i8 => some Int64.toInt8 | .i64, .i16 => some Int64.toInt16 | .i64, .i32 => some Int64.toInt32
  | _, _ => none

/-- The IR's name of the conversion to a signed width. -/
def FW.toSName : FW → String
  | .i8 => "to_sint8" | .i16 => "to_sint16" | .i32 => "to_sint32" | .i64 => "to_sint64"
  | _ => ""

/-- Conversions at result type `t`, as the transcription prints them: between
signed widths (`FW.sconv`), a `String` to and from its `List Char`, and a
`Float` to a fixed width. -/
def denConv (op : Prim) (t : STy) : Option ((ts : List STy) × (Ts U.M ts → (t.T U.M))) :=
  match op, t with
  -- the same bits at the other signedness (Lean has these only at one width)
  | .uint 8 "to_sint8", .fixed .i8 => some ⟨[.fixed .u8], fun x => UInt8.toInt8 x.1⟩
  | .uint 16 "to_sint16", .fixed .i16 => some ⟨[.fixed .u16], fun x => UInt16.toInt16 x.1⟩
  | .uint 32 "to_sint32", .fixed .i32 => some ⟨[.fixed .u32], fun x => UInt32.toInt32 x.1⟩
  | .uint 64 "to_sint64", .fixed .i64 => some ⟨[.fixed .u64], fun x => UInt64.toInt64 x.1⟩
  | .sint 8 "to_uint", .fixed .u8 => some ⟨[.fixed .i8], fun x => Int8.toUInt8 x.1⟩
  | .sint 16 "to_uint", .fixed .u16 => some ⟨[.fixed .i16], fun x => Int16.toUInt16 x.1⟩
  | .sint 32 "to_uint", .fixed .u32 => some ⟨[.fixed .i32], fun x => Int32.toUInt32 x.1⟩
  | .sint 64 "to_uint", .fixed .u64 => some ⟨[.fixed .i64], fun x => Int64.toUInt64 x.1⟩
  | .sint b o, .fixed k =>
    match FW.ofS b with
    | some a =>
      if o = k.toSName then (FW.sconv a k).map fun g => ⟨[.fixed a], fun x => g x.1⟩ else none
    | none => none
  | .string_to_list, .list .char => some ⟨[.string], fun x => String.toList x.1⟩
  | .string_of_list, .string => some ⟨[.list .char], fun x => String.ofList x.1⟩
  | .float .to_int8, .fixed .i8 => some ⟨[.float], fun x => Float.toInt8 x.1⟩
  | .float .to_int16, .fixed .i16 => some ⟨[.float], fun x => Float.toInt16 x.1⟩
  | .float .to_int32, .fixed .i32 => some ⟨[.float], fun x => Float.toInt32 x.1⟩
  | .float .to_int64, .fixed .i64 => some ⟨[.float], fun x => Float.toInt64 x.1⟩
  | .float .to_uint8, .fixed .u8 => some ⟨[.float], fun x => Float.toUInt8 x.1⟩
  | .float .to_uint16, .fixed .u16 => some ⟨[.float], fun x => Float.toUInt16 x.1⟩
  | .float .to_uint32, .fixed .u32 => some ⟨[.float], fun x => Float.toUInt32 x.1⟩
  | .float .to_uint64, .fixed .u64 => some ⟨[.float], fun x => Float.toUInt64 x.1⟩
  | .char_val, .fixed .u32 => some ⟨[.char], fun x => Char.val x.1⟩
  | _, _ => none

/-- A map primitive (`Std.HashMap`, `Std.HashSet`) at result type `t`; `hs`:
its arguments' types, where they do not follow from `t`. A key argument is
of the key type as an `STy` (`KTy.toSTy`), read back by `KTy.ofS`. -/
def denMap (op : Prim) (t : STy) (hs : Option (List STy)) : Option ((ts : List STy) × (Ts U.M ts → (t.T U.M))) :=
  match op, t with
  | .map_empty, .hmap _ _ => some ⟨[], fun _ => ∅⟩
  | .map_empty, .hset _ => some ⟨[], fun _ => ∅⟩
  | .map_insert, .hmap k v => some ⟨[.hmap k v, k.toSTy, v], fun x => x.1.insert (k.ofS U.M x.2.1) x.2.2.1⟩
  | .map_insert, .hset k => some ⟨[.hset k, k.toSTy, .unit], fun x => x.1.insert (k.ofS U.M x.2.1)⟩
  | .map_erase, .hmap k v => some ⟨[.hmap k v, k.toSTy], fun x => x.1.erase (k.ofS U.M x.2.1)⟩
  | .map_erase, .hset k => some ⟨[.hset k, k.toSTy], fun x => x.1.erase (k.ofS U.M x.2.1)⟩
  | .map_get_d, v =>
    match hs with
    | some [.hmap k v', _, _] => if v' = v then some ⟨[.hmap k v, k.toSTy, v], fun x => x.1.getD (k.ofS U.M x.2.1) x.2.2.1⟩ else none
    | _ => none
  | .map_get, .option v =>
    match hs with
    | some [.hmap k v', _] => if v' = v then some ⟨[.hmap k v, k.toSTy], fun x => x.1.get? (k.ofS U.M x.2.1)⟩ else none
    | _ => none
  | .map_contains, .bool =>
    match hs with
    | some [.hmap k v, _] => some ⟨[.hmap k v, k.toSTy], fun x => x.1.contains (k.ofS U.M x.2.1)⟩
    | some [.hset k, _] => some ⟨[.hset k, k.toSTy], fun x => x.1.contains (k.ofS U.M x.2.1)⟩
    | _ => none
  | .map_size, .nat =>
    match hs with
    | some [.hmap k v] => some ⟨[.hmap k v], fun x => x.1.size⟩
    | some [.hset k] => some ⟨[.hset k], fun x => x.1.size⟩
    | _ => none
  | .map_is_empty, .bool =>
    match hs with
    | some [.hmap k v] => some ⟨[.hmap k v], fun x => x.1.isEmpty⟩
    | some [.hset k] => some ⟨[.hset k], fun x => x.1.isEmpty⟩
    | _ => none
  | _, _ => none

/-- A `Float` or `Char` primitive at result type `t`: the Lean function the
evaluator's arm runs (Leanto/IR/EvalPrim.lean). -/
def denFC (op : Prim) : (t : STy) → Option ((ts : List STy) × (Ts U.M ts → (t.T U.M)))
  | .float =>
    match op with
    | .float .add => some ⟨[.float, .float], fun x => x.1 + x.2.1⟩
    | .float .sub => some ⟨[.float, .float], fun x => x.1 - x.2.1⟩
    | .float .mul => some ⟨[.float, .float], fun x => x.1 * x.2.1⟩
    | .float .div => some ⟨[.float, .float], fun x => x.1 / x.2.1⟩
    | .float .neg => some ⟨[.float], fun x => Float.neg x.1⟩
    | .float .abs => some ⟨[.float], fun x => Float.abs x.1⟩
    | .float .sqrt => some ⟨[.float], fun x => Float.sqrt x.1⟩
    | .float .pow => some ⟨[.float, .float], fun x => Float.pow x.1 x.2.1⟩
    | .float .floor => some ⟨[.float], fun x => Float.floor x.1⟩
    | .float .ceil => some ⟨[.float], fun x => Float.ceil x.1⟩
    | .float .round => some ⟨[.float], fun x => Float.round x.1⟩
    | .float .min => some ⟨[.float, .float], fun x => Float.minimum x.1 x.2.1⟩
    | .float .max => some ⟨[.float, .float], fun x => Float.maximum x.1 x.2.1⟩
    | .float .of_nat => some ⟨[.nat], fun x => Float.ofNat x.1⟩
    | .float .of_int => some ⟨[.int], fun x => Float.ofInt x.1⟩
    | .float .of_scientific => some ⟨[.nat, .bool, .nat], fun x => Float.ofScientific x.1 x.2.1 x.2.2.1⟩
    | _ => none
  | .bool =>
    match op with
    | .float .eq => some ⟨[.float, .float], fun x => Float.beq x.1 x.2.1⟩
    | .float .lt => some ⟨[.float, .float], fun x => decide (x.1 < x.2.1)⟩
    | .float .le => some ⟨[.float, .float], fun x => decide (x.1 ≤ x.2.1)⟩
    | .float .is_nan => some ⟨[.float], fun x => Float.isNaN x.1⟩
    | .float .is_inf => some ⟨[.float], fun x => Float.isInf x.1⟩
    | .float .is_finite => some ⟨[.float], fun x => Float.isFinite x.1⟩
    | .char_eq => some ⟨[.char, .char], fun x => decide (x.1 = x.2.1)⟩
    | .char_lt => some ⟨[.char, .char], fun x => decide (x.1 < x.2.1)⟩
    | .char_le => some ⟨[.char, .char], fun x => decide (x.1 ≤ x.2.1)⟩
    | _ => none
  | .string =>
    match op with
    | .float .to_string => some ⟨[.float], fun x => Float.toString x.1⟩
    | _ => none
  | .char =>
    match op with
    | .char_of_nat => some ⟨[.nat], fun x => Char.ofNat x.1⟩
    | _ => none
  | .nat =>
    match op with
    | .char_to_nat => some ⟨[.char], fun x => Char.toNat x.1⟩
    | _ => none
  | _ => none

/-- A primitive at result type `t`: `denPrim`, else, for a hinted one, `denPrimH`
at the hinted argument types. -/
def denPrimA (op : Prim) (t : STy) (hs : Option (List STy)) : Option ((ts : List STy) × (Ts U.M ts → (t.T U.M))) :=
  match denPrim op t with
  | some r => some r
  | none =>
    match denFixed op t with
    | some r => some r
    | none =>
      match denArr op t hs with
      | some r => some r
      | none =>
        match denFC op t with
        | some r => some r
        | none =>
          match denMap op t hs with
          | some r => some r
          | none =>
            match denMisc op t hs with
            | some r => some r
            | none =>
              match denConv op t with
              | some r => some r
              | none => if isHinted op then hs.bind (denPrimH op t) else none

/-- The fields a constructor of a covered type has, as `ctorOf` names them. -/
def ctorFields : STy → String → Option (List (String × STy))
  | .list _, "nil" => some []
  | .list u, "cons" => some [("head", u), ("tail", .list u)]
  | .option _, "none" => some []
  | .option u, "some" => some [("val", u)]
  | _, _ => none

/-- The first field named `f` of a constructor's field values. -/
def fieldGet : (fs : List (String × STy)) → String → Option ((u : STy) × (Ts U.M (fs.map Prod.snd) → (u.T U.M)))
  | [], _ => none
  | (g, u) :: fs, f =>
    if g = f then some ⟨u, fun x => x.1⟩
    else (fieldGet fs f).map fun ⟨w, get⟩ => ⟨w, fun x => get x.2⟩

/-- The context an arm's body runs in: each bound field prepended, in order
(as the evaluator's `foldlM` does). -/
def bindCtx (fs : List (String × STy)) :
    (Γ : Cx) → List (String × String) → Option ((Γ' : Cx) × (Ts U.M (fs.map Prod.snd) → Ctx U.M Γ → Ctx U.M Γ'))
  | Γ, [] => some ⟨Γ, fun _ ρ => ρ⟩
  | Γ, (f, l) :: bs =>
    match fieldGet fs f with
    | none => none
    | some ⟨u, get⟩ =>
      match bindCtx fs ((l, u) :: Γ) bs with
      | none => none
      | some ⟨Γ', ext⟩ => some ⟨Γ', fun x ρ => ext x (get x, ρ)⟩

/-- A list-shaped `match`: its two alternatives, as Lean's `match` on a list. -/
def matchList {α β : Type} (xs : List α) (n : Unit → β) (c : α → List α → β) : β :=
  match xs with
  | [] => n ()
  | h :: t => c h t

/-- An option-shaped `match`. -/
def matchOpt {α β : Type} (o : Option α) (n : Unit → β) (c : α → β) : β :=
  match o with
  | none => n ()
  | some a => c a

/-- A constructor's branch: its arm, or else the default. -/
def pickArm {Γ : Cx} {r : STy} {F : Type} (a : Option (F → Ctx U.M Γ → (r.T U.M))) (d : Option (Ctx U.M Γ → (r.T U.M))) :
    Option (F → Ctx U.M Γ → (r.T U.M)) :=
  match a with
  | some g => some g
  | none => d.map fun g _ => g

/-- The comparisons an `if` on which prints as a proposition (`propForm?`). -/
def isNatCmp (op : Prim) : Bool := op = .nat_lt || op = .nat_le || op = .nat_eq

def isIntCmp (op : Prim) : Bool := op = .int_lt || op = .int_le || op = .int_eq

/-- An `if` on a `Nat` comparison: a `dite` on the proposition it decides. -/
def natIf (op : Prim) {Γ : Cx} {r : STy} (ga gb : Ctx U.M Γ → Nat) (gt ge : Ctx U.M Γ → (r.T U.M)) :
    Option (Ctx U.M Γ → (r.T U.M)) :=
  if op = .nat_lt then some fun ρ => if _h : ga ρ < gb ρ then gt ρ else ge ρ
  else if op = .nat_le then some fun ρ => if _h : ga ρ ≤ gb ρ then gt ρ else ge ρ
  else if op = .nat_eq then some fun ρ => if _h : ga ρ = gb ρ then gt ρ else ge ρ
  else none

/-- An `if` on an `Int` comparison. -/
def intIf (op : Prim) {Γ : Cx} {r : STy} (ga gb : Ctx U.M Γ → Int) (gt ge : Ctx U.M Γ → (r.T U.M)) :
    Option (Ctx U.M Γ → (r.T U.M)) :=
  if op = .int_lt then some fun ρ => if _h : ga ρ < gb ρ then gt ρ else ge ρ
  else if op = .int_le then some fun ρ => if _h : ga ρ ≤ gb ρ then gt ρ else ge ρ
  else if op = .int_eq then some fun ρ => if _h : ga ρ = gb ρ then gt ρ else ge ρ
  else none

/-- An `if` on any other Boolean: `c = true`. -/
def boolIf {Γ : Cx} {r : STy} (gc : Option (Ctx U.M Γ → Bool)) (gt ge : Ctx U.M Γ → (r.T U.M)) :
    Option (Ctx U.M Γ → (r.T U.M)) :=
  gc.map fun gc ρ => if _h : gc ρ = true then gt ρ else ge ρ

/-- The type an expression has where the expression shows it (a local, a
call, a literal): a hint for the primitives whose argument types their result
type does not fix. Part of no proof: a wrong hint only makes the denotation
refuse. -/
def synTy (G : Fns U) (Γ : Cx) : Expr → Option STy
  | .var n => lookupTy Γ n
  | .call fn _ => (G fn).map (·.r)
  | .lit (.nat _) => some .nat
  | .lit (.str _) => some .string
  | .lit (.bool _) => some .bool
  | .field e f =>
    match synTy G Γ e with
    | some (.user n) =>
      match U.D n with
      | some d =>
        match d.proj with
        | some ⟨ci, _⟩ => (fieldGet (U := U) ci.fields f).map (·.1)
        | none => none
      | none => none
    | _ => none
  | _ => none

/-- The alternatives of a `match` on a user type, one per constructor: its
arm (`arm`, as `denArm` gives it), else the default. -/
def armsFor {n : Name} {Γ : Cx} {r : STy}
    (arm : (c : CtorInfo U.M n) → Option (Option (Ts U.M (c.fields.map Prod.snd) → Ctx U.M Γ → r.T U.M)))
    (gd : Option (Ctx U.M Γ → r.T U.M)) :
    (cs : List (CtorInfo U.M n)) → Option (Ctx U.M Γ → Arms U.M n (r.T U.M) cs)
  | [] => some fun _ => PUnit.unit
  | c :: cs =>
    match arm c with
    | none => none
    | some a =>
      match pickArm a gd, armsFor arm gd cs with
      | some f, some fs => some fun ρ => (fun x => f x ρ, fs ρ)
      | _, _ => none

/-- `Γ`'s locals, then `Δ`'s: the context a closure's body runs in. The
evaluator binds `env ++ bound` (`applyValD`): the environment the closure
captured, then its parameters, looked up first to last. -/
def Ctx.app {M : TyMap} : (Γ : Cx) → {Δ : Cx} → Ctx M Γ → Ctx M Δ → Ctx M (Γ ++ Δ)
  | [], _, _, δ => δ
  | _ :: Γ, _, ρ, δ => (ρ.1, Ctx.app Γ ρ.2 δ)

/-- A one-parameter lambda's body, `g`, as the Lean function of its parameter. -/
def under1 {Γ : Cx} {x : String} {a b : STy} (g : Ctx U.M (Γ ++ [(x, a)]) → b.T U.M)
    (ρ : Ctx U.M Γ) (y : a.T U.M) : b.T U.M :=
  g (Ctx.app Γ ρ (y, ()))

/-- A two-parameter lambda's body, `g`, as the Lean function of its parameters. -/
def under2 {Γ : Cx} {x z : String} {a c b : STy} (g : Ctx U.M (Γ ++ [(x, a), (z, c)]) → b.T U.M)
    (ρ : Ctx U.M Γ) (y : a.T U.M) (w : c.T U.M) : b.T U.M :=
  g (Ctx.app Γ ρ (y, w, ()))

/-- The width of an unsigned primitive whose arm reads a `Nat` literal operand
as a number of its width (every one but `of_nat`, `literalsAs`). -/
def natLitsOf : Prim → Option Nat
  | .uint b o => if o = "of_nat" then none else some b
  | _ => none

/-- An `if` on `c` between `gt` and `ge`, as the transcription prints it
(Transcribe.condText): a `Nat` or `Int` comparison, or a loop cursor's test, as
the proposition it decides, any other Boolean as `c = true`. `dE` denotes the
condition and its operands. -/
def condIf (G : Fns U) {Γ : Cx} {r : STy} (dE : (u : STy) → Expr → Option (Ctx U.M Γ → u.T U.M))
    (c : Expr) (gt ge : Ctx U.M Γ → (r.T U.M)) : Option (Ctx U.M Γ → (r.T U.M)) :=
  match c with
  | .prim op [a, b] =>
    if isNatCmp op then
      match dE .nat a, dE .nat b with
      | some ga, some gb => natIf op ga gb gt ge
      | _, _ => none
    else if isIntCmp op then
      match dE .int a, dE .int b with
      | some ga, some gb => intIf op ga gb gt ge
      | _, _ => none
    -- a loop cursor's test, printed as the proposition it decides
    -- (Transcribe.condText): `i < k`, `xs.size ≤ i` or `xs.length ≤ i`
    else if op = .index_lt then
      match dE .nat a, dE .nat b with
      | some ga, some gb => some fun ρ => if _h : ga ρ < gb ρ then gt ρ else ge ρ
      | _, _ => none
    else if op = .list_done then
      match synTy G Γ a with
      | some (.array u) =>
        match dE (.array u) a, dE .nat b with
        | some ga, some gb => some fun ρ => if _h : (ga ρ).size ≤ gb ρ then gt ρ else ge ρ
        | _, _ => none
      | some (.list u) =>
        match dE (.list u) a, dE .nat b with
        | some ga, some gb => some fun ρ => if _h : (ga ρ).length ≤ gb ρ then gt ρ else ge ρ
        | _, _ => none
      | _ => none
    else boolIf (dE .bool (.prim op [a, b])) gt ge
  | c => boolIf (dE .bool c) gt ge

/-- `e` reads no local `n` and makes no closure: it evaluates the same with a
binding of `n` in front of its environment (`declare n`'s, before `n` is
assigned). -/
def freshE (n : String) : Expr → Bool
  | .var m => m != n
  | .lit _ => true
  | .call _ args | .prim _ args => freshEs n args
  | .apply f args => freshE n f && freshEs n args
  | .field e _ => freshE n e
  | .construct _ _ fs => freshFs n fs
  | .lambda .. => false
where
  freshEs (n : String) : List Expr → Bool
    | [] => true
    | e :: es => freshE n e && freshEs n es
  freshFs (n : String) : List (String × Expr) → Bool
    | [] => true
    | (_, e) :: fs => freshE n e && freshFs n fs

mutual

/-- The Lean function an expression denotes at type `t` in context `Γ`. -/
def denE (G : Fns U) : Nat → (Γ : Cx) → Expr → (t : STy) → Option (Ctx U.M Γ → (t.T U.M))
  | 0, _, _, _ => none
  | _ + 1, Γ, .var n, t => denVar Γ n t
  | _ + 1, _, .lit l, t => (denLit l t).map fun x _ => x
  | k + 1, Γ, .prim op args, t =>
    match denHO G k Γ op args t with
    | some g => some g
    | none =>
      match denPrimA op t (args.mapM (synTy G Γ)) with
      | none => none
      | some ⟨ts, f⟩ =>
        match denArgs G k Γ args ts with
        | some ga => some fun ρ => f (ga ρ)
        | none =>
          match natLitsOf op with
          | some b => (denArgsU G k Γ b args ts).map fun ga ρ => f (ga ρ)
          | none => none
  | k + 1, Γ, .call fn args, t =>
    match G fn with
    | none => none
    | some s =>
      if h : s.r = t then (denArgs G k Γ args s.ps).map fun ga ρ => cast (congrArg (STy.T U.M) h) (s.fn (ga ρ))
      else none
  | k + 1, Γ, .construct ty c args, .user n =>
    if ty = n then
      match U.D n with
      | none => none
      | some d =>
        match ctorNamed d.ctors c with
        | none => none
        | some ci =>
          if args.map Prod.fst = ci.fields.map Prod.fst then
            (denArgs G k Γ (args.map Prod.snd) (ci.fields.map Prod.snd)).map fun ga ρ => ci.make (ga ρ)
          else none
    else none
  | k + 1, Γ, .field e f, t =>
    match synTy G Γ e with
    | some (.user n) =>
      match U.D n with
      | some d =>
        match d.proj with
        | some ⟨ci, un⟩ =>
          match fieldGet ci.fields f with
          | some ⟨u, get⟩ =>
            if h : u = t then
              (denE G k Γ e (.user n)).map fun ge ρ => cast (congrArg (STy.T U.M) h) (get (un (ge ρ)))
            else none
          | none => none
        | none => none
      | none => none
    | _ => none
  | _ + 1, _, _, _ => none

/-- A primitive that takes a function, given as a lambda (`under1`,
`under2`: its body in the context `Γ ++ params`, as the evaluator runs it). -/
def denHO (G : Fns U) : Nat → (Γ : Cx) → Prim → List Expr → (t : STy) → Option (Ctx U.M Γ → (t.T U.M))
  | 0, _, _, _, _ => none
  | k + 1, Γ, op, args, t =>
    match op, args, t with
    | .list_map, [.lambda [(x, tx)] ret body, xs], .list b =>
      match ofTy tx with
      | none => none
      | some a =>
        if ofTy ret = some b then
          match denB G k (Γ ++ [(x, a)]) body b, denE G k Γ xs (.list a) with
          | some gb, some gx => some fun ρ => List.map (under1 gb ρ) (gx ρ)
          | _, _ => none
        else none
    | .list_map, [.lambda [(x, tx)] ret body, xs], .array b =>
      match ofTy tx with
      | none => none
      | some a =>
        if ofTy ret = some b then
          match denB G k (Γ ++ [(x, a)]) body b, denE G k Γ xs (.array a) with
          | some gb, some gx => some fun ρ => Array.map (under1 gb ρ) (gx ρ)
          | _, _ => none
        else none
    | .option_map, [.lambda [(x, tx)] ret body, o], .option b =>
      match ofTy tx with
      | none => none
      | some a =>
        if ofTy ret = some b then
          match denB G k (Γ ++ [(x, a)]) body b, denE G k Γ o (.option a) with
          | some gb, some go => some fun ρ => Option.map (under1 gb ρ) (go ρ)
          | _, _ => none
        else none
    | .list_filter, [.lambda [(x, tx)] ret body, xs], .list a =>
      if ofTy tx = some a ∧ ofTy ret = some .bool then
        match denB G k (Γ ++ [(x, a)]) body .bool, denE G k Γ xs (.list a) with
        | some gb, some gx => some fun ρ => List.filter (under1 gb ρ) (gx ρ)
        | _, _ => none
      else none
    | .list_filter_map, [.lambda [(x, tx)] ret body, xs], .list b =>
      match ofTy tx with
      | none => none
      | some a =>
        if ofTy ret = some (.option b) then
          match denB G k (Γ ++ [(x, a)]) body (.option b), denE G k Γ xs (.list a) with
          | some gb, some gx => some fun ρ => List.filterMap (under1 gb ρ) (gx ρ)
          | _, _ => none
        else none
    | .list_all, [xs, .lambda [(x, tx)] ret body], .bool =>
      match ofTy tx with
      | none => none
      | some a =>
        if ofTy ret = some .bool then
          match denB G k (Γ ++ [(x, a)]) body .bool, denE G k Γ xs (.list a) with
          | some gb, some gx => some fun ρ => List.all (gx ρ) (under1 gb ρ)
          | _, _ => none
        else none
    | .list_any, [xs, .lambda [(x, tx)] ret body], .bool =>
      match ofTy tx with
      | none => none
      | some a =>
        if ofTy ret = some .bool then
          match denB G k (Γ ++ [(x, a)]) body .bool, denE G k Γ xs (.list a) with
          | some gb, some gx => some fun ρ => List.any (gx ρ) (under1 gb ρ)
          | _, _ => none
        else none
    | .list_foldl, [.lambda [(x, tx), (z, tz)] ret body, init, xs], b =>
      match ofTy tz with
      | none => none
      | some a =>
        if ofTy tx = some b ∧ ofTy ret = some b then
          match denB G k (Γ ++ [(x, b), (z, a)]) body b, denE G k Γ init b, denE G k Γ xs (.list a) with
          | some gb, some gi, some gx => some fun ρ => List.foldl (under2 gb ρ) (gi ρ) (gx ρ)
          | _, _, _ => none
        else none
    | .array_foldl, [.lambda [(x, tx), (z, tz)] ret body, init, xs, st, en], b =>
      match ofTy tz with
      | none => none
      | some a =>
        if ofTy tx = some b ∧ ofTy ret = some b then
          match denB G k (Γ ++ [(x, b), (z, a)]) body b, denE G k Γ init b, denE G k Γ xs (.array a),
              denE G k Γ st .nat, denE G k Γ en .nat with
          | some gb, some gi, some gx, some gs, some ge =>
            some fun ρ => Array.foldl (under2 gb ρ) (gi ρ) (gx ρ) (gs ρ) (ge ρ)
          | _, _, _, _, _ => none
        else none
    | .array_modify, [xs, i, .lambda [(x, tx)] ret body], .array a =>
      if ofTy tx = some a ∧ ofTy ret = some a then
        match denB G k (Γ ++ [(x, a)]) body a, denE G k Γ xs (.array a), denE G k Γ i .nat with
        | some gb, some gx, some gi => some fun ρ => Array.modify (gx ρ) (gi ρ) (under1 gb ρ)
        | _, _, _ => none
      else none
    | .array_all, [xs, .lambda [(x, tx)] ret body, st, en], .bool =>
      match ofTy tx with
      | none => none
      | some a =>
        if ofTy ret = some .bool then
          match denB G k (Γ ++ [(x, a)]) body .bool, denE G k Γ xs (.array a), denE G k Γ st .nat,
              denE G k Γ en .nat with
          | some gb, some gx, some gs, some ge =>
            some fun ρ => Array.all (gx ρ) (under1 gb ρ) (gs ρ) (ge ρ)
          | _, _, _, _ => none
        else none
    | .array_any, [xs, .lambda [(x, tx)] ret body, st, en], .bool =>
      match ofTy tx with
      | none => none
      | some a =>
        if ofTy ret = some .bool then
          match denB G k (Γ ++ [(x, a)]) body .bool, denE G k Γ xs (.array a), denE G k Γ st .nat,
              denE G k Γ en .nat with
          | some gb, some gx, some gs, some ge =>
            some fun ρ => Array.any (gx ρ) (under1 gb ρ) (gs ρ) (ge ρ)
          | _, _, _, _ => none
        else none
    | _, _, _ => none

/-- Arguments at the types `ts` of an unsigned primitive of width `b`
(`natLitsOf`), all of a fixed width: a `Nat` literal among them is the
width's `ofNat` of it, as Lean's `OfNat` instance reads a numeral there and
the evaluator's arm reads the literal (`literalsAs`). -/
def denArgsU (G : Fns U) : Nat → (Γ : Cx) → Nat → List Expr → (ts : List STy) → Option (Ctx U.M Γ → Ts U.M ts)
  | 0, _, _, _, _ => none
  | _ + 1, _, _, [], [] => some fun _ => ()
  | k + 1, Γ, b, e :: es, .fixed w :: ts =>
    match e with
    | .lit (.nat n) =>
      if FW.ofU b = some w then
        (denArgsU G k Γ b es ts).map fun gs ρ => (w.ops.ofNat n, gs ρ)
      else none
    | _ =>
      match denE G k Γ e (.fixed w), denArgsU G k Γ b es ts with
      | some g, some gs => some fun ρ => (g ρ, gs ρ)
      | _, _ => none
  | _ + 1, _, _, _, _ => none

/-- Arguments at the types `ts`. -/
def denArgs (G : Fns U) : Nat → (Γ : Cx) → List Expr → (ts : List STy) → Option (Ctx U.M Γ → Ts U.M ts)
  | 0, _, _, _ => none
  | _ + 1, _, [], [] => some fun _ => ()
  | k + 1, Γ, e :: es, t :: ts =>
    match denE G k Γ e t, denArgs G k Γ es ts with
    | some g, some gs => some fun ρ => (g ρ, gs ρ)
    | _, _ => none
  | _ + 1, _, _, _ => none

/-- The Lean function a block denotes, returning type `r`: a block that
ends in a `return`, or in an `if` or a `match` whose branches do. -/
def denB (G : Fns U) : Nat → (Γ : Cx) → List Stmt → (r : STy) → Option (Ctx U.M Γ → (r.T U.M))
  | 0, _, _, _ => none
  | k + 1, Γ, [.return_ e], r =>
    match denE G k Γ e r with
    | some g => some g
    | none =>
      -- a `List` built as an `Array` (a primitive on an array keeps its kind):
      -- the evaluator converts it where it is returned (`coerce`), and the
      -- transcription prints the `Array.toList`
      match r with
      | .list b => (denE G k Γ e (.array b)).map fun g ρ => (g ρ).toList
      | _ => none
  | k + 1, Γ, [.if_ c t e], r =>
    match denB G k Γ t r, denB G k Γ e r with
    | some gt, some ge => condIf G (fun u x => denE G k Γ x u) c gt ge
    | _, _ => none
  | k + 1, Γ, [.match_ s ty arms dflt], r =>
    match ofTy ty with
    | some (.list u) =>
      match denE G k Γ s (.list u),
          denArm G k Γ "nil" [] r arms, denArm G k Γ "cons" [("head", u), ("tail", .list u)] r arms,
          (dflt.bind fun d => denB G k Γ d r) with
      | some gs, some an, some ac, gd =>
        match pickArm an gd, pickArm ac gd with
        | some fn, some fc => some fun ρ =>
            matchList (gs ρ) (fun _ => fn () ρ) (fun h t => fc (h, t, ()) ρ)
        | _, _ => none
      | _, _, _, _ => none
    | some (.option u) =>
      match denE G k Γ s (.option u),
          denArm G k Γ "none" [] r arms, denArm G k Γ "some" [("val", u)] r arms,
          (dflt.bind fun d => denB G k Γ d r) with
      | some gs, some an, some as, gd =>
        match pickArm an gd, pickArm as gd with
        | some fn, some fs => some fun ρ =>
            matchOpt (gs ρ) (fun _ => fn () ρ) (fun a => fs (a, ()) ρ)
        | _, _ => none
      | _, _, _, _ => none
    | some (.user n) =>
      match U.D n with
      | none => none
      | some d =>
        match denE G k Γ s (.user n),
            armsFor (fun c => denArm G k Γ c.name c.fields r arms) (dflt.bind fun dd => denB G k Γ dd r) d.ctors with
        | some gs, some ga => some fun ρ => d.elim (gs ρ) (ga ρ)
        | _, _ => none
    | _ => none
  | k + 1, Γ, .let_ n ty e :: rest@(_ :: _), r =>
    match ofTy ty with
    | none => none
    | some u =>
      match denE G k Γ e u, denB G k ((n, u) :: Γ) rest r with
      | some ge, some gr => some fun ρ => gr (ge ρ, ρ)
      | _, _ => none
  -- `declare n`, then a branch each of whose paths ends by assigning `n`:
  -- lowering's form of a `let` whose value branches (Transcribe.blockText)
  | k + 1, Γ, .declare n ty :: st :: rest@(_ :: _), r =>
    match ofTy ty with
    | none => none
    | some u =>
      match denV G k Γ n [st] u, denB G k ((n, u) :: Γ) rest r with
      | some gv, some gr => some fun ρ => gr (gv ρ, ρ)
      | _, _ => none
  | _ + 1, _, _, _ => none

/-- The value a block gives the declared `n` (of type `u`): a block that ends
by assigning `n`, or in an `if` whose branches do, reading neither `n` nor a
closure (`freshE`) on the way (Transcribe.valBlockText). -/
def denV (G : Fns U) : Nat → (Γ : Cx) → String → List Stmt → (u : STy) → Option (Ctx U.M Γ → (u.T U.M))
  | 0, _, _, _, _ => none
  | k + 1, Γ, n, [.assign [(m, e)]], u =>
    if m = n ∧ freshE n e = true then denE G k Γ e u else none
  | k + 1, Γ, n, [.if_ c t e], u =>
    if freshE n c = true then
      match denV G k Γ n t u, denV G k Γ n e u with
      | some gt, some ge => condIf G (fun u x => denE G k Γ x u) c gt ge
      | _, _ => none
    else none
  | _ + 1, _, _, _, _ => none

/-- The first arm for constructor `c` (with fields `fs`): `some none` when
there is none (the default runs), `none` when it does not denote. -/
def denArm (G : Fns U) : Nat → (Γ : Cx) → (c : String) → (fs : List (String × STy)) → (r : STy) →
    List Arm → Option (Option (Ts U.M (fs.map Prod.snd) → Ctx U.M Γ → (r.T U.M)))
  | 0, _, _, _, _, _ => none
  | _ + 1, _, _, _, _, [] => some none
  | k + 1, Γ, c, fs, r, .mk c' binds body :: arms =>
    if c' = c then
      match bindCtx fs Γ binds with
      | none => none
      | some ⟨Γ', ext⟩ =>
        match denB G k Γ' body r with
        | none => none
        | some g => some (some fun x ρ => g (ext x ρ))
    else denArm G k Γ c fs r arms

end

/-- The depth the denotation of a body is given: more than any body's nesting. -/
def denDepth : Nat := 100000

/-- The Lean function a function of the IR denotes, at parameter types `ps`
and result type `r`. -/
def denFn (G : Fns U) (params : List (String × Ty)) (ret : Ty) (body : List Stmt)
    (ps : List STy) (r : STy) : Option (Ts U.M ps → (r.T U.M)) :=
  match ofParams params with
  | none => none
  | some Γ =>
    if h : Γ.map Prod.snd = ps then
      if ofTy ret = some r then
        (denB G denDepth Γ body r).map fun g x => g (cast (congrArg (Ts U.M) h.symm) x)
      else none
    else none

/-- **The per-function fact** `gen --validate` proves by the kernel: the
function `params ret body` of the IR denotes `s.fn`. -/
def FnOk (G : Fns U) (params : List (String × Ty)) (ret : Ty) (body : List Stmt) (s : FnSem U) : Prop :=
  ∃ g, denFn G params ret body s.ps s.r = some g ∧ ∀ x, s.fn x = g x

end

end Leanto.Denote

/-! ## The IR as a Lean term

`gen --validate` states `FnOk` about a function's IR itself: the value is
turned into the Lean term that builds it by derived `ToExpr` instances (no IR
printer is trusted), and added to the environment as a definition. -/

deriving instance Lean.ToExpr for Leanto.IR.Ty
deriving instance Lean.ToExpr for Leanto.IR.Lit
deriving instance Lean.ToExpr for Leanto.IR.FloatPrim
deriving instance Lean.ToExpr for Leanto.IR.TmapPrim
deriving instance Lean.ToExpr for Leanto.IR.Prim
deriving instance Lean.ToExpr for Leanto.IR.Expr, Leanto.IR.Arm, Leanto.IR.Stmt

namespace Leanto.Denote

/-- The Lean text of a key type. -/
def KTy.text : KTy → String
  | .nat => "Leanto.Denote.KTy.nat"
  | .int => "Leanto.Denote.KTy.int"
  | .string => "Leanto.Denote.KTy.string"
  | .bool => "Leanto.Denote.KTy.bool"
  | .char => "Leanto.Denote.KTy.char"
  | .fixed k => s!"(Leanto.Denote.KTy.fixed {reprStr k})"
  | .prod a b => s!"(Leanto.Denote.KTy.prod {a.text} {b.text})"

/-- The Lean text of a covered type (for the meaning `gen --validate` states;
a wrong text only makes the kernel's check fail). -/
def STy.text : STy → String
  | .nat => "Leanto.Denote.STy.nat"
  | .int => "Leanto.Denote.STy.int"
  | .bool => "Leanto.Denote.STy.bool"
  | .string => "Leanto.Denote.STy.string"
  | .unit => "Leanto.Denote.STy.unit"
  | .list t => s!"(Leanto.Denote.STy.list {t.text})"
  | .option t => s!"(Leanto.Denote.STy.option {t.text})"
  | .prod a b => s!"(Leanto.Denote.STy.prod {a.text} {b.text})"
  | .user n => s!"(Leanto.Denote.STy.user `{n})"
  | .fixed k => s!"(Leanto.Denote.STy.fixed {reprStr k})"
  | .array t => s!"(Leanto.Denote.STy.array {t.text})"
  | .float => "Leanto.Denote.STy.float"
  | .char => "Leanto.Denote.STy.char"
  | .hmap k v => s!"(Leanto.Denote.STy.hmap {k.text} {v.text})"
  | .hset k => s!"(Leanto.Denote.STy.hset {k.text})"

open Lean Elab Tactic Meta in
/-- Close a goal `a = b` with `Eq.refl a`, leaving the definitional equality to
the kernel when the declaration is added: the elaborator's `isDefEq` does not
unfold one `match`'s auxiliary matcher into another's, and the kernel does. A
goal that is not an equality, or whose sides are not definitionally equal, is
refused (by the kernel, then).

Both sides are beta-reduced first, and the proof is `Eq.refl a` at the
reduced type (`@id (a = b) (Eq.refl a)`), so the kernel compares the reduced
sides before the goal's own (which differ from them by beta alone). The denotation of a
literal is a constant function of the environment `ρ`, which depends on the
function's argument: unreduced, the literal reaches the kernel as an open
term (`(fun v _ => v) 5 ρ`), and when the sides differ the kernel, unable to
evaluate an open term as a closed one, unfolds what surrounds it, Float's
model under `Float.ofScientific` among them, past any memory a machine has
(2026-12-16, a wrong `Float` transcription in tests/validate/Mutant.lean).
Reduced, the literal is closed and a wrong side is refused at once. -/
elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  let t ← whnfR (← instantiateMVars (← g.getType))
  let some (_, a, b) := t.eq? | throwError "kernel_rfl: the goal is not an equality"
  let a ← Core.betaReduce a
  let b ← Core.betaReduce b
  -- `@id (a = b) (Eq.refl a)`: the kernel compares the reduced sides first
  g.assign (← mkExpectedTypeHint (← mkEqRefl a) (← mkEq a b))
  replaceMainGoal []

end Leanto.Denote
