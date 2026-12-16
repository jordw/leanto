import Leanto.IR
import Leanto.IR.Value

/-!
# The IR's types, checked (one typing invariant for every backend)

A decidable check that a function of the plain IR is well typed: every
expression has a type, and every primitive is given operands of the types its
signature names (`primSig`). It does not assume that lowering is well typed:
a function it rejects is not counted, and the reason says where.

The check follows the evaluator (Leanto/IR/Eval.lean), not Lean: a value's
type is what the evaluator holds, and the places where the evaluator changes a
value's kind are rules of their own, not slack:

* `coerce` (a `let`, a `var`, a call's arguments, a body's result): a `Nat`
  becomes a `UIntN` or `IntN`, an `Int` an `IntN`, a `List` an `Array` and
  back, by the declared type's outer constructor (`coerceOk`);
* a fixed-width primitive's numeric literal operands (`literalsAs`): a
  literal `Nat` at a `UIntN`/`IntN` operand (`litOperand`);
* nowhere else: a constructor's fields, an assignment, a `match` binder and a
  primitive's other operands take a value of their type as it is.

Type parameters are rigid: a generic function's body is checked with each
`.var` a type of its own, so the guarantee holds for every instantiation.

`HasTy` (Correctness/Eval/Typing.lean) is what a type means of a value; the
theorem that a checked program's calls give values of their types, and give
each primitive operands of its operand types, is proved there.
-/

namespace Leanto.IR.Typing

open Leanto.IR
open Lean (Name)

/-! ## Types -/

mutual
/-- `t` with each type parameter replaced by `σ`'s type for it. -/
def _root_.Leanto.IR.Ty.subst (σ : List (String × Ty)) : Ty → Ty
  | .list t => .list (Leanto.IR.Ty.subst σ t)
  | .array t => .array (Leanto.IR.Ty.subst σ t)
  | .option t => .option (Leanto.IR.Ty.subst σ t)
  | .except e a => .except (Leanto.IR.Ty.subst σ e) (Leanto.IR.Ty.subst σ a)
  | .prod a b => .prod (Leanto.IR.Ty.subst σ a) (Leanto.IR.Ty.subst σ b)
  | .map k v => .map (Leanto.IR.Ty.subst σ k) (Leanto.IR.Ty.subst σ v)
  | .tmap k v => .tmap (Leanto.IR.Ty.subst σ k) (Leanto.IR.Ty.subst σ v)
  | .fn as r => .fn (Leanto.IR.Ty.substs σ as) (Leanto.IR.Ty.subst σ r)
  | .named n as => .named n (Leanto.IR.Ty.substs σ as)
  | .var n => (σ.lookup n).getD (.var n)
  | t => t

def _root_.Leanto.IR.Ty.substs (σ : List (String × Ty)) : List Ty → List Ty
  | [] => []
  | t :: ts => Leanto.IR.Ty.subst σ t :: Leanto.IR.Ty.substs σ ts
end

mutual
/-- Whether a type mentions a type parameter. -/
def _root_.Leanto.IR.Ty.hasVar : Ty → Bool
  | .var _ => true
  | .list t | .array t | .option t => Leanto.IR.Ty.hasVar t
  | .except a b | .prod a b | .map a b | .tmap a b => Leanto.IR.Ty.hasVar a || Leanto.IR.Ty.hasVar b
  | .fn as r => tysHaveVar as || Leanto.IR.Ty.hasVar r
  | .named _ as => tysHaveVar as
  | _ => false

def tysHaveVar : List Ty → Bool
  | [] => false
  | t :: ts => Leanto.IR.Ty.hasVar t || tysHaveVar ts
end

mutual
/-- Whether every type parameter `t` mentions is one of `ps`. -/
def _root_.Leanto.IR.Ty.varsIn (ps : List String) : Ty → Bool
  | .var n => ps.contains n
  | .list t | .array t | .option t => Leanto.IR.Ty.varsIn ps t
  | .except a b | .prod a b | .map a b | .tmap a b => Leanto.IR.Ty.varsIn ps a && Leanto.IR.Ty.varsIn ps b
  | .fn as r => Leanto.IR.Ty.varsIns ps as && Leanto.IR.Ty.varsIn ps r
  | .named _ as => Leanto.IR.Ty.varsIns ps as
  | _ => true

def _root_.Leanto.IR.Ty.varsIns (ps : List String) : List Ty → Bool
  | [] => true
  | t :: ts => Leanto.IR.Ty.varsIn ps t && Leanto.IR.Ty.varsIns ps ts
end

mutual
/-- Extend `σ` so that `p` (with type parameters) is `t`, if it can be. -/
def unify (σ : List (String × Ty)) : Ty → Ty → Option (List (String × Ty))
  | .var n, t =>
    match σ.lookup n with
    | some u => if u == t then some σ else none
    | none => some ((n, t) :: σ)
  | .list p, .list t | .array p, .array t | .option p, .option t => unify σ p t
  | .except p q, .except s t | .prod p q, .prod s t | .map p q, .map s t
  | .tmap p q, .tmap s t => (unify σ p s).bind (unify · q t)
  | .fn ps r, .fn ts u => (unifys σ ps ts).bind (unify · r u)
  | .named n ps, .named m ts => if n == m then unifys σ ps ts else none
  | p, t => if p == t then some σ else none

def unifys (σ : List (String × Ty)) : List Ty → List Ty → Option (List (String × Ty))
  | [], [] => some σ
  | p :: ps, t :: ts => (unify σ p t).bind (unifys · ps ts)
  | _, _ => none
end

/-- The widths the evaluator has operations for. -/
def isWidth (b : Nat) : Bool := b == 8 || b == 16 || b == 32 || b == 64

mutual
/-- Structural equality of types, the one the check compares with: unlike
the derived `==`, it is proved to be equality
(Correctness/Eval/TypingEq.lean). -/
def _root_.Leanto.IR.Ty.eqb : Ty → Ty → Bool
  | .nat, .nat | .int, .int | .bool, .bool | .string, .string | .unit, .unit | .float, .float
  | .char, .char | .index, .index | .strBuf, .strBuf => true
  | .uint a, .uint b | .sint a, .sint b => a == b
  | .list a, .list b | .array a, .array b | .option a, .option b => Leanto.IR.Ty.eqb a b
  | .except a b, .except c d | .prod a b, .prod c d | .map a b, .map c d | .tmap a b, .tmap c d =>
    Leanto.IR.Ty.eqb a c && Leanto.IR.Ty.eqb b d
  | .fn as r, .fn bs s => Leanto.IR.Ty.eqbs as bs && Leanto.IR.Ty.eqb r s
  | .named n as, .named m bs => decide (n = m) && Leanto.IR.Ty.eqbs as bs
  | .var a, .var b => a == b
  | .bounded a, .bounded b => a == b
  | _, _ => false
def _root_.Leanto.IR.Ty.eqbs : List Ty → List Ty → Bool
  | [], [] => true
  | a :: as, b :: bs => Leanto.IR.Ty.eqb a b && Leanto.IR.Ty.eqbs as bs
  | _, _ => false
end


/-- A value of type `s` passes `coerce t` as a value of `t` (under `σ`): the
same type, or the conversions `coerce` makes by `t`'s outer constructor. -/
def coerceOk (σ : List (String × Ty)) (s t : Ty) : Bool :=
  Ty.eqb s (t.subst σ) ||
  match t, s with
  | .uint b, .nat => isWidth b
  | .sint b, .nat | .sint b, .int => isWidth b
  | .array u, .list v => Ty.eqb v (u.subst σ)
  | .list u, .array v => Ty.eqb v (u.subst σ)
  | _, _ => false

mutual
/-- A type, as Lean would write it (for the reasons a check gives). -/
def _root_.Leanto.IR.Ty.text : Ty → String
  | .nat => "Nat" | .int => "Int" | .bool => "Bool" | .string => "String" | .unit => "Unit"
  | .float => "Float" | .char => "Char" | .index => "index" | .strBuf => "strBuf"
  | .uint b => s!"UInt{b}" | .sint b => s!"Int{b}"
  | .bounded s => if s then "Int53" else "Nat53"
  | .list t => s!"List {Leanto.IR.Ty.text t}" | .array t => s!"Array {Leanto.IR.Ty.text t}"
  | .option t => s!"Option {Leanto.IR.Ty.text t}"
  | .except e a => s!"Except ({Leanto.IR.Ty.text e}) ({Leanto.IR.Ty.text a})"
  | .prod a b => s!"({Leanto.IR.Ty.text a} × {Leanto.IR.Ty.text b})"
  | .map k v => s!"HashMap ({Leanto.IR.Ty.text k}) ({Leanto.IR.Ty.text v})"
  | .tmap k v => s!"TreeMap ({Leanto.IR.Ty.text k}) ({Leanto.IR.Ty.text v})"
  | .fn as r => s!"({tysText' as} → {Leanto.IR.Ty.text r})"
  | .named n [] => n.toString
  | .named n as => s!"{n} {tysText' as}"
  | .var n => n

def tysText' : List Ty → String
  | [] => ""
  | [t] => Leanto.IR.Ty.text t
  | t :: ts => s!"{Leanto.IR.Ty.text t}, {tysText' ts}"
end

def tysText (ts : List (Option Ty)) : String :=
  ", ".intercalate (ts.map fun | some t => t.text | none => "?")

/-! ## The program's declarations -/

/-- What the check reads of a program: its functions' signatures and its
types' declarations. -/
structure Env where
  fns : Std.HashMap Name FnDecl := {}
  types : Std.HashMap Name TypeDecl := {}

def Env.ofModules (mods : Array Module) : Env :=
  { fns := mods.foldl (init := {}) fun acc m => m.fns.foldl (init := acc) fun acc f => acc.insert f.name f
    types := mods.foldl (init := {}) fun acc m => m.types.foldl (init := acc) fun acc t => acc.insert t.name t }

/-- The fields constructor `c` of `t` has, at their types (`t`'s parameters
replaced): the builtin types by their Lean constructors, as `ctorOf` names
them. -/
def ctorFields (E : Env) (t : Ty) (c : String) : Option (List (String × Ty)) :=
  match t, c with
  | .option a, "some" => some [("val", a)]
  | .option _, "none" => some []
  | .list a, "cons" => some [("head", a), ("tail", .list a)]
  | .list _, "nil" => some []
  | .except e _, "error" => some [("error", e)]
  | .except _ a, "ok" => some [("ok", a)]
  | .prod a b, "mk" => some [("fst", a), ("snd", b)]
  | .bool, "true" | .bool, "false" => some []
  | .named n as, c =>
    match E.types[n]? with
    | some (.struct _ ps fs) =>
      if as.length == ps.length then some (fs.map fun f => (f.name, f.ty.subst (ps.zip as))) else none
    | some (.enum _ cs _) => if cs.contains c then some [] else none
    | some (.union _ ps cs) =>
      if as.length == ps.length then
        (cs.find? (·.name == c)).map fun k => k.fields.map fun f => (f.name, f.ty.subst (ps.zip as))
      else none
    | none => none
  | _, _ => none

/-! ## Primitives -/

/-- A sequence's kind: a `List` or an `Array`. -/
inductive SeqK where
  | list
  | array
  deriving DecidableEq, Repr

/-- The sequence type of kind `k` with elements of type `a`. -/
def SeqK.ty : SeqK → Ty → Ty
  | .list, a => .list a
  | .array, a => .array a

/-- The kind `list_append` returns: an `Array` only of two `Array`s (`seqVal (arr1 && arr2)`). -/
def SeqK.both : SeqK → SeqK → SeqK
  | .array, .array => .array
  | _, _ => .list

/-- A sequence type: its element type, and its kind. -/
def seqK : Ty → Option (Ty × SeqK)
  | .list a => some (a, .list)
  | .array a => some (a, .array)
  | _ => none

/-! ## Primitive signatures

`Sig op ts r`: the primitive `op` takes operands of types `ts` and returns a
value of type `r`. Each constructor is one rule; `primSig`, the check's
inference, returns a signature with the rule it used (`PSig`), so a signature
the check accepts is one of these by construction. The evaluator keeps them:
Correctness/Eval/TypingPrims.lean. -/

/-- The signature of a primitive whose operand and result types are fixed. -/
def fixedSig : Prim → Option (List Ty × Ty)
  | .bool_and | .bool_or | .bool_eq => some ([.bool, .bool], .bool)
  | .bool_not => some ([.bool], .bool)
  | .nat_add | .nat_sub | .nat_mul | .nat_div | .nat_mod | .nat_pow | .nat_land | .nat_lor
  | .nat_xor | .nat_shl | .nat_shr | .nat_max | .nat_min => some ([.nat, .nat], .nat)
  | .nat_eq | .nat_lt | .nat_le => some ([.nat, .nat], .bool)
  | .nat_repr => some ([.nat], .string)
  | .int_add | .int_sub | .int_mul | .int_div | .int_mod => some ([.int, .int], .int)
  | .int_eq | .int_lt | .int_le => some ([.int, .int], .bool)
  | .int_neg => some ([.int], .int)
  | .int_of_nat => some ([.nat], .int)
  | .int_to_nat | .int_nat_abs => some ([.int], .nat)
  | .int_repr => some ([.int], .string)
  | .n53_lit | .n53_of_nat => some ([.nat], .bounded false)
  | .n53_to_nat => some ([.bounded false], .nat)
  | .n53_to_i53 => some ([.bounded false], .bounded true)
  | .n53_add | .n53_sub | .n53_mul | .n53_div | .n53_mod | .n53_min | .n53_max =>
    some ([.bounded false, .bounded false], .bounded false)
  | .n53_eq | .n53_lt | .n53_le => some ([.bounded false, .bounded false], .bool)
  | .i53_lit | .i53_of_int => some ([.int], .bounded true)
  | .i53_of_nat => some ([.nat], .bounded true)
  | .i53_to_int => some ([.bounded true], .int)
  | .i53_to_n53 => some ([.bounded true], .bounded false)
  | .i53_neg => some ([.bounded true], .bounded true)
  | .i53_add | .i53_sub | .i53_mul | .i53_div | .i53_mod | .i53_min | .i53_max =>
    some ([.bounded true, .bounded true], .bounded true)
  | .i53_eq | .i53_lt | .i53_le => some ([.bounded true, .bounded true], .bool)
  | .index_zero => some ([], .index)
  | .index_add => some ([.index, .index], .index)
  | .index_lt => some ([.index, .index], .bool)
  | .char_of_nat => some ([.nat], .char)
  | .char_to_nat => some ([.char], .nat)
  | .char_val => some ([.char], .uint 32)
  | .char_eq | .char_lt | .char_le => some ([.char, .char], .bool)
  | .string_append => some ([.string, .string], .string)
  | .string_length | .string_utf8_size => some ([.string], .nat)
  | .string_eq | .string_lt => some ([.string, .string], .bool)
  | .string_intercalate => some ([.string, .list .string], .string)
  | .string_to_list => some ([.string], .list .char)
  | .string_of_list => some ([.list .char], .string)
  | .string_push => some ([.string, .char], .string)
  | .string_singleton => some ([.char], .string)
  | .string_split_on => some ([.string, .string], .list .string)
  | .string_contains => some ([.string, .string], .bool)
  | .string_replace => some ([.string, .string, .string], .string)
  | .string_get => some ([.string, .nat], .char)
  | .string_extract => some ([.string, .nat, .nat], .string)
  | .string_is_valid => some ([.string, .nat], .bool)
  | .string_to_utf8 => some ([.string], .array (.uint 8))
  | .string_find => some ([.string, .fn [.char] .bool, .nat], .option .nat)
  | .string_find_str => some ([.string, .string, .nat], .option .nat)
  | .list_range => some ([.nat], .list .nat)
  | .float p =>
    match p with
    | .add | .sub | .mul | .div | .pow | .min | .max => some ([.float, .float], .float)
    | .neg | .abs | .sqrt | .floor | .ceil | .round => some ([.float], .float)
    | .eq | .lt | .le => some ([.float, .float], .bool)
    | .is_nan | .is_inf | .is_finite => some ([.float], .bool)
    | .to_string => some ([.float], .string)
    | .of_nat => some ([.nat], .float)
    | .of_scientific => some ([.nat, .bool, .nat], .float)
    | .of_int => some ([.int], .float)
    | .to_bits => some ([.float], .uint 64)
    | .of_bits => some ([.uint 64], .float)
    | .to_uint8 => some ([.float], .uint 8) | .to_uint16 => some ([.float], .uint 16)
    | .to_uint32 => some ([.float], .uint 32) | .to_uint64 => some ([.float], .uint 64)
    | .to_int8 => some ([.float], .sint 8) | .to_int16 => some ([.float], .sint 16)
    | .to_int32 => some ([.float], .sint 32) | .to_int64 => some ([.float], .sint 64)
    | .from_uint8 => some ([.uint 8], .float) | .from_uint16 => some ([.uint 16], .float)
    | .from_uint32 => some ([.uint 32], .float) | .from_uint64 => some ([.uint 64], .float)
    | .from_int8 => some ([.sint 8], .float) | .from_int16 => some ([.sint 16], .float)
    | .from_int32 => some ([.sint 32], .float) | .from_int64 => some ([.sint 64], .float)
  | _ => none

/-- The signature of `UInt{b}` operation `o`, at a width `b`. -/
def uSigW (b : Nat) (o : String) : Option (List Ty × Ty) :=
  let t := Ty.uint b
  if ["add", "sub", "mul", "div", "mod", "and", "or", "xor", "shl", "shr"].contains o then some ([t, t], t)
  else if ["eq", "lt", "le"].contains o then some ([t, t], .bool)
  else if o == "not" then some ([t], t)
  else if o == "to_nat" then some ([t], .nat)
  else if o == "of_nat" then some ([.nat], t)
  else if o == "to_sint8" then some ([t], .sint 8) else if o == "to_sint16" then some ([t], .sint 16)
  else if o == "to_sint32" then some ([t], .sint 32) else if o == "to_sint64" then some ([t], .sint 64)
  else none

/-- The signature of `UInt{b}` operation `o`. -/
def uSig (b : Nat) (o : String) : Option (List Ty × Ty) :=
  if isWidth b then uSigW b o else none

/-- The signature of `Int{b}` operation `o`, at a width `b`. -/
def sSigW (b : Nat) (o : String) : Option (List Ty × Ty) :=
  let t := Ty.sint b
  if ["add", "sub", "mul", "div", "mod", "and", "or", "xor", "shl", "shr"].contains o then some ([t, t], t)
  else if ["eq", "lt", "le"].contains o then some ([t, t], .bool)
  else if ["neg", "abs", "not"].contains o then some ([t], t)
  else if o == "pow" then some ([t, .nat], t)
  else if o == "to_int" then some ([t], .int)
  else if o == "to_nat" then some ([t], .nat)
  else if o == "of_nat" then some ([.nat], t)
  else if o == "of_int" then some ([.int], t)
  else if o == "of_bool" then some ([.bool], t)
  else if o == "to_uint" then some ([t], .uint b)
  else if o == "of_uint" then some ([.uint b], t)
  else if o == "to_sint8" then some ([t], .sint 8) else if o == "to_sint16" then some ([t], .sint 16)
  else if o == "to_sint32" then some ([t], .sint 32) else if o == "to_sint64" then some ([t], .sint 64)
  else none

/-- The signature of `Int{b}` operation `o`. -/
def sSig (b : Nat) (o : String) : Option (List Ty × Ty) :=
  if isWidth b then sSigW b o else none

/-- A `HashMap`/`HashSet` key type whose keys the typing theorem covers:
scalars a key holds as themselves, and pairs of them
(Correctness/Eval/TypingMapKey.lean). -/
def keyTy : Ty → Bool
  | .nat | .int | .uint _ | .sint _ | .bool | .string | .char | .bounded _ => true
  | .prod a b => keyTy a && keyTy b
  | _ => false

/-- The rules: primitive `op` takes operands of types `ts` and returns an `r`. -/
inductive Sig : Prim → List Ty → Ty → Prop where
  | fixed {op : Prim} {ts : List Ty} {r : Ty} : fixedSig op = some (ts, r) → Sig op ts r
  | uint {b : Nat} {o : String} {ts : List Ty} {r : Ty} : uSig b o = some (ts, r) → Sig (.uint b o) ts r
  | sint {b : Nat} {o : String} {ts : List Ty} {r : Ty} : sSig b o = some (ts, r) → Sig (.sint b o) ts r
  -- `panic` returns its default, `panic_unless` its value
  | panic (a : Ty) : Sig .panic [.string, a] a
  | panicUnless (a : Ty) : Sig .panic_unless [.bool, .string, a] a
  | enumEq (n : Lean.Name) : Sig .enum_eq [.named n [], .named n []] .bool
  -- a loop's cursor
  | listDone (k : SeqK) (a : Ty) : Sig .list_done [k.ty a, .index] .bool
  | listAt (k : SeqK) (a : Ty) : Sig .list_at [k.ty a, .index] a
  -- List: a list primitive reads either kind and returns its first sequence's
  | listNil (a : Ty) : Sig .list_nil [] (.list a)
  | listCons (k : SeqK) (a : Ty) : Sig .list_cons [a, k.ty a] (k.ty a)
  | listLength (k : SeqK) (a : Ty) : Sig .list_length [k.ty a] .nat
  | listIsEmpty (k : SeqK) (a : Ty) : Sig .list_is_empty [k.ty a] .bool
  | listReverse (k : SeqK) (a : Ty) : Sig .list_reverse [k.ty a] (k.ty a)
  | listAppend (k k' : SeqK) (a : Ty) : Sig .list_append [k.ty a, k'.ty a] ((k.both k').ty a)
  | listHead (k : SeqK) (a : Ty) : Sig .list_head [k.ty a] (.option a)
  | listHeadBoxed (k : SeqK) (a : Ty) : Sig .list_head_boxed [k.ty a] (.option a)
  | listLast (k : SeqK) (a : Ty) : Sig .list_last [k.ty a] (.option a)
  | listLastBoxed (k : SeqK) (a : Ty) : Sig .list_last_boxed [k.ty a] (.option a)
  | listHeadD (k : SeqK) (a : Ty) : Sig .list_head_d [k.ty a, a] a
  /-- `xs[i]!`: past the end, the `Inhabited` dictionary's `default`. -/
  | listGetBang (k : SeqK) (a : Ty) : Sig .list_get_bang [.named ``Inhabited [a], k.ty a, .nat] a
  | listTake (k : SeqK) (a : Ty) : Sig .list_take [.nat, k.ty a] (k.ty a)
  | listDropn (k : SeqK) (a : Ty) : Sig .list_dropn [.nat, k.ty a] (k.ty a)
  | listReplicate (a : Ty) : Sig .list_replicate [.nat, a] (.list a)
  | listZip (k k' : SeqK) (a b : Ty) : Sig .list_zip [k.ty a, k'.ty b] (.list (.prod a b))
  | listZipIdx (k : SeqK) (a : Ty) : Sig .list_zip_idx [k.ty a, .nat] (k.ty (.prod a .nat))
  | listEraseIdx (k : SeqK) (a : Ty) : Sig .list_erase_idx [k.ty a, .nat] (k.ty a)
  | listContains (k : SeqK) (a : Ty) : Sig .list_contains [k.ty a, a] .bool
  | listElem (k : SeqK) (a : Ty) : Sig .list_elem [a, k.ty a] .bool
  /-- A sum of `Nat`s. Not of `Int`s: the evaluator returns `.nat 0` for an
  empty sum, whatever the elements' type. -/
  | listSumNat (k : SeqK) : Sig .list_sum [k.ty .nat] .nat
  | listMap (k : SeqK) (a b : Ty) : Sig .list_map [.fn [a] b, k.ty a] (k.ty b)
  | listMapIdx (k : SeqK) (a b : Ty) : Sig .list_map_idx [.fn [.nat, a] b, k.ty a] (k.ty b)
  | listFilter (k : SeqK) (a : Ty) : Sig .list_filter [.fn [a] .bool, k.ty a] (k.ty a)
  | listFilterMap (k : SeqK) (a b : Ty) : Sig .list_filter_map [.fn [a] (.option b), k.ty a] (k.ty b)
  | listFilterMapBoxed (k : SeqK) (a b : Ty) :
      Sig .list_filter_map_boxed [.fn [a] (.option b), k.ty a] (k.ty b)
  | listFoldl (k : SeqK) (a b : Ty) : Sig .list_foldl [.fn [b, a] b, b, k.ty a] b
  | listFoldr (k : SeqK) (a b : Ty) : Sig .list_foldr [.fn [a, b] b, b, k.ty a] b
  | listAll (k : SeqK) (a : Ty) : Sig .list_all [k.ty a, .fn [a] .bool] .bool
  | listAny (k : SeqK) (a : Ty) : Sig .list_any [k.ty a, .fn [a] .bool] .bool
  | listFind (k : SeqK) (a : Ty) : Sig .list_find [.fn [a] .bool, k.ty a] (.option a)
  | listFindBoxed (k : SeqK) (a : Ty) : Sig .list_find_boxed [.fn [a] .bool, k.ty a] (.option a)
  | listPartition (k : SeqK) (a : Ty) :
      Sig .list_partition [.fn [a] .bool, k.ty a] (.prod (k.ty a) (k.ty a))
  | listZipWith (k k' : SeqK) (a b c : Ty) : Sig .list_zip_with [.fn [a, b] c, k.ty a, k'.ty b] (k.ty c)
  | listMergeSort (k : SeqK) (a : Ty) : Sig .list_merge_sort [k.ty a, .fn [a, a] .bool] (k.ty a)
  -- Option, Except, Prod
  | optionNone (a : Ty) : Sig .option_none [] (.option a)
  | optionSome (a : Ty) : Sig .option_some [a] (.option a)
  | optionSomeBoxed (a : Ty) : Sig .option_some_boxed [a] (.option a)
  | optionIsSome (a : Ty) : Sig .option_is_some [.option a] .bool
  | optionIsNone (a : Ty) : Sig .option_is_none [.option a] .bool
  | optionGetD (a : Ty) : Sig .option_get_d [.option a, a] a
  | optionGetDBoxed (a : Ty) : Sig .option_get_d_boxed [.option a, a] a
  | optionMap (a b : Ty) : Sig .option_map [.fn [a] b, .option a] (.option b)
  | optionMapBoxedBoth (a b : Ty) : Sig .option_map_boxed_both [.fn [a] b, .option a] (.option b)
  | optionMapBoxedIn (a b : Ty) : Sig .option_map_boxed_in [.fn [a] b, .option a] (.option b)
  | optionMapBoxedOut (a b : Ty) : Sig .option_map_boxed_out [.fn [a] b, .option a] (.option b)
  | exceptOk (e a : Ty) : Sig .except_ok [a] (.except e a)
  | exceptError (e a : Ty) : Sig .except_error [e] (.except e a)
  | prodMk (a b : Ty) : Sig .prod_mk [a, b] (.prod a b)
  | prodFst (a b : Ty) : Sig .prod_fst [.prod a b] a
  | prodSnd (a b : Ty) : Sig .prod_snd [.prod a b] b
  -- Array
  | arrayEmpty (a : Ty) : Sig .array_empty [] (.array a)
  -- `array_size`, `array_get`, `array_get_d` read either kind (`arrayOf`)
  | arraySize (k : SeqK) (a : Ty) : Sig .array_size [k.ty a] .nat
  | arrayPush (a : Ty) : Sig .array_push [.array a, a] (.array a)
  | arrayGet (k : SeqK) (a : Ty) : Sig .array_get [k.ty a, .nat] a
  | arrayGetD (k : SeqK) (a : Ty) : Sig .array_get_d [k.ty a, .nat, a] a
  | arraySet (a : Ty) : Sig .array_set [.array a, .nat, a] (.array a)
  | arrayModify (a : Ty) : Sig .array_modify [.array a, .nat, .fn [a] a] (.array a)
  | arrayExtract (a : Ty) : Sig .array_extract [.array a, .nat, .nat] (.array a)
  | arrayToList (a : Ty) : Sig .array_to_list [.array a] (.list a)
  /-- `array_to_list` converts either way: a `List` to an `Array` too (the
  `seqKinds` lowering writes `List.toArray` with it). -/
  | listToArray (a : Ty) : Sig .array_to_list [.list a] (.array a)
  | arrayFoldl (a b : Ty) : Sig .array_foldl [.fn [b, a] b, b, .array a, .nat, .nat] b
  | arrayAll (a : Ty) : Sig .array_all [.array a, .fn [a] .bool, .nat, .nat] .bool
  | arrayAny (a : Ty) : Sig .array_any [.array a, .fn [a] .bool, .nat, .nat] .bool
  | arrayFilter (a : Ty) : Sig .array_filter [.fn [a] .bool, .array a, .nat, .nat] (.array a)
  | arrayEraseIdxBang (a : Ty) : Sig .array_erase_idx_bang [.array a, .nat] (.array a)
  -- HashMap, HashSet (a set is a map to `Unit`)
  | mapEmpty (k v : Ty) : Sig .map_empty [] (.map k v)
  | mapSize (k v : Ty) : Sig .map_size [.map k v] .nat
  | mapIsEmpty (k v : Ty) : Sig .map_is_empty [.map k v] .bool
  | mapContains (k v : Ty) : Sig .map_contains [.map k v, k] .bool
  | mapGet (k v : Ty) (hk : keyTy k = true) : Sig .map_get [.map k v, k] (.option v)
  | mapGetD (k v : Ty) (hk : keyTy k = true) : Sig .map_get_d [.map k v, k, v] v
  | mapInsert (k v : Ty) (hk : keyTy k = true) : Sig .map_insert [.map k v, k, v] (.map k v)
  | mapInsertIfNew (k v : Ty) (hk : keyTy k = true) : Sig .map_insert_if_new [.map k v, k, v] (.map k v)
  | mapErase (k v : Ty) (hk : keyTy k = true) : Sig .map_erase [.map k v, k] (.map k v)
  | mapKeys (k v : Ty) : Sig .map_keys [.map k v] (.list k)
  | mapValues (k v : Ty) : Sig .map_values [.map k v] (.list v)
  | mapToList (k v : Ty) : Sig .map_to_list [.map k v] (.list (.prod k v))
  | mapGetBoxed (k v : Ty) (hk : keyTy k = true) : Sig .map_get_boxed [.map k v, k] (.option v)
  | mapGetPresent (k v : Ty) (hk : keyTy k = true) : Sig .map_get_present [.map k v, k] v
  | mapOfList (k v : Ty) (hk : keyTy k = true) : Sig .map_of_list [.list (.prod k v)] (.map k v)
  | mapInsertMany (k v : Ty) (hk : keyTy k = true) : Sig .map_insert_many [.map k v, .list (.prod k v)] (.map k v)
  | mapUnion (k v : Ty) (hk : keyTy k = true) : Sig .map_union [.map k v, .map k v] (.map k v)
  | mapInter (k v : Ty) : Sig .map_inter [.map k v, .map k v] (.map k v)
  | mapDiff (k v : Ty) : Sig .map_diff [.map k v, .map k v] (.map k v)
  | mapAlter (k v : Ty) (hk : keyTy k = true) : Sig .map_alter [.map k v, k, .fn [.option v] (.option v)] (.map k v)
  | mapAlterBoxed (k v : Ty) (hk : keyTy k = true) : Sig .map_alter_boxed [.map k v, k, .fn [.option v] (.option v)] (.map k v)
  | mapModify (k v : Ty) (hk : keyTy k = true) : Sig .map_modify [.map k v, k, .fn [v] v] (.map k v)
  | mapFilter (k v : Ty) : Sig .map_filter [.fn [k, v] .bool, .map k v] (.map k v)
  | mapAll (k v : Ty) : Sig .map_all [.map k v, .fn [k, v] .bool] .bool
  | mapAny (k v : Ty) : Sig .map_any [.map k v, .fn [k, v] .bool] .bool
  | setOfList (k : Ty) (hk : keyTy k = true) : Sig .set_of_list [.list k] (.map k .unit)
  | setInsertMany (k : Ty) (hk : keyTy k = true) : Sig .set_insert_many [.map k .unit, .list k] (.map k .unit)
  | setEq (k : Ty) : Sig .set_eq [.map k .unit, .map k .unit] .bool
  | setFilter (k : Ty) : Sig .set_filter [.fn [k] .bool, .map k .unit] (.map k .unit)
  | setAll (k : Ty) : Sig .set_all [.map k .unit, .fn [k] .bool] .bool
  | setAny (k : Ty) : Sig .set_any [.map k .unit, .fn [k] .bool] .bool
  -- TreeMap, TreeSet (the kind literal first where it has one)
  | tmapEmpty (k v : Ty) : Sig (.tmap .empty) [.string] (.tmap k v)
  | tmapInsert (k v : Ty) : Sig (.tmap .insert) [.tmap k v, k, v] (.tmap k v)
  | tmapErase (k v : Ty) : Sig (.tmap .erase) [.tmap k v, k] (.tmap k v)
  | tmapGet (k v : Ty) : Sig (.tmap .get) [.tmap k v, k] (.option v)
  | tmapGetD (k v : Ty) : Sig (.tmap .get_d) [.tmap k v, k, v] v
  | tmapContains (k v : Ty) : Sig (.tmap .contains) [.tmap k v, k] .bool
  | tmapSize (k v : Ty) : Sig (.tmap .size) [.tmap k v] .nat
  | tmapIsEmpty (k v : Ty) : Sig (.tmap .is_empty) [.tmap k v] .bool
  | tmapToList (k v : Ty) : Sig (.tmap .to_list) [.tmap k v] (.list (.prod k v))
  | tmapKeys (k v : Ty) : Sig (.tmap .keys) [.tmap k v] (.list k)
  | tmapValues (k v : Ty) : Sig (.tmap .values) [.tmap k v] (.list v)
  | tmapMinKey (k v : Ty) : Sig (.tmap .min_key) [.tmap k v] (.option k)
  | tmapMaxKey (k v : Ty) : Sig (.tmap .max_key) [.tmap k v] (.option k)
  | tmapOfList (k v : Ty) : Sig (.tmap .of_list) [.string, .list (.prod k v)] (.tmap k v)
  | tmapSetOfList (k : Ty) : Sig (.tmap .set_of_list) [.string, .list k] (.tmap k .unit)
  | tmapFoldl (k v b : Ty) : Sig (.tmap .foldl) [.fn [b, k, v] b, b, .tmap k v] b
  | tmapSetFoldl (k b : Ty) : Sig (.tmap .set_foldl) [.fn [b, k] b, b, .tmap k .unit] b
  | tmapFilter (k v : Ty) : Sig (.tmap .filter) [.fn [k, v] .bool, .tmap k v] (.tmap k v)
  | tmapSetFilter (k : Ty) : Sig (.tmap .set_filter) [.fn [k] .bool, .tmap k .unit] (.tmap k .unit)
  | tmapAny (k v : Ty) : Sig (.tmap .any) [.tmap k v, .fn [k, v] .bool] .bool
  | tmapAll (k v : Ty) : Sig (.tmap .all) [.tmap k v, .fn [k, v] .bool] .bool
  | tmapSetAny (k : Ty) : Sig (.tmap .set_any) [.tmap k .unit, .fn [k] .bool] .bool
  | tmapSetAll (k : Ty) : Sig (.tmap .set_all) [.tmap k .unit, .fn [k] .bool] .bool

/-- Every `HashMap` type at the top of a signature has a covered key type. -/
def mapKeysOk (ts : List Ty) : Bool :=
  ts.all fun t => match t with
    | .map k _ => keyTy k
    | _ => true

/-- The program's `Inhabited` is the structure `list_get_bang` reads: one
type parameter, one field `default` of that type. -/
def Env.inhabitedOk (E : Env) : Bool :=
  match E.types[``Inhabited]? with
  | some (.struct _ [p] [f]) =>
    match f.ty with
    | .var q => f.name == "default" && q == p
    | _ => false
  | _ => false

/-- A signature, with the rule that gives it. -/
structure PSig (op : Prim) where
  ts : List Ty
  r : Ty
  ok : Sig op ts r

/-- A signature at either sequence kind of `t`. -/
def withSeq {op : Prim} (t : Ty) (f : SeqK → Ty → Option (PSig op)) : Option (PSig op) :=
  match t with
  | .list a => f .list a
  | .array a => f .array a
  | _ => none

/-- A map rule, where its key type is a covered one (`keyTy`). -/
def keyed {op : Prim} (k : Ty) (f : keyTy k = true → PSig op) : Option (PSig op) :=
  if h : keyTy k = true then some (f h) else none

/-- The signature of `op` at operands of the types inferred without an expected
type (`as`: `none` where that does not infer one), and the type expected of
its value (`exp`): what lets `[]`, `none` and `∅` have a type. -/
def primSig (op : Prim) (exp : Option Ty) (as : List (Option Ty)) : Option (PSig op) :=
  match op, as, exp with
  | .panic, [_, some a], _ => some ⟨_, _, .panic a⟩
  | .panic, _, some a => some ⟨_, _, .panic a⟩
  | .panic_unless, [_, _, some a], _ => some ⟨_, _, .panicUnless a⟩
  | .panic_unless, _, some a => some ⟨_, _, .panicUnless a⟩
  | .enum_eq, [some (.named n []), _], _ | .enum_eq, [_, some (.named n [])], _ => some ⟨_, _, .enumEq n⟩
  | .list_done, [some t, _], _ => withSeq t fun k a => some ⟨_, _, .listDone k a⟩
  | .list_at, [some t, _], _ => withSeq t fun k a => some ⟨_, _, .listAt k a⟩
  -- List
  | .list_nil, _, some (.list a) => some ⟨_, _, .listNil a⟩
  | .list_cons, [some a, some (.list _)], _ | .list_cons, [some a, none], some (.list _) =>
    some ⟨_, _, .listCons .list a⟩
  | .list_cons, [some a, some (.array _)], _ => some ⟨_, _, .listCons .array a⟩
  | .list_cons, [none, some t], _ => withSeq t fun k a => some ⟨_, _, .listCons k a⟩
  | .list_cons, [some a, none], _ => some ⟨_, _, .listCons .list a⟩
  | .list_cons, _, some (.list a) => some ⟨_, _, .listCons .list a⟩
  | .list_length, [some t], _ => withSeq t fun k a => some ⟨_, _, .listLength k a⟩
  | .list_is_empty, [some t], _ => withSeq t fun k a => some ⟨_, _, .listIsEmpty k a⟩
  | .list_reverse, [some t], _ => withSeq t fun k a => some ⟨_, _, .listReverse k a⟩
  | .list_append, [some s, some t], _ =>
    match seqK s, seqK t with
    | some (a, k), some (_, k') => some ⟨_, _, .listAppend k k' a⟩
    | _, _ => none
  | .list_append, [some (.list a), none], _ | .list_append, [none, some (.list a)], _ =>
    some ⟨_, _, .listAppend .list .list a⟩
  | .list_append, _, some (.list a) => some ⟨_, _, .listAppend .list .list a⟩
  | .list_head, [some t], _ => withSeq t fun k a => some ⟨_, _, .listHead k a⟩
  | .list_head_boxed, [some t], _ => withSeq t fun k a => some ⟨_, _, .listHeadBoxed k a⟩
  | .list_last, [some t], _ => withSeq t fun k a => some ⟨_, _, .listLast k a⟩
  | .list_last_boxed, [some t], _ => withSeq t fun k a => some ⟨_, _, .listLastBoxed k a⟩
  | .list_head_d, [some t, _], _ => withSeq t fun k a => some ⟨_, _, .listHeadD k a⟩
  | .list_get_bang, [_, some t, _], _ => withSeq t fun k a => some ⟨_, _, .listGetBang k a⟩
  | .list_take, [_, some t], _ => withSeq t fun k a => some ⟨_, _, .listTake k a⟩
  | .list_dropn, [_, some t], _ => withSeq t fun k a => some ⟨_, _, .listDropn k a⟩
  | .list_replicate, [_, some a], _ => some ⟨_, _, .listReplicate a⟩
  | .list_replicate, _, some (.list a) => some ⟨_, _, .listReplicate a⟩
  | .list_zip, [some s, some t], _ =>
    match seqK s, seqK t with
    | some (a, k), some (b, k') => some ⟨_, _, .listZip k k' a b⟩
    | _, _ => none
  | .list_zip_idx, [some t, _], _ => withSeq t fun k a => some ⟨_, _, .listZipIdx k a⟩
  | .list_erase_idx, [some t, _], _ => withSeq t fun k a => some ⟨_, _, .listEraseIdx k a⟩
  | .list_contains, [some t, _], _ => withSeq t fun k a => some ⟨_, _, .listContains k a⟩
  | .list_elem, [_, some t], _ => withSeq t fun k a => some ⟨_, _, .listElem k a⟩
  | .list_sum, [some t], _ => withSeq t fun k a =>
    match a with
    | .nat => some ⟨_, _, .listSumNat k⟩
    | _ => none
  | .list_map, [some (.fn [a] b), some t], _ => withSeq t fun k _ => some ⟨_, _, .listMap k a b⟩
  | .list_map_idx, [some (.fn [.nat, a] b), some t], _ => withSeq t fun k _ => some ⟨_, _, .listMapIdx k a b⟩
  | .list_filter, [some (.fn [a] .bool), some t], _ => withSeq t fun k _ => some ⟨_, _, .listFilter k a⟩
  | .list_filter_map, [some (.fn [a] (.option b)), some t], _ =>
    withSeq t fun k _ => some ⟨_, _, .listFilterMap k a b⟩
  | .list_filter_map_boxed, [some (.fn [a] (.option b)), some t], _ =>
    withSeq t fun k _ => some ⟨_, _, .listFilterMapBoxed k a b⟩
  | .list_foldl, [some (.fn [b, a] b'), _, some t], _ =>
    if b == b' then withSeq t fun k _ => some ⟨_, _, .listFoldl k a b⟩ else none
  | .list_foldr, [some (.fn [a, b] b'), _, some t], _ =>
    if b == b' then withSeq t fun k _ => some ⟨_, _, .listFoldr k a b⟩ else none
  | .list_all, [some t, _], _ => withSeq t fun k a => some ⟨_, _, .listAll k a⟩
  | .list_any, [some t, _], _ => withSeq t fun k a => some ⟨_, _, .listAny k a⟩
  | .list_find, [some (.fn [a] .bool), some t], _ => withSeq t fun k _ => some ⟨_, _, .listFind k a⟩
  | .list_find_boxed, [some (.fn [a] .bool), some t], _ =>
    withSeq t fun k _ => some ⟨_, _, .listFindBoxed k a⟩
  | .list_partition, [some (.fn [a] .bool), some t], _ =>
    withSeq t fun k _ => some ⟨_, _, .listPartition k a⟩
  | .list_zip_with, [some (.fn [a, b] c), some s, some t], _ =>
    match seqK s, seqK t with
    | some (_, k), some (_, k') => some ⟨_, _, .listZipWith k k' a b c⟩
    | _, _ => none
  | .list_merge_sort, [some t, _], _ => withSeq t fun k a => some ⟨_, _, .listMergeSort k a⟩
  -- Option, Except, Prod
  | .option_none, _, some (.option a) => some ⟨_, _, .optionNone a⟩
  | .option_some, [some a], _ | .option_some, _, some (.option a) => some ⟨_, _, .optionSome a⟩
  | .option_some_boxed, [some a], _ | .option_some_boxed, _, some (.option a) =>
    some ⟨_, _, .optionSomeBoxed a⟩
  | .option_is_some, [some (.option a)], _ => some ⟨_, _, .optionIsSome a⟩
  | .option_is_none, [some (.option a)], _ => some ⟨_, _, .optionIsNone a⟩
  | .option_get_d, [some (.option a), _], _ => some ⟨_, _, .optionGetD a⟩
  | .option_get_d_boxed, [some (.option a), _], _ => some ⟨_, _, .optionGetDBoxed a⟩
  | .option_map, [some (.fn [a] b), _], _ => some ⟨_, _, .optionMap a b⟩
  | .option_map_boxed_both, [some (.fn [a] b), _], _ => some ⟨_, _, .optionMapBoxedBoth a b⟩
  | .option_map_boxed_in, [some (.fn [a] b), _], _ => some ⟨_, _, .optionMapBoxedIn a b⟩
  | .option_map_boxed_out, [some (.fn [a] b), _], _ => some ⟨_, _, .optionMapBoxedOut a b⟩
  | .except_ok, _, some (.except e a) => some ⟨_, _, .exceptOk e a⟩
  | .except_error, _, some (.except e a) => some ⟨_, _, .exceptError e a⟩
  | .prod_mk, [some a, some b], _ | .prod_mk, _, some (.prod a b) => some ⟨_, _, .prodMk a b⟩
  | .prod_fst, [some (.prod a b)], _ => some ⟨_, _, .prodFst a b⟩
  | .prod_snd, [some (.prod a b)], _ => some ⟨_, _, .prodSnd a b⟩
  -- Array
  | .array_empty, _, some (.array a) => some ⟨_, _, .arrayEmpty a⟩
  | .array_size, [some t], _ => withSeq t fun k a => some ⟨_, _, .arraySize k a⟩
  | .array_push, [some (.array a), _], _ => some ⟨_, _, .arrayPush a⟩
  | .array_get, [some t, _], _ => withSeq t fun k a => some ⟨_, _, .arrayGet k a⟩
  | .array_get_d, [some t, _, _], _ => withSeq t fun k a => some ⟨_, _, .arrayGetD k a⟩
  | .array_set, [some (.array a), _, _], _ => some ⟨_, _, .arraySet a⟩
  | .array_modify, [some (.array a), _, _], _ => some ⟨_, _, .arrayModify a⟩
  | .array_extract, [some (.array a), _, _], _ => some ⟨_, _, .arrayExtract a⟩
  | .array_to_list, [some (.array a)], _ => some ⟨_, _, .arrayToList a⟩
  | .array_to_list, [some (.list a)], _ | .array_to_list, _, some (.array a) =>
    some ⟨_, _, .listToArray a⟩
  | .array_to_list, _, some (.list a) => some ⟨_, _, .arrayToList a⟩
  | .array_foldl, [some (.fn [b, a] b'), _, _, _, _], _ =>
    if b == b' then some ⟨_, _, .arrayFoldl a b⟩ else none
  | .array_all, [some (.array a), _, _, _], _ => some ⟨_, _, .arrayAll a⟩
  | .array_any, [some (.array a), _, _, _], _ => some ⟨_, _, .arrayAny a⟩
  | .array_filter, [_, some (.array a), _, _], _ => some ⟨_, _, .arrayFilter a⟩
  | .array_erase_idx_bang, [some (.array a), _], _ => some ⟨_, _, .arrayEraseIdxBang a⟩
  -- HashMap, HashSet
  | .map_empty, _, some (.map k v) => some ⟨_, _, .mapEmpty k v⟩
  | .map_size, [some (.map k v)], _ => some ⟨_, _, .mapSize k v⟩
  | .map_is_empty, [some (.map k v)], _ => some ⟨_, _, .mapIsEmpty k v⟩
  | .map_contains, [some (.map k v), _], _ => some ⟨_, _, .mapContains k v⟩
  | .map_get, [some (.map k v), _], _ => keyed k fun hk => ⟨_, _, .mapGet k v hk⟩
  | .map_get_d, [some (.map k v), _, _], _ => keyed k fun hk => ⟨_, _, .mapGetD k v hk⟩
  | .map_insert, [some (.map k v), _, _], _ | .map_insert, _, some (.map k v) => keyed k fun hk => ⟨_, _, .mapInsert k v hk⟩
  | .map_insert_if_new, [some (.map k v), _, _], _ => keyed k fun hk => ⟨_, _, .mapInsertIfNew k v hk⟩
  | .map_erase, [some (.map k v), _], _ => keyed k fun hk => ⟨_, _, .mapErase k v hk⟩
  | .map_keys, [some (.map k v)], _ => some ⟨_, _, .mapKeys k v⟩
  | .map_values, [some (.map k v)], _ => some ⟨_, _, .mapValues k v⟩
  | .map_to_list, [some (.map k v)], _ => some ⟨_, _, .mapToList k v⟩
  | .map_get_boxed, [some (.map k v), _], _ => keyed k fun hk => ⟨_, _, .mapGetBoxed k v hk⟩
  | .map_get_present, [some (.map k v), _], _ => keyed k fun hk => ⟨_, _, .mapGetPresent k v hk⟩
  | .map_of_list, [some (.list (.prod k v))], _ | .map_of_list, _, some (.map k v) =>
    keyed k fun hk => ⟨_, _, .mapOfList k v hk⟩
  | .map_insert_many, [some (.map k v), _], _ => keyed k fun hk => ⟨_, _, .mapInsertMany k v hk⟩
  | .map_union, [some (.map k v), _], _ => keyed k fun hk => ⟨_, _, .mapUnion k v hk⟩
  | .map_inter, [some (.map k v), _], _ => some ⟨_, _, .mapInter k v⟩
  | .map_diff, [some (.map k v), _], _ => some ⟨_, _, .mapDiff k v⟩
  | .map_alter, [some (.map k v), _, _], _ => keyed k fun hk => ⟨_, _, .mapAlter k v hk⟩
  | .map_alter_boxed, [some (.map k v), _, _], _ => keyed k fun hk => ⟨_, _, .mapAlterBoxed k v hk⟩
  | .map_modify, [some (.map k v), _, _], _ => keyed k fun hk => ⟨_, _, .mapModify k v hk⟩
  | .map_filter, [_, some (.map k v)], _ => some ⟨_, _, .mapFilter k v⟩
  | .map_all, [some (.map k v), _], _ => some ⟨_, _, .mapAll k v⟩
  | .map_any, [some (.map k v), _], _ => some ⟨_, _, .mapAny k v⟩
  | .set_of_list, [some (.list k)], _ | .set_of_list, _, some (.map k .unit) => keyed k fun hk => ⟨_, _, .setOfList k hk⟩
  | .set_insert_many, [some (.map k .unit), _], _ => keyed k fun hk => ⟨_, _, .setInsertMany k hk⟩
  | .set_eq, [some (.map k .unit), _], _ => some ⟨_, _, .setEq k⟩
  | .set_filter, [_, some (.map k .unit)], _ => some ⟨_, _, .setFilter k⟩
  | .set_all, [some (.map k .unit), _], _ => some ⟨_, _, .setAll k⟩
  | .set_any, [some (.map k .unit), _], _ => some ⟨_, _, .setAny k⟩
  -- TreeMap, TreeSet
  | .tmap .empty, _, some (.tmap k v) => some ⟨_, _, .tmapEmpty k v⟩
  | .tmap .insert, [some (.tmap k v), _, _], _ => some ⟨_, _, .tmapInsert k v⟩
  | .tmap .erase, [some (.tmap k v), _], _ => some ⟨_, _, .tmapErase k v⟩
  | .tmap .get, [some (.tmap k v), _], _ => some ⟨_, _, .tmapGet k v⟩
  | .tmap .get_d, [some (.tmap k v), _, _], _ => some ⟨_, _, .tmapGetD k v⟩
  | .tmap .contains, [some (.tmap k v), _], _ => some ⟨_, _, .tmapContains k v⟩
  | .tmap .size, [some (.tmap k v)], _ => some ⟨_, _, .tmapSize k v⟩
  | .tmap .is_empty, [some (.tmap k v)], _ => some ⟨_, _, .tmapIsEmpty k v⟩
  | .tmap .to_list, [some (.tmap k v)], _ => some ⟨_, _, .tmapToList k v⟩
  | .tmap .keys, [some (.tmap k v)], _ => some ⟨_, _, .tmapKeys k v⟩
  | .tmap .values, [some (.tmap k v)], _ => some ⟨_, _, .tmapValues k v⟩
  | .tmap .min_key, [some (.tmap k v)], _ => some ⟨_, _, .tmapMinKey k v⟩
  | .tmap .max_key, [some (.tmap k v)], _ => some ⟨_, _, .tmapMaxKey k v⟩
  | .tmap .of_list, [_, some (.list (.prod k v))], _ | .tmap .of_list, _, some (.tmap k v) =>
    some ⟨_, _, .tmapOfList k v⟩
  | .tmap .set_of_list, [_, some (.list k)], _ | .tmap .set_of_list, _, some (.tmap k .unit) =>
    some ⟨_, _, .tmapSetOfList k⟩
  | .tmap .foldl, [some (.fn [b, k, v] b'), _, _], _ =>
    if b == b' then some ⟨_, _, .tmapFoldl k v b⟩ else none
  | .tmap .set_foldl, [some (.fn [b, k] b'), _, _], _ =>
    if b == b' then some ⟨_, _, .tmapSetFoldl k b⟩ else none
  | .tmap .filter, [_, some (.tmap k v)], _ => some ⟨_, _, .tmapFilter k v⟩
  | .tmap .set_filter, [_, some (.tmap k .unit)], _ => some ⟨_, _, .tmapSetFilter k⟩
  | .tmap .any, [some (.tmap k v), _], _ => some ⟨_, _, .tmapAny k v⟩
  | .tmap .all, [some (.tmap k v), _], _ => some ⟨_, _, .tmapAll k v⟩
  | .tmap .set_any, [some (.tmap k .unit), _], _ => some ⟨_, _, .tmapSetAny k⟩
  | .tmap .set_all, [some (.tmap k .unit), _], _ => some ⟨_, _, .tmapSetAll k⟩
  -- fixed width
  | .uint b o, _, _ =>
    match h : uSig b o with
    | some (ts, r) => some ⟨ts, r, .uint h⟩
    | none => none
  | .sint b o, _, _ =>
    match h : sSig b o with
    | some (ts, r) => some ⟨ts, r, .sint h⟩
    | none => none
  -- the rest: a fixed signature, or none
  | o, _, _ =>
    match h : fixedSig o with
    | some (ts, r) => some ⟨ts, r, .fixed h⟩
    | none => none

/-- A fixed-width primitive reads a numeric literal operand at its width
(`literalsAs`; `of_nat`, `of_int`, `of_bool`, `of_uint` keep theirs, and a
signed `pow` its exponent); a numeral at an `index` operand is the `.nat` an
index is. -/
def litOperand (op : Prim) (i : Nat) (e : Expr) (t : Ty) : Bool :=
  match e, t, op with
  -- an index is a `.nat`: a numeral is one as it is
  | .lit (.nat _), .index, _ => true
  | .lit (.nat _), .uint b, .uint b' o => b == b' && o != "of_nat"
  | .lit (.nat _), .sint b, .sint b' o =>
    b == b' && !["of_nat", "of_int", "of_bool", "of_uint"].contains o && !(o == "pow" && i == 1)
  | _, _, _ => false

/-! ## Expressions and statements -/

/-- `, expected t`, where a type is expected. -/
def expectedText : Option Ty → String
  | some t => s!", expected {t.text}"
  | none => ""

/-- `xs[i]!`. -/
def _root_.Leanto.IR.Prim.isGetBang : Prim → Bool
  | .list_get_bang => true
  | _ => false

/-- The tree map and tree set primitives. -/
def _root_.Leanto.IR.Prim.isTmap : Prim → Bool
  | .tmap _ => true
  | _ => false

/-- The type arguments of a constructor of `ty`, where its type is expected. -/
def givenArgs (exp : Option Ty) (ty : Name) : Option (List Ty) :=
  match exp with
  | some (.named n as) => if n == ty then some as else none
  | _ => none

/-- A typing context: each local's type, looked up first to last (as the
evaluator's environment is). -/
abbrev Cx := List (String × Ty)

/-- Why a check fails, for the report. -/
abbrev TyM := Except String

/-- A constructor's type arguments: the expected type's, or those its fields
fix (`uf fs0`: the type parameters unified with the fields' types). -/
def ctorArgs (E : Env) (exp : Option Ty) (ty : Name) (c : String)
    (uf : List (String × Ty) → TyM (List (String × Ty))) : TyM (List Ty) := do
  let ps : List String := match E.types[ty]? with
    | some (.struct _ ps _) | some (.union _ ps _) => ps
    | _ => []
  match givenArgs exp ty with
  | some as => pure as
  | none =>
    -- no type expected of it: its type arguments as its fields fix them
    if ps.isEmpty then pure [] else do
      let some fs0 := ctorFields E (.named ty (ps.map Ty.var)) c | throw s!"constructor {c} of {ty}"
      let σ ← uf fs0
      ps.mapM fun p => match σ.lookup p with
        | some t => pure t
        | none => throw s!"constructor {c} of {ty}: its type argument {p} is not fixed by its fields"

mutual
/-- The type of the value `e` evaluates to (before any `coerce`), given the
type expected of it where that is known (a literal list, `none` or `∅` take
theirs from it). -/
def infer (E : Env) (Γ : Cx) (exp : Option Ty) : Expr → TyM Ty
  | .var n => match Γ.lookup n with
    | some t => pure t
    | none => throw s!"unbound local {n}"
  | .lit l => match l with
    | .nat _ => pure .nat | .str _ => pure .string | .char _ => pure .char | .bool _ => pure .bool
    | .unit => pure .unit | .float _ => pure .float
    | .sint b i =>
      if isWidth b && decide (-(2 ^ (b - 1) : Int) ≤ i) && decide (i < 2 ^ (b - 1)) then pure (.sint b)
      else throw s!"an Int{b} literal {i} out of range"
  | .call f args => do
    let some dec := E.fns[f]? | throw s!"call of {f}, not in the program"
    let (σ, ss) ← inferCall E Γ dec.params args []
    -- each argument against its parameter at the final instantiation: a type
    -- parameter fixed by a later argument holds for the earlier ones too
    if !(dec.params.zip ss).all (fun (pt, s) => coerceOk σ s pt.2) then
      throw s!"call of {f}: an argument's type does not agree with its parameter's instance"
    pure (dec.ret.subst σ)
  | .prim op args => do
    let pre ← inferOpt E Γ args
    let some ⟨ts, r, _⟩ := primSig op exp pre
      | -- an operand that has no type of its own says why first
        match ← firstError E Γ args with
        | some e => throw e
        | none => throw s!"primitive {op.name}: no signature at operands ({tysText pre}){expectedText exp}"
    -- `xs[i]!` past the end reads the dictionary's `default`
    if op.isGetBang && !E.inhabitedOk then
      throw "list_get_bang: the program's Inhabited is not a structure with one field default"
    if op.isTmap then
      throw s!"primitive {op.name}: tree maps are not covered (Key.cmp is not a lawful order across key kinds)"
    if !mapKeysOk (r :: ts) then
      throw s!"primitive {op.name}: a map keyed by {tysText' (r :: ts)} (only scalar and pair keys are covered)"
    checkOperands E Γ op 0 args ts pre
    pure r
  | .apply f args => do
    match ← infer E Γ none f with
    | .fn ts r => do checkArgs E Γ args ts; pure r
    | t => throw s!"apply of a {t.text}"
  | .field e f => do
    let t ← infer E Γ none e
    match t, f with
    | .prod a _, "fst" => pure a
    | .prod _ b, "snd" => pure b
    | .bounded false, "val" => pure .nat
    | .bounded true, "val" => pure .int
    | .named n as, f =>
      match E.types[n]? with
      | some (.struct _ ps fs) =>
        if as.length != ps.length then throw s!"{n} at {as.length} type arguments" else
        match fs.find? (·.name == f) with
        | some fd => pure (fd.ty.subst (ps.zip as))
        | none => throw s!"no field {f} in {n}"
      | _ => throw s!"field {f} of {n}, not a structure"
    | t, f => throw s!"field {f} of a {t.text}"
  | .construct ty c args => do
    let targs ← ctorArgs E exp ty c fun fs0 => unifyFields E Γ fs0 args []
    let some fs := ctorFields E (.named ty targs) c | throw s!"constructor {c} of {ty}"
    if (args.map (·.1)) != (fs.map (·.1)) then
      if !(args.length == fs.length && fs.all fun (n, _) => args.any (·.1 == n)) then
        throw s!"constructor {c} of {ty}: fields {args.map (·.1)}, not {fs.map (·.1)}"
    checkFields E Γ args fs
    pure (.named ty targs)
  | .lambda ps r body => do
    -- the evaluator binds `env ++ bound`: the captured locals first
    checkBlock E (Γ ++ ps) r body
    pure (.fn (ps.map (·.2)) r)

/-- `σ` extended so that each field's declared type is its value's. -/
def unifyFields (E : Env) (Γ : Cx) (fs : List (String × Ty)) : List (String × Expr) → List (String × Ty) → TyM (List (String × Ty))
  | [], σ => pure σ
  | (n, e) :: rest, σ =>
    match fs.lookup n, infer E Γ none e with
    | some t, .ok s => unifyFields E Γ fs rest ((unify σ t s).getD σ)
    | _, _ => unifyFields E Γ fs rest σ

/-- The first operand whose type cannot be inferred for a reason other than a
missing expected type, with that reason. -/
def firstError (E : Env) (Γ : Cx) : List Expr → TyM (Option String)
  | [] => pure none
  | e :: es =>
    match infer E Γ none e with
    | .error m =>
      -- `[]`, `none`, `∅`: typed by what is expected of them, not an error
      match e with
      | .prim _ [] => firstError E Γ es
      | _ => pure (some m)
    | .ok _ => firstError E Γ es

/-- Each operand's type where it can be inferred without an expected type. -/
def inferOpt (E : Env) (Γ : Cx) : List Expr → TyM (List (Option Ty))
  | [] => pure []
  | e :: es => do
    let t : Option Ty := match infer E Γ none e with | .ok t => some t | .error _ => none
    pure (t :: (← inferOpt E Γ es))

/-- A primitive's operands at its operand types: each the type exactly, or a
literal the primitive reads at its width. -/
def checkOperands (E : Env) (Γ : Cx) (op : Prim) (i : Nat) :
    List Expr → List Ty → List (Option Ty) → TyM Unit
  | [], [], _ => pure ()
  | e :: es, t :: ts, pre => do
    -- the type inferred without an expected one, where it is this one (each
    -- operand is inferred once on the way that succeeds: no exponential walk)
    let p := pre.head?.join
    if !litOperand op i e t && !(match p with | some q => Ty.eqb q t | none => false) then
      let s ← infer E Γ (some t) e
      if !Ty.eqb s t then throw s!"primitive {op.name}: operand {i} is a {s.text}, not a {t.text}"
    checkOperands E Γ op (i + 1) es ts pre.tail
  | _, _, _ => throw s!"primitive {op.name}: {i} operands expected otherwise"

/-- A closure's arguments, each of its parameter's type exactly: a closure
`coerce`s by its own declared parameter types, which a generic closure's
instance need not share (a `Nat` passed for a parameter `α := UInt8` is not
converted). -/
def checkArgs (E : Env) (Γ : Cx) : List Expr → List Ty → TyM Unit
  | [], [] => pure ()
  | e :: es, t :: ts => do
    let s ← infer E Γ (some t) e
    if !Ty.eqb s t then throw s!"an argument is a {s.text}, not a {t.text}"
    checkArgs E Γ es ts
  | _, _ => throw "a closure applied to the wrong number of arguments"

/-- A call's arguments, `coerce`d to the callee's parameter types: the type
parameters they fix (`σ`), and the arguments' types. -/
def inferCall (E : Env) (Γ : Cx) : List (String × Ty) → List Expr → List (String × Ty) →
    TyM (List (String × Ty) × List Ty)
  | [], [], σ => pure (σ, [])
  | (_, p) :: ps, e :: es, σ => do
    -- the parameter's type is expected of the argument once `σ` fixes it
    let s ← infer E Γ (if (p.subst σ).hasVar then none else some (p.subst σ)) e
    -- a parameter's type parameters are fixed by the argument, where `coerce`
    -- does not change its kind
    let σ' := (unify σ p s).getD σ
    if !coerceOk σ' s p then throw s!"an argument is a {s.text}, not a {(p.subst σ').text}"
    let (σ'', ss) ← inferCall E Γ ps es σ'
    pure (σ'', s :: ss)
  | _, _, _ => throw "a call with the wrong number of arguments"

/-- A constructor's fields, each at its type exactly (no `coerce`). -/
def checkFields (E : Env) (Γ : Cx) : List (String × Expr) → List (String × Ty) → TyM Unit
  | [], _ => pure ()
  | (n, e) :: rest, fs => do
    let some t := fs.lookup n | throw s!"no field {n}"
    let s ← infer E Γ (some t) e
    if !Ty.eqb s t then throw s!"field {n} is a {s.text}, not a {t.text}"
    checkFields E Γ rest fs

/-- A block returns values that `coerce ret` takes to `ret`. -/
def checkBlock (E : Env) (Γ : Cx) (ret : Ty) : List Stmt → TyM Unit
  | [] => pure ()
  | .let_ n t e :: rest | .var_ n t e :: rest => do
    let s ← infer E Γ (some t) e
    if !coerceOk [] s t then throw s!"let {n}: a {s.text}, not a {t.text}"
    checkBlock E ((n, t) :: Γ) ret rest
  | .declare n t :: rest => checkBlock E ((n, t) :: Γ) ret rest
  | .assign ts :: rest => do
    checkAssigns E Γ ts
    checkBlock E Γ ret rest
  | .match_ sc t arms dflt :: rest => do
    let s ← infer E Γ (some t) sc
    if !Ty.eqb s t then throw s!"match on a {s.text} as a {t.text}"
    checkArms E Γ ret t arms
    match dflt with
    | some b => checkBlock E Γ ret b
    | none => pure ()
    checkBlock E Γ ret rest
  | .if_ c t e :: rest => do
    let s ← infer E Γ (some .bool) c
    if !Ty.eqb s .bool then throw s!"if on a {s.text}"
    checkBlock E Γ ret t
    checkBlock E Γ ret e
    checkBlock E Γ ret rest
  | .loop b :: rest => do
    checkBlock E Γ ret b
    checkBlock E Γ ret rest
  | .continue_ :: rest | .unreachable_ :: rest => checkBlock E Γ ret rest
  | .return_ e :: rest => do
    let s ← infer E Γ (some ret) e
    if !coerceOk [] s ret then throw s!"return of a {s.text}, not a {ret.text}"
    checkBlock E Γ ret rest

/-- An assignment's values, each at its local's type exactly (no `coerce`). -/
def checkAssigns (E : Env) (Γ : Cx) : List (String × Expr) → TyM Unit
  | [] => pure ()
  | (n, e) :: rest => do
    let some t := Γ.lookup n | throw s!"assignment to an unbound {n}"
    let s ← infer E Γ (some t) e
    if !Ty.eqb s t then throw s!"assignment to {n}: a {s.text}, not a {t.text}"
    checkAssigns E Γ rest

/-- Each arm, its binders at the fields' types of its constructor. -/
def checkArms (E : Env) (Γ : Cx) (ret t : Ty) : List Arm → TyM Unit
  | [] => pure ()
  | .mk c binds body :: rest => do
    let some fs := ctorFields E t c | throw s!"match arm {c} of a {t.text}"
    let Γ' ← binds.foldlM (init := Γ) fun Γ (f, l) =>
      match fs.lookup f with
      | some ft => pure ((l, ft) :: Γ)
      | none => throw s!"match arm {c} binds {f}, which it does not have"
    checkBlock E Γ' ret body
    checkArms E Γ ret t rest
end

/-- Every declared type's fields mention only the type's own parameters. -/
def Env.declsOk (E : Env) : Bool :=
  E.types.toList.all fun (_, d) => match d with
    | .struct _ ps fs => fs.all (·.ty.varsIn ps)
    | .union _ ps cs => cs.all (·.fields.all (·.ty.varsIn ps))
    | .enum .. => true

/-- A function's body, its parameters at their types. -/
def checkFn (E : Env) (f : FnDecl) : TyM Unit := do
  if !E.declsOk then throw "a declared type's field mentions a type parameter it does not have"
  checkBlock E f.params f.ret f.body

/-- `E` with the functions `S` of `fns` only (a set the check sees whole:
a call of a function outside it does not check). -/
def Env.restrictTo (E : Env) (fns : Std.HashMap Name FnDecl) (S : List Name) : Env :=
  { E with fns := S.foldl (init := {}) fun m g => match fns[g]? with
      | some d => m.insert g d
      | none => m }

/-- Every function of `E` passes the check: what the typing theorem asks of a
set of functions (Correctness/Eval/TypingEval.lean, `FnsOk`). -/
def Env.fnsOk (E : Env) : Bool :=
  E.fns.toList.all fun (_, d) => match checkFn E d with
    | .ok () => true
    | .error _ => false

end Leanto.IR.Typing
