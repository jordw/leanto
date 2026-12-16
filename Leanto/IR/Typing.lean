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

/-- A value of type `s` passes `coerce t` as a value of `t` (under `σ`): the
same type, or the conversions `coerce` makes by `t`'s outer constructor. -/
def coerceOk (σ : List (String × Ty)) (s t : Ty) : Bool :=
  s == t.subst σ ||
  match t, s with
  | .uint b, .nat => isWidth b
  | .sint b, .nat | .sint b, .int => isWidth b
  | .array u, .list v => v == u.subst σ
  | .list u, .array v => v == u.subst σ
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
    | some (.struct _ ps fs) => some (fs.map fun f => (f.name, f.ty.subst (ps.zip as)))
    | some (.enum _ cs _) => if cs.contains c then some [] else none
    | some (.union _ ps cs) =>
      (cs.find? (·.name == c)).map fun k => k.fields.map fun f => (f.name, f.ty.subst (ps.zip as))
    | none => none
  | _, _ => none

/-! ## Primitives -/

/-- A sequence type: its element type, and the kind (`List`, `Array`). -/
def seqK : Ty → Option (Ty × (Ty → Ty))
  | .list a => some (a, .list)
  | .array a => some (a, .array)
  | _ => none

/-- An operand a primitive does not read as a value of a type (`panic`'s
message, an instance argument): any type. -/
def anyTy : Ty := .var "*"

/-- The operand types and the result type of primitive `op`, given the
expected result (if known) and the operands' types where they could be
inferred without one. `none`: no signature (the function is not counted). -/
def primSig (op : Prim) (exp : Option Ty) (as : List (Option Ty)) : Option (List Ty × Ty) :=
  let bin (t r : Ty) := some ([t, t], r)
  let un (t r : Ty) := some ([t], r)
  match op, as, exp with
  -- `panic` returns its default, `panic_unless` its value
  | .panic, [_, some a], _ => some ([anyTy, a], a)
  | .panic, _, some a => some ([anyTy, a], a)
  | .panic_unless, [_, _, some a], _ => some ([.bool, anyTy, a], a)
  | .panic_unless, _, some a => some ([.bool, anyTy, a], a)
  | .enum_eq, [some (.named n []), _], _ | .enum_eq, [_, some (.named n [])], _ => bin (.named n []) .bool
  -- Bool
  | .bool_and, _, _ | .bool_or, _, _ | .bool_eq, _, _ => bin .bool .bool
  | .bool_not, _, _ => un .bool .bool
  -- Nat
  | .nat_add, _, _ | .nat_sub, _, _ | .nat_mul, _, _ | .nat_div, _, _ | .nat_mod, _, _
  | .nat_pow, _, _ | .nat_land, _, _ | .nat_lor, _, _ | .nat_xor, _, _ | .nat_shl, _, _
  | .nat_shr, _, _ | .nat_max, _, _ | .nat_min, _, _ => bin .nat .nat
  | .nat_eq, _, _ | .nat_lt, _, _ | .nat_le, _, _ => bin .nat .bool
  | .nat_repr, _, _ => un .nat .string
  -- Int
  | .int_add, _, _ | .int_sub, _, _ | .int_mul, _, _ | .int_div, _, _ | .int_mod, _, _ => bin .int .int
  | .int_eq, _, _ | .int_lt, _, _ | .int_le, _, _ => bin .int .bool
  | .int_neg, _, _ => un .int .int
  | .int_of_nat, _, _ => un .nat .int
  | .int_to_nat, _, _ | .int_nat_abs, _, _ => un .int .nat
  | .int_repr, _, _ => un .int .string
  -- Nat53, Int53
  | .n53_lit, _, _ | .n53_of_nat, _, _ => un .nat (.bounded false)
  | .n53_to_nat, _, _ => un (.bounded false) .nat
  | .n53_to_i53, _, _ => un (.bounded false) (.bounded true)
  | .n53_add, _, _ | .n53_sub, _, _ | .n53_mul, _, _ | .n53_div, _, _ | .n53_mod, _, _
  | .n53_min, _, _ | .n53_max, _, _ => bin (.bounded false) (.bounded false)
  | .n53_eq, _, _ | .n53_lt, _, _ | .n53_le, _, _ => bin (.bounded false) .bool
  | .i53_lit, _, _ | .i53_of_int, _, _ => un .int (.bounded true)
  | .i53_of_nat, _, _ => un .nat (.bounded true)
  | .i53_to_int, _, _ => un (.bounded true) .int
  | .i53_to_n53, _, _ => un (.bounded true) (.bounded false)
  | .i53_neg, _, _ => un (.bounded true) (.bounded true)
  | .i53_add, _, _ | .i53_sub, _, _ | .i53_mul, _, _ | .i53_div, _, _ | .i53_mod, _, _
  | .i53_min, _, _ | .i53_max, _, _ => bin (.bounded true) (.bounded true)
  | .i53_eq, _, _ | .i53_lt, _, _ | .i53_le, _, _ => bin (.bounded true) .bool
  -- a loop's cursor
  | .index_zero, _, _ => some ([], .index)
  | .index_add, _, _ => bin .index .index
  | .index_lt, _, _ => bin .index .bool
  | .list_done, [some (.list a), _], _ => some ([.list a, .index], .bool)
  | .list_done, [some (.array a), _], _ => some ([.array a, .index], .bool)
  | .list_at, [some (.list a), _], _ => some ([.list a, .index], a)
  | .list_at, [some (.array a), _], _ => some ([.array a, .index], a)
  -- Char, String
  | .char_of_nat, _, _ => un .nat .char
  | .char_to_nat, _, _ => un .char .nat
  | .char_val, _, _ => un .char (.uint 32)
  | .char_eq, _, _ | .char_lt, _, _ | .char_le, _, _ => bin .char .bool
  | .string_append, _, _ => bin .string .string
  | .string_length, _, _ | .string_utf8_size, _, _ => un .string .nat
  | .string_eq, _, _ | .string_lt, _, _ => bin .string .bool
  | .string_intercalate, _, _ => some ([.string, .list .string], .string)
  | .string_to_list, _, _ => un .string (.list .char)
  | .string_of_list, _, _ => un (.list .char) .string
  | .string_push, _, _ => some ([.string, .char], .string)
  | .string_singleton, _, _ => un .char .string
  | .string_split_on, _, _ => some ([.string, .string], .list .string)
  | .string_contains, _, _ => some ([.string, .string], .bool)
  | .string_replace, _, _ => some ([.string, .string, .string], .string)
  | .string_get, _, _ => some ([.string, .nat], .char)
  | .string_extract, _, _ => some ([.string, .nat, .nat], .string)
  | .string_is_valid, _, _ => some ([.string, .nat], .bool)
  | .string_to_utf8, _, _ => un .string (.array (.uint 8))
  | .string_find, _, _ => some ([.string, .fn [.char] .bool, .nat], .nat)
  | .string_find_str, _, _ => some ([.string, .string, .nat], .nat)
  -- List: a list primitive reads a `List` or an `Array` (`seqOf`) and returns
  -- the kind of its first sequence (`seqVal`)
  | .list_nil, _, some (.list a) => some ([], .list a)
  | .list_cons, [some a, some (.list _)], _ | .list_cons, [some a, none], some (.list _) => some ([a, .list a], .list a)
  | .list_cons, [some a, some (.array _)], _ => some ([a, .array a], .array a)
  | .list_cons, [none, some t], _ => (seqK t).map fun (a, mk) => ([a, mk a], mk a)
  | .list_cons, [some a, none], _ => some ([a, .list a], .list a)
  | .list_cons, _, some (.list a) => some ([a, .list a], .list a)
  | .list_length, [some t], _ => (seqK t).map fun _ => ([t], .nat)
  | .list_is_empty, [some t], _ => (seqK t).map fun _ => ([t], .bool)
  | .list_reverse, [some t], _ => (seqK t).map fun _ => ([t], t)
  | .list_append, [some (.array a), some (.array _)], _ => some ([.array a, .array a], .array a)
  | .list_append, [some s, some t], _ =>
    match seqK s, seqK t with
    | some (a, mk), some (_, mk') => some ([mk a, mk' a], .list a)
    | _, _ => none
  | .list_append, [some (.list a), none], _ | .list_append, [none, some (.list a)], _ =>
    some ([.list a, .list a], .list a)
  | .list_append, _, some (.list a) => some ([.list a, .list a], .list a)
  | .list_head, [some t], _ | .list_head_boxed, [some t], _ | .list_last, [some t], _
  | .list_last_boxed, [some t], _ => (seqK t).map fun (a, _) => ([t], .option a)
  | .list_head_d, [some t, _], _ => (seqK t).map fun (a, _) => ([t, a], a)
  | .list_get_bang, [_, some t, _], _ => (seqK t).map fun (a, _) => ([anyTy, t, .nat], a)
  | .list_take, [_, some t], _ | .list_dropn, [_, some t], _ => (seqK t).map fun _ => ([.nat, t], t)
  | .list_range, _, _ => un .nat (.list .nat)
  | .list_replicate, [_, some a], _ => some ([.nat, a], .list a)
  | .list_replicate, _, some (.list a) => some ([.nat, a], .list a)
  | .list_zip, [some s, some t], _ =>
    match seqK s, seqK t with
    | some (a, _), some (b, _) => some ([s, t], .list (.prod a b))
    | _, _ => none
  | .list_zip_idx, [some t, _], _ => (seqK t).map fun (a, mk) => ([t, .nat], mk (.prod a .nat))
  | .list_erase_idx, [some t, _], _ => (seqK t).map fun _ => ([t, .nat], t)
  | .list_contains, [some t, _], _ => (seqK t).map fun (a, _) => ([t, a], .bool)
  | .list_elem, [_, some t], _ => (seqK t).map fun (a, _) => ([a, t], .bool)
  | .list_sum, [some t], _ =>
    match seqK t with
    | some (.nat, _) => some ([t], .nat)
    | some (.int, _) => some ([t], .int)
    | _ => none
  | .list_map, [some (.fn [a] b), some t], _ => (seqK t).map fun (_, mk) => ([.fn [a] b, mk a], mk b)
  | .list_map_idx, [some (.fn [.nat, a] b), some t], _ =>
    (seqK t).map fun (_, mk) => ([.fn [.nat, a] b, mk a], mk b)
  | .list_filter, [some (.fn [a] .bool), some t], _ => (seqK t).map fun (_, mk) => ([.fn [a] .bool, mk a], mk a)
  | .list_filter_map, [some (.fn [a] (.option b)), some t], _
  | .list_filter_map_boxed, [some (.fn [a] (.option b)), some t], _ =>
    (seqK t).map fun (_, mk) => ([.fn [a] (.option b), mk a], mk b)
  | .list_foldl, [some (.fn [b, a] b'), _, some t], _ =>
    if b == b' then (seqK t).map fun (_, mk) => ([.fn [b, a] b, b, mk a], b) else none
  | .list_foldr, [some (.fn [a, b] b'), _, some t], _ =>
    if b == b' then (seqK t).map fun (_, mk) => ([.fn [a, b] b, b, mk a], b) else none
  | .list_all, [some t, _], _ | .list_any, [some t, _], _ =>
    (seqK t).map fun (a, _) => ([t, .fn [a] .bool], .bool)
  | .list_find, [some (.fn [a] .bool), some t], _ | .list_find_boxed, [some (.fn [a] .bool), some t], _ =>
    (seqK t).map fun (_, mk) => ([.fn [a] .bool, mk a], .option a)
  | .list_partition, [some (.fn [a] .bool), some t], _ =>
    (seqK t).map fun (_, mk) => ([.fn [a] .bool, mk a], .prod (mk a) (mk a))
  | .list_zip_with, [some (.fn [a, b] c), some s, some t], _ =>
    match seqK s, seqK t with
    | some (_, mk), some (_, mk') => some ([.fn [a, b] c, mk a, mk' b], mk c)
    | _, _ => none
  | .list_merge_sort, [some t, _], _ => (seqK t).map fun (a, _) => ([t, .fn [a, a] .bool], t)
  -- Option, Except, Prod
  | .option_none, _, some (.option a) => some ([], .option a)
  | .option_some, [some a], _ | .option_some_boxed, [some a], _ => some ([a], .option a)
  | .option_some, _, some (.option a) | .option_some_boxed, _, some (.option a) => some ([a], .option a)
  | .option_is_some, [some (.option a)], _ | .option_is_none, [some (.option a)], _ =>
    some ([.option a], .bool)
  | .option_get_d, [some (.option a), _], _ | .option_get_d_boxed, [some (.option a), _], _ =>
    some ([.option a, a], a)
  | .option_map, [some (.fn [a] b), _], _ | .option_map_boxed_both, [some (.fn [a] b), _], _
  | .option_map_boxed_in, [some (.fn [a] b), _], _ | .option_map_boxed_out, [some (.fn [a] b), _], _ =>
    some ([.fn [a] b, .option a], .option b)
  | .except_ok, _, some (.except e a) => some ([a], .except e a)
  | .except_error, _, some (.except e a) => some ([e], .except e a)
  | .prod_mk, [some a, some b], _ => some ([a, b], .prod a b)
  | .prod_mk, _, some (.prod a b) => some ([a, b], .prod a b)
  | .prod_fst, [some (.prod a b)], _ => some ([.prod a b], a)
  | .prod_snd, [some (.prod a b)], _ => some ([.prod a b], b)
  -- Array
  | .array_empty, _, some (.array a) => some ([], .array a)
  | .array_size, [some (.array a)], _ => some ([.array a], .nat)
  | .array_push, [some (.array a), _], _ => some ([.array a, a], .array a)
  | .array_get, [some (.array a), _], _ => some ([.array a, .nat], a)
  | .array_get_d, [some (.array a), _, _], _ => some ([.array a, .nat, a], a)
  | .array_set, [some (.array a), _, _], _ => some ([.array a, .nat, a], .array a)
  | .array_modify, [some (.array a), _, _], _ => some ([.array a, .nat, .fn [a] a], .array a)
  | .array_extract, [some (.array a), _, _], _ => some ([.array a, .nat, .nat], .array a)
  | .array_to_list, [some (.array a)], _ => some ([.array a], .list a)
  | .array_foldl, [some (.fn [b, a] b'), _, _, _, _], _ =>
    if b == b' then some ([.fn [b, a] b, b, .array a, .nat, .nat], b) else none
  | .array_all, [some (.array a), _, _, _], _ | .array_any, [some (.array a), _, _, _], _ =>
    some ([.array a, .fn [a] .bool, .nat, .nat], .bool)
  | .array_filter, [_, some (.array a), _, _], _ => some ([.fn [a] .bool, .array a, .nat, .nat], .array a)
  | .array_erase_idx_bang, [some (.array a), _], _ => some ([.array a, .nat], .array a)
  -- HashMap, HashSet (a set is a map to `Unit`)
  | .map_empty, _, some (.map k v) => some ([], .map k v)
  | .map_size, [some (.map k v)], _ => some ([.map k v], .nat)
  | .map_is_empty, [some (.map k v)], _ => some ([.map k v], .bool)
  | .map_contains, [some (.map k v), _], _ => some ([.map k v, k], .bool)
  | .map_get, [some (.map k v), _], _ => some ([.map k v, k], .option v)
  | .map_get_d, [some (.map k v), _, _], _ => some ([.map k v, k, v], v)
  | .map_insert, [some (.map k v), _, _], _ => some ([.map k v, k, v], .map k v)
  | .map_insert, _, some (.map k v) => some ([.map k v, k, v], .map k v)
  | .map_insert_if_new, [some (.map k v), _, _], _ => some ([.map k v, k, v], .map k v)
  | .map_erase, [some (.map k v), _], _ => some ([.map k v, k], .map k v)
  | .map_keys, [some (.map k v)], _ => some ([.map k v], .list k)
  | .map_values, [some (.map k v)], _ => some ([.map k v], .list v)
  | .map_to_list, [some (.map k v)], _ => some ([.map k v], .list (.prod k v))
  | .map_get_boxed, [some (.map k v), _], _ => some ([.map k v, k], .option v)
  | .map_get_present, [some (.map k v), _], _ => some ([.map k v, k], v)
  | .map_of_list, [some (.list (.prod k v))], _ => some ([.list (.prod k v)], .map k v)
  | .map_of_list, _, some (.map k v) => some ([.list (.prod k v)], .map k v)
  | .map_insert_many, [some (.map k v), _], _ => some ([.map k v, .list (.prod k v)], .map k v)
  | .map_union, [some (.map k v), _], _ | .map_inter, [some (.map k v), _], _
  | .map_diff, [some (.map k v), _], _ => some ([.map k v, .map k v], .map k v)
  | .map_alter, [some (.map k v), _, _], _ | .map_alter_boxed, [some (.map k v), _, _], _ =>
    some ([.map k v, k, .fn [.option v] (.option v)], .map k v)
  | .map_modify, [some (.map k v), _, _], _ => some ([.map k v, k, .fn [v] v], .map k v)
  | .map_filter, [_, some (.map k v)], _ => some ([.fn [k, v] .bool, .map k v], .map k v)
  | .map_all, [some (.map k v), _], _ | .map_any, [some (.map k v), _], _ =>
    some ([.map k v, .fn [k, v] .bool], .bool)
  | .set_of_list, [some (.list k)], _ => some ([.list k], .map k .unit)
  | .set_of_list, _, some (.map k .unit) => some ([.list k], .map k .unit)
  | .set_insert_many, [some (.map k .unit), _], _ => some ([.map k .unit, .list k], .map k .unit)
  | .set_eq, [some (.map k .unit), _], _ => some ([.map k .unit, .map k .unit], .bool)
  | .set_filter, [_, some (.map k .unit)], _ => some ([.fn [k] .bool, .map k .unit], .map k .unit)
  | .set_all, [some (.map k .unit), _], _ | .set_any, [some (.map k .unit), _], _ =>
    some ([.map k .unit, .fn [k] .bool], .bool)
  -- TreeMap, TreeSet (the kind literal first where it has one)
  | .tmap .empty, _, some (.tmap k v) => some ([anyTy], .tmap k v)
  | .tmap .insert, [some (.tmap k v), _, _], _ => some ([.tmap k v, k, v], .tmap k v)
  | .tmap .erase, [some (.tmap k v), _], _ => some ([.tmap k v, k], .tmap k v)
  | .tmap .get, [some (.tmap k v), _], _ => some ([.tmap k v, k], .option v)
  | .tmap .get_d, [some (.tmap k v), _, _], _ => some ([.tmap k v, k, v], v)
  | .tmap .contains, [some (.tmap k v), _], _ => some ([.tmap k v, k], .bool)
  | .tmap .size, [some (.tmap k v)], _ => some ([.tmap k v], .nat)
  | .tmap .is_empty, [some (.tmap k v)], _ => some ([.tmap k v], .bool)
  | .tmap .to_list, [some (.tmap k v)], _ => some ([.tmap k v], .list (.prod k v))
  | .tmap .keys, [some (.tmap k v)], _ => some ([.tmap k v], .list k)
  | .tmap .values, [some (.tmap k v)], _ => some ([.tmap k v], .list v)
  | .tmap .min_key, [some (.tmap k v)], _ | .tmap .max_key, [some (.tmap k v)], _ =>
    some ([.tmap k v], .option k)
  | .tmap .of_list, [_, some (.list (.prod k v))], _ => some ([anyTy, .list (.prod k v)], .tmap k v)
  | .tmap .of_list, _, some (.tmap k v) => some ([anyTy, .list (.prod k v)], .tmap k v)
  | .tmap .set_of_list, [_, some (.list k)], _ => some ([anyTy, .list k], .tmap k .unit)
  | .tmap .set_of_list, _, some (.tmap k .unit) => some ([anyTy, .list k], .tmap k .unit)
  | .tmap .foldl, [some (.fn [b, k, v] b'), _, _], _ =>
    if b == b' then some ([.fn [b, k, v] b, b, .tmap k v], b) else none
  | .tmap .set_foldl, [some (.fn [b, k] b'), _, _], _ =>
    if b == b' then some ([.fn [b, k] b, b, .tmap k .unit], b) else none
  | .tmap .filter, [_, some (.tmap k v)], _ => some ([.fn [k, v] .bool, .tmap k v], .tmap k v)
  | .tmap .set_filter, [_, some (.tmap k .unit)], _ => some ([.fn [k] .bool, .tmap k .unit], .tmap k .unit)
  | .tmap .any, [some (.tmap k v), _], _ | .tmap .all, [some (.tmap k v), _], _ =>
    some ([.tmap k v, .fn [k, v] .bool], .bool)
  | .tmap .set_any, [some (.tmap k .unit), _], _ | .tmap .set_all, [some (.tmap k .unit), _], _ =>
    some ([.tmap k .unit, .fn [k] .bool], .bool)
  -- Float
  | .float p, _, _ =>
    match p with
    | .add | .sub | .mul | .div | .pow | .min | .max => bin .float .float
    | .neg | .abs | .sqrt | .floor | .ceil | .round => un .float .float
    | .eq | .lt | .le => bin .float .bool
    | .is_nan | .is_inf | .is_finite => un .float .bool
    | .to_string => un .float .string
    | .of_nat => un .nat .float
    | .of_scientific => some ([.nat, .bool, .nat], .float)
    | .of_int => un .int .float
    | .to_bits => un .float (.uint 64)
    | .of_bits => un (.uint 64) .float
    | .to_uint8 => un .float (.uint 8) | .to_uint16 => un .float (.uint 16)
    | .to_uint32 => un .float (.uint 32) | .to_uint64 => un .float (.uint 64)
    | .to_int8 => un .float (.sint 8) | .to_int16 => un .float (.sint 16)
    | .to_int32 => un .float (.sint 32) | .to_int64 => un .float (.sint 64)
    | .from_uint8 => un (.uint 8) .float | .from_uint16 => un (.uint 16) .float
    | .from_uint32 => un (.uint 32) .float | .from_uint64 => un (.uint 64) .float
    | .from_int8 => un (.sint 8) .float | .from_int16 => un (.sint 16) .float
    | .from_int32 => un (.sint 32) .float | .from_int64 => un (.sint 64) .float
  -- fixed width
  | .uint b o, _, _ =>
    if !isWidth b then none else
    let t := Ty.uint b
    if ["add", "sub", "mul", "div", "mod", "and", "or", "xor", "shl", "shr"].contains o then bin t t
    else if ["eq", "lt", "le"].contains o then bin t .bool
    else if o == "not" then un t t
    else if o == "to_nat" then un t .nat
    else if o == "of_nat" then un .nat t
    else if o == "to_sint8" then un t (.sint 8) else if o == "to_sint16" then un t (.sint 16)
    else if o == "to_sint32" then un t (.sint 32) else if o == "to_sint64" then un t (.sint 64)
    else none
  | .sint b o, _, _ =>
    if !isWidth b then none else
    let t := Ty.sint b
    if ["add", "sub", "mul", "div", "mod", "and", "or", "xor", "shl", "shr"].contains o then bin t t
    else if ["eq", "lt", "le"].contains o then bin t .bool
    else if ["neg", "abs", "not"].contains o then un t t
    else if o == "pow" then some ([t, .nat], t)
    else if o == "to_int" then un t .int
    else if o == "to_nat" then un t .nat
    else if o == "of_nat" then un .nat t
    else if o == "of_int" then un .int t
    else if o == "of_bool" then un .bool t
    else if o == "to_uint" then un t (.uint b)
    else if o == "of_uint" then un (.uint b) t
    else if o == "to_sint8" then un t (.sint 8) else if o == "to_sint16" then un t (.sint 16)
    else if o == "to_sint32" then un t (.sint 32) else if o == "to_sint64" then un t (.sint 64)
    else none
  | _, _, _ => none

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

/-- A typing context: each local's type, looked up first to last (as the
evaluator's environment is). -/
abbrev Cx := List (String × Ty)

/-- Why a check fails, for the report. -/
abbrev TyM := Except String

mutual
/-- The type of the value `e` evaluates to (before any `coerce`), given the
type expected of it where that is known (a literal list, `none` or `∅` take
theirs from it). -/
def infer (E : Env) (Γ : Cx) (exp : Option Ty) : Expr → TyM Ty
  | .var n => match Γ.lookup n with
    | some t => pure t
    | none => throw s!"unbound local {n}"
  | .lit l => pure <| match l with
    | .nat _ => .nat | .str _ => .string | .char _ => .char | .bool _ => .bool | .unit => .unit
    | .sint b _ => .sint b | .float _ => .float
  | .call f args => do
    let some dec := E.fns[f]? | throw s!"call of {f}, not in the program"
    let σ ← inferCall E Γ dec.params args []
    pure (dec.ret.subst σ)
  | .prim op args => do
    let pre ← inferOpt E Γ args
    let some (ts, r) := primSig op exp pre
      | -- an operand that has no type of its own says why first
        match ← firstError E Γ args with
        | some e => throw e
        | none => throw s!"primitive {op.name}: no signature at operands ({tysText pre}){match exp with | some t => s!", expected {t.text}" | none => ""}"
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
        match fs.find? (·.name == f) with
        | some fd => pure (fd.ty.subst (ps.zip as))
        | none => throw s!"no field {f} in {n}"
      | _ => throw s!"field {f} of {n}, not a structure"
    | t, f => throw s!"field {f} of a {t.text}"
  | .construct ty c args => do
    let ps : List String := match E.types[ty]? with
      | some (.struct _ ps _) | some (.union _ ps _) => ps
      | _ => []
    let given : Option (List Ty) := match exp with
      | some (.named n as) => if n == ty then some as else none
      | _ => none
    let targs ← match given with
      | some as => pure as
      | none =>
        -- no type expected of it: its type arguments as its fields fix them
        if ps.isEmpty then pure [] else do
          let some fs0 := ctorFields E (.named ty (ps.map Ty.var)) c | throw s!"constructor {c} of {ty}"
          let σ ← unifyFields E Γ fs0 args []
          ps.mapM fun p => match σ.lookup p with
            | some t => pure t
            | none => throw s!"constructor {c} of {ty}: its type argument {p} is not fixed by its fields"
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
    if t == anyTy then
      if p.isNone then let _ ← infer E Γ none e
    else if !litOperand op i e t && p != some t then
      let s ← infer E Γ (some t) e
      if s != t then throw s!"primitive {op.name}: operand {i} is a {s.text}, not a {t.text}"
    checkOperands E Γ op (i + 1) es ts pre.tail
  | _, _, _ => throw s!"primitive {op.name}: {i} operands expected otherwise"

/-- A closure's arguments: `coerce`d to its parameters' types. -/
def checkArgs (E : Env) (Γ : Cx) : List Expr → List Ty → TyM Unit
  | [], [] => pure ()
  | e :: es, t :: ts => do
    let s ← infer E Γ (some t) e
    if !coerceOk [] s t then throw s!"an argument is a {s.text}, not a {t.text}"
    checkArgs E Γ es ts
  | _, _ => throw "a closure applied to the wrong number of arguments"

/-- A call's arguments, `coerce`d to the callee's parameter types: the type
parameters they fix (`σ`). -/
def inferCall (E : Env) (Γ : Cx) : List (String × Ty) → List Expr → List (String × Ty) → TyM (List (String × Ty))
  | [], [], σ => pure σ
  | (_, p) :: ps, e :: es, σ => do
    -- the parameter's type is expected of the argument once `σ` fixes it
    let s ← infer E Γ (if (p.subst σ).hasVar then none else some (p.subst σ)) e
    -- a parameter's type parameters are fixed by the argument, where `coerce`
    -- does not change its kind
    let σ' := (unify σ p s).getD σ
    if !coerceOk σ' s p then throw s!"an argument is a {s.text}, not a {(p.subst σ').text}"
    inferCall E Γ ps es σ'
  | _, _, _ => throw "a call with the wrong number of arguments"

/-- A constructor's fields, each at its type exactly (no `coerce`). -/
def checkFields (E : Env) (Γ : Cx) : List (String × Expr) → List (String × Ty) → TyM Unit
  | [], _ => pure ()
  | (n, e) :: rest, fs => do
    let some t := fs.lookup n | throw s!"no field {n}"
    let s ← infer E Γ (some t) e
    if s != t then throw s!"field {n} is a {s.text}, not a {t.text}"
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
    if s != t then throw s!"match on a {s.text} as a {t.text}"
    checkArms E Γ ret t arms
    match dflt with
    | some b => checkBlock E Γ ret b
    | none => pure ()
    checkBlock E Γ ret rest
  | .if_ c t e :: rest => do
    let s ← infer E Γ (some .bool) c
    if s != .bool then throw s!"if on a {s.text}"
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
    if s != t then throw s!"assignment to {n}: a {s.text}, not a {t.text}"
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

/-- A function's body, its parameters at their types. -/
def checkFn (E : Env) (f : FnDecl) : TyM Unit :=
  checkBlock E f.params f.ret f.body

end Leanto.IR.Typing
