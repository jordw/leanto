import Correctness.EndToEnd.RubyClosures

/-!
# Ruby primitives: what the generated Ruby calls returns what `evalPrim` returns (link 4)

The Ruby semantics (Correctness/Target/Ruby/Sem.lean) evaluates a primitive as
the IR evaluator does, `evalPrim`; the generated Ruby spells it with a Ruby
operator, a core method or a runtime function (`Leanto/Backend/Ruby.lean`,
`bPrim`). `RubyLink op` states, for one primitive, that the two agree: whenever
`evalPrim` returns a value `v`, what the Ruby spelling computes on the Ruby
values the arguments are denotes `v`.

Ruby's values mirror the IR's (Correctness/Target/Ruby/Sem.lean): a `Nat` or an
`Int` is an `Integer` (arbitrary precision: modelled as `Int`), a `String` a
UTF-8 `String` (its characters, Lean's `String`), a `Char` a one-character
`String`, a pair a two-element `Array`, an `Except` the runtime's `Ok`/`Err`, an
`Option` the runtime's `NONE` or a `Some`, an `Array` an `Array` and a `List` a
chain of the runtime's `Cons` cells ending in `nil` (`RSeq`: a runtime function's
sequence argument is either).

What each primitive's spelling calls:
* `nat_add`, `nat_mul`, `int_add`, `int_sub`, `int_mul`: `Integer#+`, `#*`, `#-`;
  `nat_eq`, `int_eq`, `nat_lt`, `nat_le`, `int_lt`, `int_le`: `==`, `<`, `<=`;
  `int_of_nat`: nothing; `int_neg`: unary `-`; `int_nat_abs`: `Integer#abs`;
  `nat_max`, `nat_min`: `[a, b].max`, `.min`;
* `nat_sub`, `nat_div`, `nat_mod`, `int_div`, `int_mod`, `int_to_nat`: the
  runtime's `Rt.nat_sub` … `Rt.int_to_nat` (Correctness/Runtime/Ruby.lean); `nat_sub` of
  locals and literals is its body written in place, `a > b ? a - b : 0`;
* `bool_not`, `bool_and`, `bool_or`: `!`, `&&`, `||`; `string_append`,
  `string_eq`: `String#+`, `String#==`; `nat_repr`, `int_repr`: `Integer#to_s`;
  `string_length`: `String#length`; `char_to_nat`: `String#ord`; `char_eq`: `==`;
* `prod_mk`/`fst`/`snd`: `[a, b]`, `p[0]`, `p[1]`; `except_ok`/`error`:
  `Rt::Ok.new(x)`, `Rt::Err.new(e)`; `option_none`, `option_some`,
  `option_is_some`, `option_is_none`, `option_get_d`: `Rt::NONE`,
  `Rt::Some.new(x)`, `!o.equal?(Rt::NONE)`, `o.equal?(Rt::NONE)`,
  `o.equal?(Rt::NONE) ? d : o.value` (or `Rt.option_get_d`, the same);
* `list_nil`: `nil`; `list_cons`: `Rt.cons` (and, for a chain of them, `Rt.list`
  and `Rt.list_to`: `rbList_eq`, `rbListTo_eq`); `list_length`, `list_is_empty`,
  `list_reverse`, `list_append`, `list_map`, `list_foldl`, `array_get_d`: the
  runtime's functions of those names (quoted below; `list_map` and `list_foldl`
  run their block, the function value, by the evaluator's `apply`).
* `list_all`, `list_any`, `list_filter`, `list_filter_map`, `list_head_d`,
  `array_to_list`, `array_extract`: the runtime's functions of those names
  (RubySeqs.lean); `array_to_list` of a list literal is the array literal of its
  elements (`[a, b]`: Ruby docs, Array literals).
* `char_le`, `string_lt`: `<=`, `<`; `char_of_nat`, `string_of_list`: the runtime's
  functions; `string_to_list`: `Rt.list_of_array(s.chars)`; `string_intercalate`:
  `Rt.seq_a(xs).join(sep)` (RubyStrings.lean).
* `sint64_add`, `sub`, `mul`, `neg`: `+`, `-`, `*`, unary `-` wrapped to 64 bits
  (`backendWrapRb`); `div`, `mod`: the runtime's `Rt.sint_div`, `Rt.sint_mod`, wrapped;
  `lt`, `le`, `eq` (also at 8, 16, 32 bits): `<`, `<=`, `==`; `of_nat`: the wrap of
  the `Integer`; `sint<s>_to_sint<t>` (64 to 8, 16, 32 and back): the wrap to `t` bits
  (RubySInt.lean). Each is stated for `IntN` arguments, values in the width's range.
* `char_val`: `String#ord`; `string_to_utf8`: `String#bytes`; `n53_to_nat`: the operand;
  `list_get_bang`: the runtime's function, branch by branch (RubyMisc.lean).
* `map_empty`, `map_insert`, `map_get_d`, `map_get`, `map_contains`, `map_erase`,
  `map_union`: the runtime's functions on a frozen `Hash` or a `PMap` version
  (Correctness/Runtime/RubyPMap.lean proves them, every version keeping its map), related
  to the evaluator's `Std.HashMap.Raw` (RubyMaps.lean, `MRep`). Stated under hypotheses
  the end-to-end theorem does not discharge: the evaluator's map is `WF`; its keys and
  the key looked up are of one kind (`Closed`: `mapKeyIn` converts nothing, so a map
  keyed by literals the evaluator re-kinds is not covered); Ruby's `eql?` tells them
  apart. Only lookups are claimed, not iteration order.
* `bool_eq`, `nat_shr`, `array_empty`: `==`, `>>`, `[]`; `list_find`, `array_modify`,
  `array_erase_idx_bang`, `list_merge_sort`: the runtime's functions (RubyClosures.lean);
* `uint<w>_<op>` at 8, 16, 32 and 64 bits, every op but the conversions to `IntN`: the
  backend's `Integer` templates, `+ - * << ~` masked with `& (2^w - 1)`, `& | ^ >> == < <=`
  bare, `Rt.nat_div`, `Rt.nat_mod`, `to_nat` the operand itself, `of_nat` the masked
  operand (RubyUInt.lean). Each is stated for `UIntN` arguments, values below `2^w`.
* `enum_eq`: `==` on the constructors' Symbols (RubyStrings.lean), for two constructors
  whose Ruby names differ when they do (the lowering's `checkDistinct`; the link's
  hypothesis).
* `option_map`, `array_size`, `array_get`, `array_set`, `array_push`, `array_foldl`,
  `array_all`, `list_take`, `list_dropn`, `list_last`, `list_erase_idx`, `list_range`,
  `list_at`, `list_done`, `panic_unless`: the runtime's functions of those names, or,
  where the printer knows the sequence is an Array (or a list, at index 0), the
  function's branch for that kind written inline (`xs.length`, `xs[i]`, `[*xs, x]`,
  `xs.head`, `xs.nil?`, `i >= xs.length`); `index_zero`, `index_add`: `0`, `+`
  (RubyArrays.lean).
* `bool_not` of an equality (`nat_eq`, `int_eq`, `string_eq`, `char_eq`, `enum_eq`, ...)
  is printed `a != b`, which Ruby defines as `!(a == b)` (Ruby docs, BasicObject#!=):
  the two links composed.
-/

namespace Correctness.EndToEnd
open Leanto.IR Leanto.IR.Eval Leanto.EndToEnd Correctness.Eval
open Correctness.Runtime.Ruby
open Lean (Name)

/-- The link of each primitive (`False` for one not linked). -/
def RubyLink : Prim → Prop
  | .nat_add => RNatBin .nat_add rbAdd
  | .nat_sub => RNatBin .nat_sub rb_nat_sub
  | .nat_mul => RNatBin .nat_mul rbMul
  | .nat_div => RNatBin .nat_div rb_nat_div
  | .nat_mod => RNatBin .nat_mod rb_nat_mod
  | .nat_eq => RNatRel .nat_eq rbEq
  | .nat_lt => RNatRel .nat_lt rbLt
  | .nat_le => RNatRel .nat_le rbLe
  | .int_add => RIntBin .int_add rbAdd
  | .int_sub => RIntBin .int_sub rbSub
  | .int_mul => RIntBin .int_mul rbMul
  | .int_div => RIntBin .int_div rb_int_div
  | .int_mod => RIntBin .int_mod rb_int_mod
  | .int_eq => RIntRel .int_eq rbEq
  | .int_lt => RIntRel .int_lt rbLt
  | .int_le => RIntRel .int_le rbLe
  | .int_of_nat => ∀ (a : Nat) (v : Val), RRan .int_of_nat [.nat a] v → v = .int (a : Int)
  | .int_to_nat => ∀ (a : Val) (x : Int) (v : Val), IntV a x → RRan .int_to_nat [a] v →
      ∃ n : Nat, v = .nat n ∧ (n : Int) = rbIntToNat x
  | .int_nat_abs => ∀ (a : Val) (x : Int) (v : Val), IntV a x → RRan .int_nat_abs [a] v →
      ∃ n : Nat, v = .nat n ∧ (n : Int) = rbAbs x
  | .int_neg => ∀ (a : Val) (x : Int) (v : Val), IntV a x → RRan .int_neg [a] v → v = .int (rbNeg x)
  | .nat_max => RNatBin .nat_max rbMax
  | .nat_min => RNatBin .nat_min rbMin
  | .bool_not => ∀ (a : Bool) v, RRan .bool_not [.bool a] v → v = .bool (rbNot a)
  | .bool_and => ∀ (a b : Bool) v, RRan .bool_and [.bool a, .bool b] v → v = .bool (rbAnd a b)
  | .bool_or => ∀ (a b : Bool) v, RRan .bool_or [.bool a, .bool b] v → v = .bool (rbOr a b)
  | .string_append => ∀ (a b : String) v, RRan .string_append [.str a, .str b] v →
      v = .str (rbConcat a b)
  | .string_eq => ∀ (a b : String) v, RRan .string_eq [.str a, .str b] v → v = .bool (rbStrEq a b)
  | .nat_repr => ∀ (a : Nat) v, RRan .nat_repr [.nat a] v → v = .str (rbToS a)
  | .int_repr => ∀ (a : Val) (x : Int) v, IntV a x → RRan .int_repr [a] v → v = .str (rbToS x)
  | .prod_mk => ∀ a b v, RRan .prod_mk [a, b] v → v = rbPair a b
  | .prod_fst => ∀ a v, RRan .prod_fst [a] v → rbAt0 a = some v
  | .prod_snd => ∀ a v, RRan .prod_snd [a] v → rbAt1 a = some v
  | .except_ok => ∀ a v, RRan .except_ok [a] v → v = rbOk a
  | .except_error => ∀ a v, RRan .except_error [a] v → v = rbErr a
  | .option_none => ∀ v, RRan .option_none [] v → v = .opt rbNone
  | .option_some => ∀ a v, RRan .option_some [a] v → v = .opt (rbSome a)
  | .option_is_some => ∀ o v, RRan .option_is_some [.opt o] v → v = .bool (!rbIsNone o)
  | .option_is_none => ∀ o v, RRan .option_is_none [.opt o] v → v = .bool (rbIsNone o)
  | .option_get_d => ∀ o d v, RRan .option_get_d [.opt o, d] v → v = rbOptionGetD o d
  | .list_nil => ∀ v, RRan .list_nil [] v → v = .list []
  | .list_cons => ∀ (h t : Val) (s : RSeq) (v : Val), rseqOf t = some s → RRan .list_cons [h, t] v →
      v = (rbCons h s).val
  | .list_length => ∀ (a : Val) (s : RSeq) v, rseqOf a = some s → RRan .list_length [a] v →
      v = .nat (rbListLength s)
  | .list_is_empty => ∀ (a : Val) (s : RSeq) v, rseqOf a = some s → RRan .list_is_empty [a] v →
      v = .bool (rbListIsEmpty s)
  | .list_reverse => ∀ (a : Val) (s : RSeq) v, rseqOf a = some s → RRan .list_reverse [a] v →
      v = (rbListReverse s).val
  | .list_append => ∀ (a b : Val) (s t : RSeq) v, rseqOf a = some s → rseqOf b = some t →
      RRan .list_append [a, b] v → v = (rbListAppend s t).val
  | .list_foldl => ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (f init a : Val)
      (q : RSeq) (v : Val), rseqOf a = some q → runM (evalPrim ap .list_foldl [f, init, a]) p s = .ok (v, s') →
      runM (rbListFoldl ap f init q) p s = .ok (v, s')
  | .list_map => ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (f a : Val)
      (q : RSeq) (v : Val), rseqOf a = some q → runM (evalPrim ap .list_map [f, a]) p s = .ok (v, s') →
      runM (do return (← rbListMap ap f q).val) p s = .ok (v, s')
  | .string_length => ∀ (t : String) v, RRan .string_length [.str t] v →
      ∃ n : Nat, v = .nat n ∧ (n : Int) = rbLength t
  | .char_to_nat => ∀ (c : Char) v, RRan .char_to_nat [.char c] v →
      ∃ n : Nat, v = .nat n ∧ (n : Int) = rbOrd c
  | .char_eq => ∀ (a b : Char) v, RRan .char_eq [.char a, .char b] v → v = .bool (rbCharEq a b)
  | .array_get_d => ∀ (a : Val) (q : RSeq) (i : Nat) d v, rseqOf a = some q →
      RRan .array_get_d [a, .nat i, d] v → v = rbArrayGetD q i d
  | .list_all => RLListAll
  | .list_any => RLListAny
  | .list_filter => RLListFilter
  | .list_filter_map => RLListFilterMap
  | .list_head_d => RLListHeadD
  | .array_to_list => RLArrayToList
  | .array_extract => RLArrayExtract
  | .char_le => RLCharLe
  | .string_lt => RLStringLt
  | .char_of_nat => RLCharOfNat
  | .string_to_list => RLStringToList
  | .string_of_list => RLStringOfList
  | .string_intercalate => RLStringIntercalate
  | .enum_eq => RLEnumEq
  | .option_map => RLOptionMap
  | .array_size => RLArraySize
  | .array_get => RLArrayGet
  | .list_at => RLListAt
  | .list_done => RLListDone
  | .array_set => RLArraySet
  | .array_push => RLArrayPush
  | .list_take => RLListTake
  | .list_dropn => RLListDropn
  | .list_last => RLListLast
  | .list_erase_idx => RLListEraseIdx
  | .list_range => RLListRange
  | .panic_unless => RLPanicUnless
  | .index_zero => RLIndexZero
  | .index_add => RLIndexAdd
  | .array_foldl => RLArrayFoldl
  | .array_all => RLArrayAll
  | .char_val => RLCharVal
  | .string_to_utf8 => RLStringToUtf8
  | .n53_to_nat => RLN53ToNat
  | .list_get_bang => RLListGetBang
  | .map_empty => RLMapEmpty
  | .map_insert => RLMapInsert
  | .map_get_d => RLMapGetD
  | .map_get => RLMapGet
  | .map_contains => RLMapContains
  | .map_erase => RLMapErase
  | .map_union => RLMapUnion
  | .bool_eq => RLBoolEq
  | .nat_shr => RNatBin .nat_shr rbNatShr
  | .array_empty => RLArrayEmpty
  | .list_find => RLListFind
  | .array_modify => RLArrayModify
  | .array_erase_idx_bang => RLArrayEraseIdxBang
  | .list_merge_sort => RLListMergeSort
  | .sint 64 "add" => RSBin "add" fun x y => backendWrapRb 64 (rbAdd x y)
  | .sint 64 "sub" => RSBin "sub" fun x y => backendWrapRb 64 (rbSub x y)
  | .sint 64 "mul" => RSBin "mul" fun x y => backendWrapRb 64 (rbMul x y)
  | .sint 64 "div" => RSBin "div" fun x y => backendWrapRb 64 (rb_sint_div x y)
  | .sint 64 "mod" => RSBin "mod" fun x y => backendWrapRb 64 (rb_sint_mod x y)
  | .sint 64 "lt" => RSRel 64 "lt" rbLt
  | .sint 64 "le" => RSRel 64 "le" rbLe
  | .sint 64 "neg" => RSNeg
  | .sint 64 "of_nat" => RSOfNat
  | .sint 64 "to_sint8" => RSTo 64 8
  | .sint 64 "to_sint16" => RSTo 64 16
  | .sint 64 "to_sint32" => RSTo 64 32
  | .sint 8 "to_sint64" => RSTo 8 64
  | .sint 16 "to_sint64" => RSTo 16 64
  | .sint 32 "to_sint64" => RSTo 32 64
  | .sint w "eq" => RSRel w "eq" rbEq
  -- `UInt8`..`UInt64` (RubyUInt.lean)
  | .uint w "add" => RUBin w "add" (rb_u_add w)
  | .uint w "sub" => RUBin w "sub" (rb_u_sub w)
  | .uint w "mul" => RUBin w "mul" (rb_u_mul w)
  | .uint w "div" => RUBin w "div" rb_u_div
  | .uint w "mod" => RUBin w "mod" rb_u_mod
  | .uint w "and" => RUBin w "and" rb_u_and
  | .uint w "or" => RUBin w "or" rb_u_or
  | .uint w "xor" => RUBin w "xor" rb_u_xor
  | .uint w "shl" => RUBin w "shl" (rb_u_shl w)
  | .uint w "shr" => RUBin w "shr" (rb_u_shr w)
  | .uint w "not" => RUNot w
  | .uint w "eq" => RURel w "eq" rbEq
  | .uint w "lt" => RURel w "lt" rbLt
  | .uint w "le" => RURel w "le" rbLe
  | .uint w "to_nat" => RUToNat w
  | .uint w "of_nat" => RUOfNat w
  | _ => False


/-! ## The table, entry by entry -/

theorem rlink_nat_bin {op : Prim} {rt : Int → Int → Int} {f : Nat → Nat → Nat}
    (harm : ∀ {ap p s s' v} {a b : Val}, runM (evalPrimArms ap op [a, b]) p s = .ok (v, s') →
      ∃ x y, a = .nat x ∧ b = .nat y ∧ v = .nat (f x y) ∧ s' = s)
    (hspec : ∀ a b : Nat, rt a b = ((f a b : Nat) : Int)) : RNatBin op rt := by
  rintro a b v ⟨ap, p, s, s', h⟩
  obtain ⟨x, y, hx, hy, hv, -⟩ := harm (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; cases hy
  exact ⟨_, hv, (hspec a b).symm⟩

theorem rlink_int_bin {op : Prim} {rt : Int → Int → Int} {f : Int → Int → Int}
    (harm : ∀ {ap p s s' v} {a b : Val}, runM (evalPrimArms ap op [a, b]) p s = .ok (v, s') →
      ∃ x y, IntV a x ∧ IntV b y ∧ v = .int (f x y) ∧ s' = s)
    (hspec : ∀ a b : Int, rt a b = f a b) : RIntBin op rt := by
  rintro a b x y v hx hy ⟨ap, p, s, s', h⟩
  obtain ⟨x', y', hx', hy', hv, -⟩ := harm (evalPrim_ok _ _ _ _ _ _ _ h)
  rw [rintV_fun hx hx', rintV_fun hy hy', hspec, hv]

theorem rlink_nat_rel {op : Prim} {rt : Int → Int → Bool} {f : Nat → Nat → Bool}
    (harm : ∀ {ap p s s' v} {a b : Val}, runM (evalPrimArms ap op [a, b]) p s = .ok (v, s') →
      ∃ x y, a = .nat x ∧ b = .nat y ∧ v = .bool (f x y) ∧ s' = s)
    (hspec : ∀ a b : Nat, rt a b = f a b) : RNatRel op rt := by
  rintro a b v ⟨ap, p, s, s', h⟩
  obtain ⟨x, y, hx, hy, hv, -⟩ := harm (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; cases hy
  rw [hv, hspec]

theorem rlink_int_rel {op : Prim} {rt : Int → Int → Bool} {f : Int → Int → Bool}
    (harm : ∀ {ap p s s' v} {a b : Val}, runM (evalPrimArms ap op [a, b]) p s = .ok (v, s') →
      ∃ x y, IntV a x ∧ IntV b y ∧ v = .bool (f x y) ∧ s' = s)
    (hspec : ∀ a b : Int, rt a b = f a b) : RIntRel op rt := by
  rintro a b x y v hx hy ⟨ap, p, s, s', h⟩
  obtain ⟨x', y', hx', hy', hv, -⟩ := harm (evalPrim_ok _ _ _ _ _ _ _ h)
  rw [rintV_fun hx hx', rintV_fun hy hy', hspec, hv]

theorem rlink_nat_add : RubyLink .nat_add := rlink_nat_bin arms_nat_add (fun a b => by simp [rbAdd])
theorem rlink_nat_sub : RubyLink .nat_sub := rlink_nat_bin arms_nat_sub rb_nat_sub_eq
theorem rlink_nat_mul : RubyLink .nat_mul := rlink_nat_bin arms_nat_mul (fun a b => by simp [rbMul])
theorem rlink_nat_div : RubyLink .nat_div := rlink_nat_bin arms_nat_div rb_nat_div_eq
theorem rlink_nat_mod : RubyLink .nat_mod := rlink_nat_bin arms_nat_mod rb_nat_mod_eq
theorem rlink_nat_eq : RubyLink .nat_eq := rlink_nat_rel arms_nat_eq (fun a b => by simp [rbEq]; omega)
theorem rlink_nat_lt : RubyLink .nat_lt := rlink_nat_rel arms_nat_lt (fun a b => by simp [rbLt])
theorem rlink_nat_le : RubyLink .nat_le := rlink_nat_rel arms_nat_le (fun a b => by simp [rbLe])
theorem rlink_int_add : RubyLink .int_add := rlink_int_bin arms_int_add (fun _ _ => rfl)
theorem rlink_int_sub : RubyLink .int_sub := rlink_int_bin arms_int_sub (fun _ _ => rfl)
theorem rlink_int_mul : RubyLink .int_mul := rlink_int_bin arms_int_mul (fun _ _ => rfl)
theorem rlink_int_div : RubyLink .int_div := rlink_int_bin arms_int_div rb_int_div_eq
theorem rlink_int_mod : RubyLink .int_mod := rlink_int_bin arms_int_mod rb_int_mod_eq
theorem rlink_int_eq : RubyLink .int_eq := rlink_int_rel arms_int_eq (fun _ _ => rfl)
theorem rlink_int_lt : RubyLink .int_lt := rlink_int_rel arms_int_lt (fun _ _ => rfl)
theorem rlink_int_le : RubyLink .int_le := rlink_int_rel arms_int_le (fun _ _ => rfl)

theorem rlink_int_of_nat : RubyLink .int_of_nat := by
  rintro a v ⟨ap, p, s, s', h⟩
  obtain ⟨x, hx, hv, -⟩ := arms_int_of_nat (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; exact hv

theorem rlink_int_to_nat : RubyLink .int_to_nat := by
  rintro a x v hx ⟨ap, p, s, s', h⟩
  obtain ⟨y, hy, hv, -⟩ := arms_int_to_nat (evalPrim_ok _ _ _ _ _ _ _ h)
  rw [rintV_fun hx hy]
  exact ⟨_, hv, by unfold rbIntToNat; split <;> omega⟩

theorem rlink_int_nat_abs : RubyLink .int_nat_abs := by
  rintro a x v hx ⟨ap, p, s, s', h⟩
  obtain ⟨y, hy, hv, -⟩ := arms_int_nat_abs (evalPrim_ok _ _ _ _ _ _ _ h)
  rw [rintV_fun hx hy]
  exact ⟨_, hv, by unfold rbAbs; split <;> omega⟩

theorem rlink_int_neg : RubyLink .int_neg := by
  rintro a x v hx ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨y, s1, hy, rfl, -⟩ := un_arm h
  obtain ⟨hy, -⟩ := intOf_ok hy
  rw [rintV_fun hx hy]; rfl

theorem rlink_nat_max : RubyLink .nat_max := by
  rintro a b v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [natOf] at h
  simp only [pure_bind] at h
  exact ⟨_, (runM_pure_ok' h).1, by simp only [rbMax, Nat.max_def]; split <;> omega⟩

theorem rlink_nat_min : RubyLink .nat_min := by
  rintro a b v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [natOf] at h
  simp only [pure_bind] at h
  exact ⟨_, (runM_pure_ok' h).1, by simp only [rbMin, Nat.min_def]; split <;> omega⟩

theorem rlink_bool_not : RubyLink .bool_not := by
  rintro a v ⟨ap, p, s, s', h⟩
  obtain ⟨x, hx, hv, -⟩ := arms_bool_not (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx
  exact hv

theorem rlink_bool_and : RubyLink .bool_and := by
  rintro a b v ⟨ap, p, s, s', h⟩
  have := rb_arms_bool_bin (f := fun x y => x && y) (fun {_ _} => by unfold evalPrimArms; rfl)
    (evalPrim_ok _ _ _ _ _ _ _ h)
  rw [this]; cases a <;> rfl

theorem rlink_bool_or : RubyLink .bool_or := by
  rintro a b v ⟨ap, p, s, s', h⟩
  have := rb_arms_bool_bin (f := fun x y => x || y) (fun {_ _} => by unfold evalPrimArms; rfl)
    (evalPrim_ok _ _ _ _ _ _ _ h)
  rw [this]; cases a <;> rfl

theorem rlink_string_append : RubyLink .string_append := by
  rintro a b v ⟨ap, p, s, s', h⟩
  obtain ⟨x, y, hx, hy, hv, -⟩ := arms_string_append (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; cases hy
  exact hv

theorem rlink_string_eq : RubyLink .string_eq := by
  rintro a b v ⟨ap, p, s, s', h⟩
  obtain ⟨x, y, hx, hy, hv, -⟩ := arms_string_eq (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; cases hy
  exact hv

theorem rlink_nat_repr : RubyLink .nat_repr := by
  rintro a v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [natOf] at h
  simp only [pure_bind] at h
  rw [(runM_pure_ok' h).1]; rfl

theorem rlink_int_repr : RubyLink .int_repr := by
  rintro a x v hx ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨y, s1, hy, rfl, -⟩ := un_arm h
  obtain ⟨hy, -⟩ := intOf_ok hy
  rw [rintV_fun hx hy]; rfl

theorem rlink_prod_mk : RubyLink .prod_mk := by
  rintro a b v ⟨ap, p, s, s', h⟩
  exact (arms_prod_mk (evalPrim_ok _ _ _ _ _ _ _ h)).1

theorem rlink_prod_fst : RubyLink .prod_fst := by
  rintro a v ⟨ap, p, s, s', h⟩
  obtain ⟨x, y, rfl, rfl, -⟩ := arms_prod_fst (evalPrim_ok _ _ _ _ _ _ _ h)
  rfl

theorem rlink_prod_snd : RubyLink .prod_snd := by
  rintro a v ⟨ap, p, s, s', h⟩
  obtain ⟨x, y, rfl, rfl, -⟩ := arms_prod_snd (evalPrim_ok _ _ _ _ _ _ _ h)
  rfl

theorem rlink_except_ok : RubyLink .except_ok := by
  rintro a v ⟨ap, p, s, s', h⟩
  exact (arms_except_ok (evalPrim_ok _ _ _ _ _ _ _ h)).1

theorem rlink_except_error : RubyLink .except_error := by
  rintro a v ⟨ap, p, s, s', h⟩
  exact (arms_except_error (evalPrim_ok _ _ _ _ _ _ _ h)).1

theorem rlink_option_none : RubyLink .option_none := by
  rintro v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  exact (runM_pure_ok' h).1

theorem rlink_option_some : RubyLink .option_some := by
  rintro a v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  exact (runM_pure_ok' h).1

theorem rlink_option_is_some : RubyLink .option_is_some := by
  rintro o v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [optOf] at h
  rw [(runM_pure_ok' h).1]
  cases o <;> rfl

theorem rlink_option_is_none : RubyLink .option_is_none := by
  rintro o v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [optOf] at h
  exact (runM_pure_ok' h).1

theorem rlink_option_get_d : RubyLink .option_get_d := by
  rintro o d v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [optOf] at h
  rw [(runM_pure_ok' h).1]
  cases o <;> rfl

theorem rlink_list_nil : RubyLink .list_nil := by
  rintro v ⟨ap, p, s, s', h⟩
  exact (arms_list_nil (evalPrim_ok _ _ _ _ _ _ _ h)).1

theorem rlink_list_cons : RubyLink .list_cons := by
  rintro hd t q v hq ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  obtain ⟨-, hs⟩ := rseqOf_some hq
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨xs, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  rw [hs] at h1; cases h1
  rw [(runM_pure_ok' h2).1]
  cases q <;> simp [seqVal, rbCons, RSeq.val, RSeq.isArray]

theorem rlink_list_length : RubyLink .list_length := by
  rintro a q v hq ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  obtain ⟨-, hs⟩ := rseqOf_some hq
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨xs, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  rw [hs] at h1; cases h1
  rw [(runM_pure_ok' h2).1]
  cases q <;> simp [rbListLength, rbLenLoop_eq]

theorem rlink_list_is_empty : RubyLink .list_is_empty := by
  rintro a q v hq ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  obtain ⟨-, hs⟩ := rseqOf_some hq
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨xs, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  rw [hs] at h1; cases h1
  rw [(runM_pure_ok' h2).1]
  cases q <;> simp [rbListIsEmpty]

theorem rlink_list_reverse : RubyLink .list_reverse := by
  rintro a q v hq ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  obtain ⟨-, hs⟩ := rseqOf_some hq
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨xs, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  rw [hs] at h1; cases h1
  rw [(runM_pure_ok' h2).1]
  cases q <;> simp [rbListReverse, rbRevLoop_eq, seqVal, RSeq.val, RSeq.isArray]

theorem rbListAppend_val (q r : RSeq) : (rbListAppend q r).val =
    seqVal (q.isArray && r.isArray)
      ((match q with | .arr xs => xs | .chain xs => xs) ++ (match r with | .arr xs => xs | .chain xs => xs)) := by
  cases q with
  | arr xs => cases r <;> simp [rbListAppend, rbArrayToListAux, rbSeqA_eq, rbOnto_eq, seqVal, RSeq.val, RSeq.isArray]
  | chain xs =>
    cases xs with
    | nil => cases r <;> simp [rbListAppend, seqVal, RSeq.val, RSeq.isArray]
    | cons x xs => cases r <;> simp [rbListAppend, rbArrayToListAux, rbSeqA_eq, rbOnto_eq, seqVal, RSeq.val, RSeq.isArray]

theorem rlink_list_append : RubyLink .list_append := by
  rintro a b q r v hq hr ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  obtain ⟨-, hs⟩ := rseqOf_some hq
  obtain ⟨-, ht⟩ := rseqOf_some hr
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨xs, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  rw [hs] at h1; cases h1
  obtain ⟨⟨ys, arr2⟩, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
  rw [ht] at h3; cases h3
  rw [(runM_pure_ok' h4).1, rbListAppend_val]
  cases q <;> cases r <;> rfl

theorem rbFoldl_eq (ap : Val → List Val → EvalM Val) (f : Val) :
    ∀ (acc : Val) (xs : List Val), rbFoldl ap f acc xs = xs.foldlM (fun acc x => ap f [acc, x]) acc
  | _, [] => rfl
  | acc, x :: xs => by
    simp only [rbFoldl, rbYield, List.foldlM_cons]
    congr 1; funext a; exact rbFoldl_eq ap f a xs

theorem rbMapLoop_eq (ap : Val → List Val → EvalM Val) (f : Val) :
    ∀ (out xs : List Val), rbMapLoop ap f out xs = (do let ys ← xs.mapM (fun x => ap f [x]); pure (out ++ ys))
  | out, [] => by simp [rbMapLoop]
  | out, x :: xs => by
    simp only [rbMapLoop, rbYield, List.mapM_cons, bind_assoc, pure_bind]
    congr 1; funext y
    rw [rbMapLoop_eq ap f (out ++ [y]) xs]
    congr 1; funext ys
    simp

theorem rlink_list_foldl : RubyLink .list_foldl := by
  intro ap p s s' f init a q v hq h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  obtain ⟨-, hs⟩ := rseqOf_some hq
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨xs, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  rw [hs] at h1; cases h1
  cases q <;> simpa [rbListFoldl, rbFoldl_eq] using h2

theorem rlink_list_map : RubyLink .list_map := by
  intro ap p s s' f a q v hq h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  obtain ⟨-, hs⟩ := rseqOf_some hq
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨xs, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  rw [hs] at h1; cases h1
  cases q <;> simpa [rbListMap, rbMapLoop_eq, rbListOfArray, rbOnto_eq, seqVal, RSeq.val, RSeq.isArray] using h2

theorem rlink_string_length : RubyLink .string_length := by
  rintro t v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [strOf] at h
  simp only [pure_bind] at h
  exact ⟨_, (runM_pure_ok' h).1, rfl⟩

theorem rlink_char_to_nat : RubyLink .char_to_nat := by
  rintro c v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [charOf] at h
  simp only [pure_bind] at h
  exact ⟨_, (runM_pure_ok' h).1, rfl⟩

theorem rlink_char_eq : RubyLink .char_eq := by
  rintro a b v ⟨ap, p, s, s', h⟩
  obtain ⟨x, y, hx, hy, hv, -⟩ := arms_char_eq (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; cases hy
  exact hv

theorem rbArrayGetD_eq (xs : List Val) (i : Nat) (d : Val) :
    rbArrayGetD (.arr xs) i d = (xs[i]?).getD d ∧ rbArrayGetD (.chain xs) i d = (xs[i]?).getD d := by
  unfold rbArrayGetD
  simp only [rbSeqA_eq]
  by_cases hi : i < xs.length
  · simp [hi]
  · simp [hi]

theorem rlink_array_get_d : RubyLink .array_get_d := by
  rintro a q i d v hq ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h
  cases a <;> simp [rseqOf] at hq <;> subst hq
  · dsimp only [arrayOf, natOf] at h
    simp only [pure_bind] at h
    rw [(runM_pure_ok' h).1, (rbArrayGetD_eq _ i d).2]
    simp
  · dsimp only [arrayOf, natOf] at h
    simp only [pure_bind] at h
    rw [(runM_pure_ok' h).1, (rbArrayGetD_eq _ i d).1]
    simp

set_option maxRecDepth 10000 in
/-- **Every primitive of the table is linked.** -/
theorem rubyLink_of_linked {op : Prim} (h : rubyLinked op = true) : RubyLink op := by
  cases op
  case nat_add => exact rlink_nat_add
  case nat_sub => exact rlink_nat_sub
  case nat_mul => exact rlink_nat_mul
  case nat_div => exact rlink_nat_div
  case nat_mod => exact rlink_nat_mod
  case nat_eq => exact rlink_nat_eq
  case nat_lt => exact rlink_nat_lt
  case nat_le => exact rlink_nat_le
  case int_add => exact rlink_int_add
  case int_sub => exact rlink_int_sub
  case int_mul => exact rlink_int_mul
  case int_div => exact rlink_int_div
  case int_mod => exact rlink_int_mod
  case int_eq => exact rlink_int_eq
  case int_lt => exact rlink_int_lt
  case int_le => exact rlink_int_le
  case int_of_nat => exact rlink_int_of_nat
  case int_to_nat => exact rlink_int_to_nat
  case int_nat_abs => exact rlink_int_nat_abs
  case int_neg => exact rlink_int_neg
  case nat_max => exact rlink_nat_max
  case nat_min => exact rlink_nat_min
  case bool_not => exact rlink_bool_not
  case bool_and => exact rlink_bool_and
  case bool_or => exact rlink_bool_or
  case string_append => exact rlink_string_append
  case string_eq => exact rlink_string_eq
  case nat_repr => exact rlink_nat_repr
  case int_repr => exact rlink_int_repr
  case prod_mk => exact rlink_prod_mk
  case prod_fst => exact rlink_prod_fst
  case prod_snd => exact rlink_prod_snd
  case except_ok => exact rlink_except_ok
  case except_error => exact rlink_except_error
  case option_none => exact rlink_option_none
  case option_some => exact rlink_option_some
  case option_is_some => exact rlink_option_is_some
  case option_is_none => exact rlink_option_is_none
  case option_get_d => exact rlink_option_get_d
  case list_nil => exact rlink_list_nil
  case list_cons => exact rlink_list_cons
  case list_length => exact rlink_list_length
  case list_is_empty => exact rlink_list_is_empty
  case list_reverse => exact rlink_list_reverse
  case list_append => exact rlink_list_append
  case list_foldl => exact rlink_list_foldl
  case list_map => exact rlink_list_map
  case string_length => exact rlink_string_length
  case char_to_nat => exact rlink_char_to_nat
  case char_eq => exact rlink_char_eq
  case array_get_d => exact rlink_array_get_d
  case list_all => exact rlink_list_all
  case list_any => exact rlink_list_any
  case list_filter => exact rlink_list_filter
  case list_filter_map => exact rlink_list_filter_map
  case list_head_d => exact rlink_list_head_d
  case array_to_list => exact rlink_array_to_list
  case array_extract => exact rlink_array_extract
  case char_le => exact rlink_char_le
  case string_lt => exact rlink_string_lt
  case char_of_nat => exact rlink_char_of_nat
  case string_to_list => exact rlink_string_to_list
  case string_of_list => exact rlink_string_of_list
  case string_intercalate => exact rlink_string_intercalate
  case enum_eq => exact rlink_enum_eq
  case option_map => exact rlink_option_map
  case array_size => exact rlink_array_size
  case array_get => exact rlink_array_get
  case list_at => exact rlink_list_at
  case list_done => exact rlink_list_done
  case array_set => exact rlink_array_set
  case array_push => exact rlink_array_push
  case list_take => exact rlink_list_take
  case list_dropn => exact rlink_list_dropn
  case list_last => exact rlink_list_last
  case list_erase_idx => exact rlink_list_erase_idx
  case list_range => exact rlink_list_range
  case panic_unless => exact rlink_panic_unless
  case index_zero => exact rlink_index_zero
  case index_add => exact rlink_index_add
  case array_foldl => exact rlink_array_foldl
  case array_all => exact rlink_array_all
  case char_val => exact rlink_char_val
  case string_to_utf8 => exact rlink_string_to_utf8
  case n53_to_nat => exact rlink_n53_to_nat
  case list_get_bang => exact rlink_list_get_bang
  case map_empty => exact rlink_map_empty
  case map_insert => exact rlink_map_insert
  case map_get_d => exact rlink_map_get_d
  case map_get => exact rlink_map_get
  case map_contains => exact rlink_map_contains
  case map_erase => exact rlink_map_erase
  case map_union => exact rlink_map_union
  case bool_eq => exact rlink_bool_eq
  case nat_shr => exact rlink_nat_shr
  case array_empty => exact rlink_array_empty
  case list_find => exact rlink_list_find
  case array_modify => exact rlink_array_modify
  case array_erase_idx_bang => exact rlink_array_erase_idx_bang
  case list_merge_sort => exact rlink_list_merge_sort
  case sint w op =>
    have hop : (w = 64 ∧ (op = "add" ∨ op = "sub" ∨ op = "mul" ∨ op = "div" ∨ op = "mod" ∨ op = "lt" ∨
        op = "le" ∨ op = "neg" ∨ op = "of_nat" ∨ op = "to_sint8" ∨ op = "to_sint16" ∨ op = "to_sint32")) ∨
        ((w = 8 ∨ w = 16 ∨ w = 32) ∧ op = "to_sint64") ∨
        ((w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) ∧ op = "eq") := by
      simp [rubyLinked, rubyLinkedPrims] at h <;> grind
    rcases hop with ⟨rfl, hop⟩ | ⟨hw, rfl⟩ | ⟨hw, rfl⟩
    · rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact rlink_sint64_add
      · exact rlink_sint64_sub
      · exact rlink_sint64_mul
      · exact rlink_sint64_div
      · exact rlink_sint64_mod
      · exact rlink_sint64_lt
      · exact rlink_sint64_le
      · exact rlink_sint64_neg
      · exact rlink_sint64_of_nat
      · exact rlink_sint_to (by decide) (by decide)
      · exact rlink_sint_to (by decide) (by decide)
      · exact rlink_sint_to (by decide) (by decide)
    · rcases hw with rfl | rfl | rfl <;> exact rlink_sint_to (by decide) (by decide)
    · rcases hw with rfl | rfl | rfl | rfl <;> exact rlink_sint_eq (by decide)
  case uint w op =>
    have hop : op = "add" ∨ op = "sub" ∨ op = "mul" ∨ op = "div" ∨ op = "mod" ∨ op = "and" ∨
        op = "or" ∨ op = "xor" ∨ op = "shl" ∨ op = "shr" ∨ op = "not" ∨ op = "eq" ∨ op = "lt" ∨
        op = "le" ∨ op = "to_nat" ∨ op = "of_nat" := by
      simp [rubyLinked, rubyLinkedPrims] at h <;> grind
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rlink_uint_add w
    · exact rlink_uint_sub w
    · exact rlink_uint_mul w
    · exact rlink_uint_div w
    · exact rlink_uint_mod w
    · exact rlink_uint_and w
    · exact rlink_uint_or w
    · exact rlink_uint_xor w
    · exact rlink_uint_shl w
    · exact rlink_uint_shr w
    · exact rlink_uint_not w
    · exact rlink_uint_eq w
    · exact rlink_uint_lt w
    · exact rlink_uint_le w
    · exact rlink_uint_to_nat w
    · exact rlink_uint_of_nat w
  all_goals first | exact absurd h (by decide) | simp [rubyLinked, rubyLinkedPrims] at h

end Correctness.EndToEnd

/-- info: 'Correctness.EndToEnd.rubyLink_of_linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.EndToEnd.rubyLink_of_linked
