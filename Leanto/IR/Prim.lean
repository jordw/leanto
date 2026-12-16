import Lean.Data.Json

/-!
# Primitive operations

`Prim` names every runtime primitive the IR calls (`Expr.prim`). The
runtime name a backend derives its generated function names from is
`Prim.name`, which reproduces the strings the compiler always used (`nat_add`,
`uint8_add`, `option_some_boxed`, …). `Prim.ofString?` is its inverse.

Some families keep their operation as data so the constructor count stays
under Lean's limit of 244 constructors per inductive (the runtime's tag
width): `FloatPrim` (`float_<op>`) and `TmapPrim` (`tmap_<op>`) are
sub-inductives, and `uint` / `sint` take the `uint<bits>_<op>` /
`sint<bits>_<op>` operation as a string (the backends classify it,
`Leanto.Backend.Common.uintOp?`).

Adding a primitive: add a constructor, its name in `Prim.name`, and an entry
in `Prim.all`; the checks below then test the round trip. A pass or backend
that matches on `Prim` is checked for exhaustiveness by Lean.
-/

namespace Leanto.IR

/-- The `float_<op>` primitives: IEEE-754 binary64 `float_<op>`. Its `name` is `float_<op>`. -/
inductive FloatPrim where
  | abs
  | add
  | ceil
  | div
  | eq
  | floor
  | from_int16
  | from_int32
  | from_int64
  | from_int8
  | from_uint16
  | from_uint32
  | from_uint64
  | from_uint8
  | is_finite
  | is_inf
  | is_nan
  | le
  | lt
  | max
  | min
  | mul
  | neg
  | of_bits
  | of_int
  | of_nat
  | of_scientific
  | pow
  | round
  | sqrt
  | sub
  | to_bits
  | to_int16
  | to_int32
  | to_int64
  | to_int8
  | to_string
  | to_uint16
  | to_uint32
  | to_uint64
  | to_uint8
  deriving BEq, DecidableEq, Repr, Inhabited

namespace FloatPrim

/-- The runtime name. -/
def name : FloatPrim → String
  | abs => "float_abs"
  | add => "float_add"
  | ceil => "float_ceil"
  | div => "float_div"
  | eq => "float_eq"
  | floor => "float_floor"
  | from_int16 => "float_from_int16"
  | from_int32 => "float_from_int32"
  | from_int64 => "float_from_int64"
  | from_int8 => "float_from_int8"
  | from_uint16 => "float_from_uint16"
  | from_uint32 => "float_from_uint32"
  | from_uint64 => "float_from_uint64"
  | from_uint8 => "float_from_uint8"
  | is_finite => "float_is_finite"
  | is_inf => "float_is_inf"
  | is_nan => "float_is_nan"
  | le => "float_le"
  | lt => "float_lt"
  | max => "float_max"
  | min => "float_min"
  | mul => "float_mul"
  | neg => "float_neg"
  | of_bits => "float_of_bits"
  | of_int => "float_of_int"
  | of_nat => "float_of_nat"
  | of_scientific => "float_of_scientific"
  | pow => "float_pow"
  | round => "float_round"
  | sqrt => "float_sqrt"
  | sub => "float_sub"
  | to_bits => "float_to_bits"
  | to_int16 => "float_to_int16"
  | to_int32 => "float_to_int32"
  | to_int64 => "float_to_int64"
  | to_int8 => "float_to_int8"
  | to_string => "float_to_string"
  | to_uint16 => "float_to_uint16"
  | to_uint32 => "float_to_uint32"
  | to_uint64 => "float_to_uint64"
  | to_uint8 => "float_to_uint8"

/-- Every such primitive. -/
def allOps : List FloatPrim := [abs, add, ceil, div, eq, floor, from_int16, from_int32, from_int64, from_int8, from_uint16, from_uint32, from_uint64, from_uint8, is_finite, is_inf, is_nan, le, lt, max, min, mul, neg, of_bits, of_int, of_nat, of_scientific, pow, round, sqrt, sub, to_bits, to_int16, to_int32, to_int64, to_int8, to_string, to_uint16, to_uint32, to_uint64, to_uint8]

end FloatPrim

/-- The `tmap_<op>` primitives: the `tmap_<op>` table (ordered map) primitives. Its `name` is `tmap_<op>`. -/
inductive TmapPrim where
  | all
  | any
  | contains
  | empty
  | erase
  | filter
  | foldl
  | get
  | get_d
  | insert
  | is_empty
  | keys
  | max_key
  | min_key
  | of_list
  | set_all
  | set_any
  | set_filter
  | set_foldl
  | set_of_list
  | size
  | to_list
  | values
  deriving BEq, DecidableEq, Repr, Inhabited

namespace TmapPrim

/-- The runtime name. -/
def name : TmapPrim → String
  | all => "tmap_all"
  | any => "tmap_any"
  | contains => "tmap_contains"
  | empty => "tmap_empty"
  | erase => "tmap_erase"
  | filter => "tmap_filter"
  | foldl => "tmap_foldl"
  | get => "tmap_get"
  | get_d => "tmap_get_d"
  | insert => "tmap_insert"
  | is_empty => "tmap_is_empty"
  | keys => "tmap_keys"
  | max_key => "tmap_max_key"
  | min_key => "tmap_min_key"
  | of_list => "tmap_of_list"
  | set_all => "tmap_set_all"
  | set_any => "tmap_set_any"
  | set_filter => "tmap_set_filter"
  | set_foldl => "tmap_set_foldl"
  | set_of_list => "tmap_set_of_list"
  | size => "tmap_size"
  | to_list => "tmap_to_list"
  | values => "tmap_values"

/-- Every such primitive. -/
def allOps : List TmapPrim := [all, any, contains, empty, erase, filter, foldl, get, get_d, insert, is_empty, keys, max_key, min_key, of_list, set_all, set_any, set_filter, set_foldl, set_of_list, size, to_list, values]

end TmapPrim

/-- A runtime primitive. -/
inductive Prim where
  | «&keep»
  | «&lam»
  | «&try»
  | __adopt
  | «__freeze?»
  | __fz
  | «__own?»
  | array_all
  | array_any
  | array_empty
  | array_erase_idx_bang
  | array_extract
  | array_filter
  | array_foldl
  | array_freeze
  | array_get
  | array_get_d
  | array_modify
  | array_own
  | array_push
  | array_push_owned
  | array_set
  | array_set_owned
  | array_size
  | array_to_list
  | array_to_list_aux
  | bool_and
  | bool_eq
  | bool_not
  | bool_or
  | char_eq
  | char_le
  | char_lt
  | char_of_nat
  | char_to_nat
  | char_val
  | consume_arg
  | consume_ret
  | enum_eq
  | except_error
  | except_ok
  | freeze_fields
  | go_err
  | go_is_error
  | go_value
  | i53_add
  | i53_div
  | i53_eq
  | i53_le
  | i53_lit
  | i53_lt
  | i53_max
  | i53_min
  | i53_mod
  | i53_mul
  | i53_neg
  | i53_of_int
  | i53_of_nat
  | i53_sub
  | i53_to_int
  | i53_to_n53
  | index_add
  | index_lt
  | index_zero
  | int_add
  | int_div
  | int_eq
  | int_le
  | int_lt
  | int_mod
  | int_mul
  | int_nat_abs
  | int_neg
  | int_of_nat
  | int_repr
  | int_sub
  | int_to_nat
  | list_all
  | list_any
  | list_append
  | list_append_owned
  | list_at
  | list_cons
  | list_contains
  | list_done
  | list_drop
  | list_dropn
  | list_elem
  | list_erase_idx
  | list_filter
  | list_filter_map
  | list_filter_map_boxed
  | list_find
  | list_find_boxed
  | list_foldl
  | list_foldr
  | list_get_bang
  /-- `List.get?Internal` (`xs[i]?` on a `List`), where lists are chains of cells
  (`seqKinds`): Lean's walk, `i` cells from the head -/
  | list_get_opt
  | list_head
  | list_head_boxed
  | list_head_d
  | list_is_empty
  | list_last
  | list_last_boxed
  | list_length
  | list_map
  | list_map_idx
  | list_merge_sort
  | list_nil
  | list_partition
  | list_range
  | list_replicate
  | list_rev_own
  | list_reverse
  | list_sum
  | list_take
  | list_unrev
  | list_zip
  | list_zip_idx
  | list_zip_with
  | map_all
  | map_alter
  | map_alter_boxed
  | map_any
  | map_contains
  | map_diff
  | map_empty
  | map_erase
  | map_filter
  | map_get
  | map_get_boxed
  | map_get_d
  | map_get_present
  | map_insert
  | map_insert_if_new
  | map_insert_many
  | map_inter
  | map_is_empty
  | map_keys
  | map_list
  | map_modify
  | map_of_list
  | map_size
  | map_to_list
  | map_union
  | map_values
  | n53_add
  | n53_div
  | n53_eq
  | n53_le
  | n53_lit
  | n53_lt
  | n53_max
  | n53_min
  | n53_mod
  | n53_mul
  | n53_of_nat
  | n53_sub
  | n53_to_i53
  | n53_to_nat
  | nat_add
  | nat_div
  | nat_eq
  | nat_land
  | nat_le
  | nat_lor
  | nat_lt
  | nat_max
  | nat_min
  | nat_mod
  | nat_mul
  | nat_pow
  | nat_repr
  | nat_shl
  | nat_shr
  | nat_sub
  | nat_xor
  | option_get_d
  | option_get_d_boxed
  | option_is_none
  | option_is_some
  | option_map
  | option_map_boxed_both
  | option_map_boxed_in
  | option_map_boxed_out
  | option_map_by_f
  | option_none
  | option_some
  | option_some_boxed
  | panic
  | panic_unless
  | prod_fst
  | prod_mk
  | prod_snd
  | set_all
  | set_any
  | set_eq
  | set_filter
  | set_insert_many
  | set_of_list
  | set_owned
  | stack_new
  | stack_pop
  | stack_push
  | stack_take
  | stack_top
  | strbuf_add
  | strbuf_append
  | strbuf_of
  | strbuf_push
  | strbuf_str
  | string_append
  | string_contains
  | string_eq
  | string_extract
  | string_find
  | string_find_str
  | string_get
  | string_intercalate
  | string_is_valid
  | string_length
  | string_lt
  | string_of_list
  | string_prev
  | string_push
  | string_replace
  | string_rev_find
  | string_singleton
  | string_split_on
  | string_to_list
  | string_to_utf8
  | string_utf8_size
  | «unwind·»
  /-- A `float_<op>` primitive. -/
  | float (p : FloatPrim)
  /-- A `tmap_<op>` primitive. -/
  | tmap (p : TmapPrim)
  /-- A fixed-width unsigned primitive `uint<bits>_<op>` (`op` as in `uint8_add`:
  `add`, `to_nat`, `to_sint16`, …). The operation is a string: the families
  are classified by the backends (`Leanto.Backend.Common.uintOp?`). -/
  | uint (bits : Nat) (op : String)
  /-- A fixed-width signed primitive `sint<bits>_<op>` (`op` as in `sint8_add`). -/
  | sint (bits : Nat) (op : String)
  deriving BEq, DecidableEq, Repr, Inhabited

namespace Prim

/-- The runtime name: what backends derive generated function names from. -/
def name : Prim → String
  | «&keep» => "&keep"
  | «&lam» => "&lam"
  | «&try» => "&try"
  | __adopt => "__adopt"
  | «__freeze?» => "__freeze?"
  | __fz => "__fz"
  | «__own?» => "__own?"
  | array_all => "array_all"
  | array_any => "array_any"
  | array_empty => "array_empty"
  | array_erase_idx_bang => "array_erase_idx_bang"
  | array_extract => "array_extract"
  | array_filter => "array_filter"
  | array_foldl => "array_foldl"
  | array_freeze => "array_freeze"
  | array_get => "array_get"
  | array_get_d => "array_get_d"
  | array_modify => "array_modify"
  | array_own => "array_own"
  | array_push => "array_push"
  | array_push_owned => "array_push_owned"
  | array_set => "array_set"
  | array_set_owned => "array_set_owned"
  | array_size => "array_size"
  | array_to_list => "array_to_list"
  | array_to_list_aux => "array_to_list_aux"
  | bool_and => "bool_and"
  | bool_eq => "bool_eq"
  | bool_not => "bool_not"
  | bool_or => "bool_or"
  | char_eq => "char_eq"
  | char_le => "char_le"
  | char_lt => "char_lt"
  | char_of_nat => "char_of_nat"
  | char_to_nat => "char_to_nat"
  | char_val => "char_val"
  | consume_arg => "consume_arg"
  | consume_ret => "consume_ret"
  | enum_eq => "enum_eq"
  | except_error => "except_error"
  | except_ok => "except_ok"
  | freeze_fields => "freeze_fields"
  | go_err => "go_err"
  | go_is_error => "go_is_error"
  | go_value => "go_value"
  | i53_add => "i53_add"
  | i53_div => "i53_div"
  | i53_eq => "i53_eq"
  | i53_le => "i53_le"
  | i53_lit => "i53_lit"
  | i53_lt => "i53_lt"
  | i53_max => "i53_max"
  | i53_min => "i53_min"
  | i53_mod => "i53_mod"
  | i53_mul => "i53_mul"
  | i53_neg => "i53_neg"
  | i53_of_int => "i53_of_int"
  | i53_of_nat => "i53_of_nat"
  | i53_sub => "i53_sub"
  | i53_to_int => "i53_to_int"
  | i53_to_n53 => "i53_to_n53"
  | index_add => "index_add"
  | index_lt => "index_lt"
  | index_zero => "index_zero"
  | int_add => "int_add"
  | int_div => "int_div"
  | int_eq => "int_eq"
  | int_le => "int_le"
  | int_lt => "int_lt"
  | int_mod => "int_mod"
  | int_mul => "int_mul"
  | int_nat_abs => "int_nat_abs"
  | int_neg => "int_neg"
  | int_of_nat => "int_of_nat"
  | int_repr => "int_repr"
  | int_sub => "int_sub"
  | int_to_nat => "int_to_nat"
  | list_all => "list_all"
  | list_any => "list_any"
  | list_append => "list_append"
  | list_append_owned => "list_append_owned"
  | list_at => "list_at"
  | list_cons => "list_cons"
  | list_contains => "list_contains"
  | list_done => "list_done"
  | list_drop => "list_drop"
  | list_dropn => "list_dropn"
  | list_elem => "list_elem"
  | list_erase_idx => "list_erase_idx"
  | list_filter => "list_filter"
  | list_filter_map => "list_filter_map"
  | list_filter_map_boxed => "list_filter_map_boxed"
  | list_find => "list_find"
  | list_find_boxed => "list_find_boxed"
  | list_foldl => "list_foldl"
  | list_foldr => "list_foldr"
  | list_get_bang => "list_get_bang"
  | list_get_opt => "list_get_opt"
  | list_head => "list_head"
  | list_head_boxed => "list_head_boxed"
  | list_head_d => "list_head_d"
  | list_is_empty => "list_is_empty"
  | list_last => "list_last"
  | list_last_boxed => "list_last_boxed"
  | list_length => "list_length"
  | list_map => "list_map"
  | list_map_idx => "list_map_idx"
  | list_merge_sort => "list_merge_sort"
  | list_nil => "list_nil"
  | list_partition => "list_partition"
  | list_range => "list_range"
  | list_replicate => "list_replicate"
  | list_rev_own => "list_rev_own"
  | list_reverse => "list_reverse"
  | list_sum => "list_sum"
  | list_take => "list_take"
  | list_unrev => "list_unrev"
  | list_zip => "list_zip"
  | list_zip_idx => "list_zip_idx"
  | list_zip_with => "list_zip_with"
  | map_all => "map_all"
  | map_alter => "map_alter"
  | map_alter_boxed => "map_alter_boxed"
  | map_any => "map_any"
  | map_contains => "map_contains"
  | map_diff => "map_diff"
  | map_empty => "map_empty"
  | map_erase => "map_erase"
  | map_filter => "map_filter"
  | map_get => "map_get"
  | map_get_boxed => "map_get_boxed"
  | map_get_d => "map_get_d"
  | map_get_present => "map_get_present"
  | map_insert => "map_insert"
  | map_insert_if_new => "map_insert_if_new"
  | map_insert_many => "map_insert_many"
  | map_inter => "map_inter"
  | map_is_empty => "map_is_empty"
  | map_keys => "map_keys"
  | map_list => "map_list"
  | map_modify => "map_modify"
  | map_of_list => "map_of_list"
  | map_size => "map_size"
  | map_to_list => "map_to_list"
  | map_union => "map_union"
  | map_values => "map_values"
  | n53_add => "n53_add"
  | n53_div => "n53_div"
  | n53_eq => "n53_eq"
  | n53_le => "n53_le"
  | n53_lit => "n53_lit"
  | n53_lt => "n53_lt"
  | n53_max => "n53_max"
  | n53_min => "n53_min"
  | n53_mod => "n53_mod"
  | n53_mul => "n53_mul"
  | n53_of_nat => "n53_of_nat"
  | n53_sub => "n53_sub"
  | n53_to_i53 => "n53_to_i53"
  | n53_to_nat => "n53_to_nat"
  | nat_add => "nat_add"
  | nat_div => "nat_div"
  | nat_eq => "nat_eq"
  | nat_land => "nat_land"
  | nat_le => "nat_le"
  | nat_lor => "nat_lor"
  | nat_lt => "nat_lt"
  | nat_max => "nat_max"
  | nat_min => "nat_min"
  | nat_mod => "nat_mod"
  | nat_mul => "nat_mul"
  | nat_pow => "nat_pow"
  | nat_repr => "nat_repr"
  | nat_shl => "nat_shl"
  | nat_shr => "nat_shr"
  | nat_sub => "nat_sub"
  | nat_xor => "nat_xor"
  | option_get_d => "option_get_d"
  | option_get_d_boxed => "option_get_d_boxed"
  | option_is_none => "option_is_none"
  | option_is_some => "option_is_some"
  | option_map => "option_map"
  | option_map_boxed_both => "option_map_boxed_both"
  | option_map_boxed_in => "option_map_boxed_in"
  | option_map_boxed_out => "option_map_boxed_out"
  | option_map_by_f => "option_map_by_f"
  | option_none => "option_none"
  | option_some => "option_some"
  | option_some_boxed => "option_some_boxed"
  | panic => "panic"
  | panic_unless => "panic_unless"
  | prod_fst => "prod_fst"
  | prod_mk => "prod_mk"
  | prod_snd => "prod_snd"
  | set_all => "set_all"
  | set_any => "set_any"
  | set_eq => "set_eq"
  | set_filter => "set_filter"
  | set_insert_many => "set_insert_many"
  | set_of_list => "set_of_list"
  | set_owned => "set_owned"
  | stack_new => "stack_new"
  | stack_pop => "stack_pop"
  | stack_push => "stack_push"
  | stack_take => "stack_take"
  | stack_top => "stack_top"
  | strbuf_add => "strbuf_add"
  | strbuf_append => "strbuf_append"
  | strbuf_of => "strbuf_of"
  | strbuf_push => "strbuf_push"
  | strbuf_str => "strbuf_str"
  | string_append => "string_append"
  | string_contains => "string_contains"
  | string_eq => "string_eq"
  | string_extract => "string_extract"
  | string_find => "string_find"
  | string_find_str => "string_find_str"
  | string_get => "string_get"
  | string_intercalate => "string_intercalate"
  | string_is_valid => "string_is_valid"
  | string_length => "string_length"
  | string_lt => "string_lt"
  | string_of_list => "string_of_list"
  | string_prev => "string_prev"
  | string_push => "string_push"
  | string_replace => "string_replace"
  | string_rev_find => "string_rev_find"
  | string_singleton => "string_singleton"
  | string_split_on => "string_split_on"
  | string_to_list => "string_to_list"
  | string_to_utf8 => "string_to_utf8"
  | string_utf8_size => "string_utf8_size"
  | «unwind·» => "unwind·"
  | float p => p.name
  | tmap p => p.name
  | uint bits op => s!"uint{bits}_{op}"
  | sint bits op => s!"sint{bits}_{op}"

instance : ToString Prim := ⟨name⟩

/-- Every fixed-name primitive (the families are not listed). -/
def all : List Prim := [
  «&keep»,
  «&lam»,
  «&try»,
  __adopt,
  «__freeze?»,
  __fz,
  «__own?»,
  array_all,
  array_any,
  array_empty,
  array_erase_idx_bang,
  array_extract,
  array_filter,
  array_foldl,
  array_freeze,
  array_get,
  array_get_d,
  array_modify,
  array_own,
  array_push,
  array_push_owned,
  array_set,
  array_set_owned,
  array_size,
  array_to_list,
  array_to_list_aux,
  bool_and,
  bool_eq,
  bool_not,
  bool_or,
  char_eq,
  char_le,
  char_lt,
  char_of_nat,
  char_to_nat,
  char_val,
  consume_arg,
  consume_ret,
  enum_eq,
  except_error,
  except_ok,
  freeze_fields,
  go_err,
  go_is_error,
  go_value,
  i53_add,
  i53_div,
  i53_eq,
  i53_le,
  i53_lit,
  i53_lt,
  i53_max,
  i53_min,
  i53_mod,
  i53_mul,
  i53_neg,
  i53_of_int,
  i53_of_nat,
  i53_sub,
  i53_to_int,
  i53_to_n53,
  index_add,
  index_lt,
  index_zero,
  int_add,
  int_div,
  int_eq,
  int_le,
  int_lt,
  int_mod,
  int_mul,
  int_nat_abs,
  int_neg,
  int_of_nat,
  int_repr,
  int_sub,
  int_to_nat,
  list_all,
  list_any,
  list_append,
  list_append_owned,
  list_at,
  list_cons,
  list_contains,
  list_done,
  list_drop,
  list_dropn,
  list_elem,
  list_erase_idx,
  list_filter,
  list_filter_map,
  list_filter_map_boxed,
  list_find,
  list_find_boxed,
  list_foldl,
  list_foldr,
  list_get_bang,
  list_get_opt,
  list_head,
  list_head_boxed,
  list_head_d,
  list_is_empty,
  list_last,
  list_last_boxed,
  list_length,
  list_map,
  list_map_idx,
  list_merge_sort,
  list_nil,
  list_partition,
  list_range,
  list_replicate,
  list_rev_own,
  list_reverse,
  list_sum,
  list_take,
  list_unrev,
  list_zip,
  list_zip_idx,
  list_zip_with,
  map_all,
  map_alter,
  map_alter_boxed,
  map_any,
  map_contains,
  map_diff,
  map_empty,
  map_erase,
  map_filter,
  map_get,
  map_get_boxed,
  map_get_d,
  map_get_present,
  map_insert,
  map_insert_if_new,
  map_insert_many,
  map_inter,
  map_is_empty,
  map_keys,
  map_list,
  map_modify,
  map_of_list,
  map_size,
  map_to_list,
  map_union,
  map_values,
  n53_add,
  n53_div,
  n53_eq,
  n53_le,
  n53_lit,
  n53_lt,
  n53_max,
  n53_min,
  n53_mod,
  n53_mul,
  n53_of_nat,
  n53_sub,
  n53_to_i53,
  n53_to_nat,
  nat_add,
  nat_div,
  nat_eq,
  nat_land,
  nat_le,
  nat_lor,
  nat_lt,
  nat_max,
  nat_min,
  nat_mod,
  nat_mul,
  nat_pow,
  nat_repr,
  nat_shl,
  nat_shr,
  nat_sub,
  nat_xor,
  option_get_d,
  option_get_d_boxed,
  option_is_none,
  option_is_some,
  option_map,
  option_map_boxed_both,
  option_map_boxed_in,
  option_map_boxed_out,
  option_map_by_f,
  option_none,
  option_some,
  option_some_boxed,
  panic,
  panic_unless,
  prod_fst,
  prod_mk,
  prod_snd,
  set_all,
  set_any,
  set_eq,
  set_filter,
  set_insert_many,
  set_of_list,
  set_owned,
  stack_new,
  stack_pop,
  stack_push,
  stack_take,
  stack_top,
  strbuf_add,
  strbuf_append,
  strbuf_of,
  strbuf_push,
  strbuf_str,
  string_append,
  string_contains,
  string_eq,
  string_extract,
  string_find,
  string_find_str,
  string_get,
  string_intercalate,
  string_is_valid,
  string_length,
  string_lt,
  string_of_list,
  string_prev,
  string_push,
  string_replace,
  string_rev_find,
  string_singleton,
  string_split_on,
  string_to_list,
  string_to_utf8,
  string_utf8_size,
  «unwind·»,
  float .abs,
  float .add,
  float .ceil,
  float .div,
  float .eq,
  float .floor,
  float .from_int16,
  float .from_int32,
  float .from_int64,
  float .from_int8,
  float .from_uint16,
  float .from_uint32,
  float .from_uint64,
  float .from_uint8,
  float .is_finite,
  float .is_inf,
  float .is_nan,
  float .le,
  float .lt,
  float .max,
  float .min,
  float .mul,
  float .neg,
  float .of_bits,
  float .of_int,
  float .of_nat,
  float .of_scientific,
  float .pow,
  float .round,
  float .sqrt,
  float .sub,
  float .to_bits,
  float .to_int16,
  float .to_int32,
  float .to_int64,
  float .to_int8,
  float .to_string,
  float .to_uint16,
  float .to_uint32,
  float .to_uint64,
  float .to_uint8,
  tmap .all,
  tmap .any,
  tmap .contains,
  tmap .empty,
  tmap .erase,
  tmap .filter,
  tmap .foldl,
  tmap .get,
  tmap .get_d,
  tmap .insert,
  tmap .is_empty,
  tmap .keys,
  tmap .max_key,
  tmap .min_key,
  tmap .of_list,
  tmap .set_all,
  tmap .set_any,
  tmap .set_filter,
  tmap .set_foldl,
  tmap .set_of_list,
  tmap .size,
  tmap .to_list,
  tmap .values]

/-- The primitive named `s`, if there is one (the inverse of `name`). -/
def ofString? (s : String) : Option Prim :=
  match all.find? (fun p => p.name == s) with
  | some p => some p
  | none =>
    -- `uint<digits>_<op>` / `sint<digits>_<op>`: the bit width is the digits
    -- before the first `_`.
    let family (pre : String) (mk : Nat → String → Prim) : Option Prim :=
      if s.startsWith pre then
        match (s.drop pre.length).toString.splitOn "_" with
        | b :: rest =>
          match b.toNat? with
          | some bits => some (mk bits ("_".intercalate rest))
          | none => none
        | _ => none
      else none
    (family "uint" uint) <|> (family "sint" sint)

-- Round trips: every fixed name and the families parse back to themselves.
/-- info: true -/
#guard_msgs in
#eval all.all (fun p => ofString? p.name == some p)

/-- info: true -/
#guard_msgs in
#eval ofString? "uint8_to_sint16" == some (.uint 8 "to_sint16")

/-- info: true -/
#guard_msgs in
#eval ofString? "sint64_eq" == some (.sint 64 "eq") && ofString? "float_from_int8" == some (.float .from_int8)

/-- info: true -/
#guard_msgs in
#eval (ofString? "nat_bogus").isNone

end Prim
end Leanto.IR
