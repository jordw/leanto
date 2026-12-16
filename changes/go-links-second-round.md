---
section: Added
---
- Proved end to end, Go: the runtime functions of 210 more primitives are linked
  to their proofs (`GoLink`, Correctness/EndToEnd/GoPrims.lean; 244 in all), so a
  function that reaches one of them is no longer refused at the `runtime` link.
  New in this round: `array_foldl`, `array_filter`, `array_all`, `array_any`
  (the whole-array and the `[a, b)` range spellings), `array_set`, `array_modify`,
  `list_filter_map`, `list_merge_sort` (Go's merge loop proved equal to Lean's
  `mergeSort`), `nat_land`/`lor`/`xor`, `string_intercalate`, `string_to_utf8`,
  `string_singleton`, the `uintN` bit operations, the `sintN` arithmetic and
  comparisons (`int64` and `int8/16/32`), every `sintN` conversion (`to_int`,
  `to_nat`, `of_nat`, `of_int`, `to_sintM`) and the IEEE `float` operations
  (`add sub mul div neg abs sqrt floor ceil eq lt le is_nan is_inf to_bits
  of_bits` and the integer-to-float conversions). Their runtime functions are
  quoted from runtime/go/rt/rt.go and proved in Correctness/Runtime/GoStd.lean
  (the slice and list loops, as `goRange`, `goMergeLoop`), and in Go.lean's style
  for `Nat.And/Or/Xor`. Not linked: the hash and tree maps (no fixture function
  reaches one at this link), `float_round pow min max of_nat of_int
  of_scientific to_string is_finite`, the float-to-integer conversions, and the
  `sint8/16/32` shifts, `pow`, `abs`, `neg`, `not` and bit operations.
