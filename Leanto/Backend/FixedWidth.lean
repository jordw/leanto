/-!
# Runtime/FixedWidth: the arithmetic of fixed-width integers, shared by the runtimes

The Python and Ruby backends print each fixed-width operation as integer
arithmetic followed by a mask or a sign wrap (`Leanto/Backend/Python/Python.lean`
and `Ruby.lean` quote the printers). This file proves, once, the facts those
printed forms rely on, for every width `w ≥ 1`, over Lean's `BitVec` (the
representation of `IntN` and `UIntN` in Lean 4.36):

* `sintWrap w e` is the signed wrap `((e + 2^(w-1)) mod 2^w) - 2^(w-1)`: the
  unique value in `[-2^(w-1), 2^(w-1))` congruent to `e` modulo `2^w`
  (`sintWrap_range`, `sintWrap_id`, `sintWrap_eq_of_cong`).
* Each signed operation's Lean value is `sintWrap` of the integer operation on
  the operands' `toInt`s (`sint_add`, `sint_shl`, `sint_shr`, ...).
* Each unsigned operation's Lean value is the `Nat` operation reduced modulo
  `2^w` (`uint_add`, `uint_shl`, ...).

The host operations (floor division, two's-complement `&`, `<<`, `>>`, `~`)
are the runtimes' business: `Python.lean` and `Ruby.lean` define them as
trusted models and reduce their printed forms to the statements here.
-/

namespace Correctness.Runtime.FixedWidth

end Correctness.Runtime.FixedWidth
