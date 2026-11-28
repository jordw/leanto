/-!
# Lean definitions for `@[extern]` library functions

Some library functions are implemented natively in Lean (`@[extern]`) and
specified by a body leanto cannot translate (`String.compare` compares UTF-8
byte arrays). Lower redirects a call of one of them to the definition here,
which has the same meaning and is translated like any library code.
-/

namespace Leanto.Impl

/-- `String.compare`: lexicographic order by code point (which is the order
of the UTF-8 bytes that Lean compares). -/
def stringCompare (a b : String) : Ordering :=
  if a < b then .lt else if a = b then .eq else .gt

end Leanto.Impl
