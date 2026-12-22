import Leanto
/-! Many optional fields, each of which a codec writes in one of several ways. The check of the
written code against the proved code follows what is after a field once, not once for each way the
fields before it can be: it gave up on this record in Go, where the ways are statements. -/
namespace Small.Fixtures.OptionalFields

@[leanto] structure Reading where
  a : Option Int
  b : Option Int
  c : Option Int
  d : Option Int
  e : Option Int
  f : Option Int
  g : Option Int
  h : Option Int
  i : Option Int
  j : Option Int
  k : Option Int
  l : Option Int
  m : Option Int
  n : Option Int

@[leanto] def clear (r : Reading) : Reading := { r with a := none, n := r.a }

/-- What a codec does with some of the fields, for the tests of the check (CheckWritten.lean). -/
def text (a b c : Option Int) : String :=
  let int (i : Int) : String := if i < 0 then "-" ++ toString (0 - i).toNat else toString i.toNat
  let x := "{a:" ++ (match a with | none => "null" | some i => let s := int i; "<" ++ s ++ ">")
  let y := x ++ ",b:" ++ (match b with | none => "null" | some i => let s := int i; "<" ++ s ++ ">")
  y ++ ",c:" ++ (match c with | none => "null" | some i => let s := int i; "<" ++ s ++ ">") ++ "}"

end Small.Fixtures.OptionalFields
