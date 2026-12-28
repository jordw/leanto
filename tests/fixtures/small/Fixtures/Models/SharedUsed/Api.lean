import tests.fixtures.small.Fixtures.Models.Shared.Api
/-! Calls all of Shared's functions: where a call into its file can't be read back as this program, the file has the function itself. -/
namespace Small.Fixtures.Models.SharedUsed
open Shared

@[leanto] def checked (n : Nat) : Except String Nat := do return (← positive n) + 1
@[leanto] def f (names : List String) (score : String → Nat) : List Nat := scores names score
@[leanto] def graded (e : E) (n : Nat) : Except String Nat := if n == 0 then .error "none" else .ok (code e + n)
def say : Except String Nat → String
  | .error e => "error " ++ e
  | .ok n => toString n
@[leanto] def report (n : Nat) : String :=
  let m : Leanto.Map Nat (List Nat) := (List.range n).foldl (fun m k => m.insert (k % 5) [k]) {}
  s!"{say (checked n)} {size m} {Item.twice ⟨n⟩} {scores ["a", "bcd"] (fun s => s.length + n)} {say (graded .worse n)}"

end Small.Fixtures.Models.SharedUsed
