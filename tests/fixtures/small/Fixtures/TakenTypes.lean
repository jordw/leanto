import Leanto
/-! Types called as TypeScript calls its own, names that are Rust's or the runtime's, and
comments that a compiler would take for more than a comment. -/
namespace Small.Fixtures.TakenTypes
structure number where
  a : Nat
structure string where
  b : Nat
structure object where
  c : Nat
structure keyof where
  k : Nat
structure readonly where
  r : Nat
structure unique where
  u : List Nat
structure infer where
  i : Option Nat
inductive bigint where | any (n : Nat) | unknown
inductive symbol where | void | never | null
inductive Made where | rt (x : Nat) | other

/-- Adds them.
	type: ignore
	+build ignore
+build ignore
type: ignore
@ts-nocheck
mypy: ignore-errors
warn_indent: true
Right to left: ‮abc‬. */ -/
@[leanto] def add (x : number) (y : string) (z : object) (t : String) : Nat := x.a + y.b * 2 + z.c * 3 + t.length
@[leanto] def big (b : bigint) : Nat := match b with | .any n => n + 1 | .unknown => 0
@[leanto] def sign (n : Nat) : symbol := if n == 0 then .void else if n == 1 then .never else .null
@[leanto] def signed (s : symbol) : Nat := match s with | .void => 4 | .never => 5 | .null => 6
@[leanto] def made (m : Made) : Nat := match m with | .rt a => a | .other => 9
@[leanto] def folded («bool» : Nat) (b : List Nat) : Nat := b.foldl (fun acc x => acc * 2 + x + «bool») «bool»
@[leanto] def words (a : keyof) (b : List readonly) (c : unique) (d : infer) : Nat := a.k + b.length + c.u.length + d.i.getD 3
@[leanto] def report (n : Nat) : String :=
  s!"{add ⟨n⟩ ⟨n + 1⟩ ⟨2⟩ "ab"} {big (.any n)} {signed (sign n)} {made (if n % 2 == 0 then .rt n else .other)} {folded n [1, n]} {words ⟨n⟩ [⟨1⟩] ⟨[n]⟩ ⟨none⟩}"
end Small.Fixtures.TakenTypes
