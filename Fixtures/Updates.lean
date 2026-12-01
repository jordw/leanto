import Leanto

/-! A state structure updated in a loop: the shapes that must update its
maps and lists in place (Rust's copy-on-write collections) rather than copy
them on every step, and `acc ++ [x]`, which must use the host's append
instead of Lean's `List.appendTR`. tests/rs/tests/updates.rs and
tests/ts/updates.test.ts time them; docs/findings.md has measurements in
every language. -/

namespace Fixtures.Updates

structure Table where
  claims : Std.HashMap String Nat
  owners : List String
  n : Nat

/-- A field read in a condition, then updated. -/
def claim (t : Table) (k : String) : Table :=
  if t.claims.contains k then t
  else { t with claims := t.claims.insert k t.n, owners := k :: t.owners, n := t.n + 1 }

@[leanto] def claimAll (n : Nat) : Nat :=
  let t := (List.range n).foldl (fun t i => claim t (toString (i % (n / 2 + 1))))
    { claims := {}, owners := [], n := 0 }
  t.claims.size + t.owners.length

structure Outer where
  inner : Table
  last : Option String
  log : Array Nat

/-- A nested update, an `Option` field and an `Array` field. -/
def record (o : Outer) (k : String) (i : Nat) : Outer :=
  match o.last with
  | some l =>
    if l == k then o
    else { o with inner := { o.inner with claims := o.inner.claims.insert k i }, last := some k,
                  log := o.log.push i }
  | none =>
    { o with inner := { o.inner with claims := o.inner.claims.insert k i }, last := some k,
             log := o.log.push i }

@[leanto] def recordAll (n : Nat) : Nat :=
  let o := (List.range n).foldl (fun o i => record o (toString i) i)
    { inner := { claims := {}, owners := [], n := 0 }, last := none, log := #[] }
  o.inner.claims.size + o.log.size

/-- Appending one element at a time. -/
@[leanto] def appendAll (n : Nat) : Nat :=
  ((List.range n).foldl (fun acc i => acc ++ [i]) []).length

/-- `List.takeWhile`, translated from Lean's `takeWhileTR`: a loop that builds
its result with `acc.push x` and stops at the first element failing `p`. -/
@[leanto] def takeBelow (limit : Nat) (xs : List Nat) : List Nat :=
  xs.takeWhile (· < limit)

/-- A map and a set built one insert at a time. -/
@[leanto] def insertAll (n : Nat) : Nat :=
  let m := (List.range n).foldl (fun (m : Std.HashMap Nat Nat) i => m.insert i (i * 7)) {}
  let s := (List.range n).foldl (fun (s : Std.HashSet String) i => s.insert (toString i)) {}
  m.size + s.size

end Fixtures.Updates
