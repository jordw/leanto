import Leanto
import Std.Data.HashMap
open Std
namespace Probe.Fuzz

/-- A history of map versions: each op updates or reads a random earlier version.
op = (kind, version, key). -/
@[leanto] def mapOps (ops : List (Nat × Nat × Nat)) : List Nat := Id.run do
  let mut vs : Array (HashMap Nat Nat) := #[{}]
  let mut out : List Nat := []
  let mut step := 0
  for (kind, v, k) in ops do
    step := step + 1
    let m := vs.getD (v % vs.size) {}
    match kind % 7 with
    | 0 => vs := vs.push (m.insert k step)
    | 1 => vs := vs.push (m.erase k)
    | 2 => out := m.getD k 0 :: out
    | 3 => vs := vs.push (match m[k]? with | none => m.insert k 1 | some n => if n % 2 == 0 then m.erase k else m.insert k (n + 1))
    | 4 => out := m.size :: out
    | 5 => vs := vs.push (m.insertIfNew k step)
    | _ => out := (if m.contains k then 1 else 0) :: out
  return out.reverse ++ vs.toList.map (·.size)

/-- The same with array versions (push, set, pop, read). -/
@[leanto] def arrOps (ops : List (Nat × Nat × Nat)) : List Nat := Id.run do
  let mut vs : Array (Array Nat) := #[#[]]
  let mut out : List Nat := []
  for (kind, v, k) in ops do
    let a := vs.getD (v % vs.size) #[]
    match kind % 5 with
    | 0 => vs := vs.push (a.push k)
    | 1 => vs := vs.push (a.set! (k % (a.size + 1)) (k + 100))
    | 2 => vs := vs.push (a.extract 0 (a.size - 1))
    | 3 => out := a.getD (k % (a.size + 1)) 7 :: out
    | _ => out := a.toList.foldl (· + ·) 0 :: out
  return out.reverse ++ vs.toList.map (·.toList.foldl (· + ·) 0)

/-- A state threaded through steps that update a field in place. -/
structure St where
  log : Array Nat
  hist : List (Array Nat)
@[leanto] def stOps (ops : List Nat) : List Nat := Id.run do
  let mut s : St := ⟨#[], []⟩
  for k in ops do
    if k % 3 == 0 then s := { s with hist := s.log :: s.hist }
    else if k % 3 == 1 then s := { s with log := s.log.push k }
    else s := { s with log := s.log.set! (k % (s.log.size + 1)) k }
  return s.log.toList ++ s.hist.map (·.size) ++ s.hist.map (·.toList.foldl (· + ·) 0)

@[leanto] def split (s sep : String) : List String := s.splitOn sep
@[leanto] def repl (s p r : String) : String := s.replace p r
@[leanto] def findSub (s p : String) : Nat := (s.find p).offset.byteIdx
@[leanto] def extract (s : String) (a b : Nat) : String := String.Pos.Raw.extract s ⟨a⟩ ⟨b⟩
@[leanto] def nextPrev (s : String) (a : Nat) : Nat × Nat := ((String.Pos.Raw.next s ⟨a⟩).byteIdx, (String.Pos.Raw.prev s ⟨a⟩).byteIdx)
@[leanto] def dropWhileA (s : String) : String := (s.dropWhile (· == 'a')).copy
@[leanto] def trimRightB (s : String) : String := (s.dropEndWhile (· == 'b')).copy
@[leanto] def isPre (p s : String) : Bool := p.isPrefixOf s

end Probe.Fuzz
