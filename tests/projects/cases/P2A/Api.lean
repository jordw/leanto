import Leanto

/-! Generic types, and `Except`, that a model uses at one type and those that use the model at others; a parameter `size` beside a method of
that name. -/
namespace P2A

@[leanto] structure Paged (α : Type) where
  size : α
  items : List α
  next : Option α
@[leanto] inductive Answer (α β : Type) where
  | known (value : α)
  | both (value : α) (other : β) (n : UInt8)
  | failed (why : Except String α)
@[leanto] def size (p : Paged Nat) : Nat := p.size + p.items.foldl (· + ·) (p.next.getD 7)
@[leanto] def paged (n : Nat) : Paged Nat := { size := n, items := List.range (n % 4), next := if n % 2 == 0 then none else some n }
@[leanto] def number (a : Answer Nat Nat) : Nat := match a with
  | .known n => n
  | .both n m k => n + m + k.toNat
  | .failed (.ok n) => n + 1
  | .failed (.error e) => e.length
@[leanto] def answer (n : Nat) : Answer Nat Nat :=
  if n % 4 == 0 then .known n else if n % 4 == 1 then .both n 2 (UInt8.ofNat n) else if n % 4 == 2 then .failed (.ok n) else .failed (.error "no")
@[leanto] def report (n : Nat) : String := s!"{size (paged n)} {number (answer n)}"

end P2A
