import Leanto
/-!
Recursion from inside a `for`: over an array that is a field (the list the loop walks is smaller than the record it is out of),
and with a call that is the same at every turn, made before the loop.
-/
namespace Small.Fixtures.ForRecursion

structure Tree where
  v : Nat
  kids : Array Tree

def Tree.total (t : Tree) : Nat := Id.run do
  let mut s := t.v
  for k in t.kids do s := s + k.total
  return s
termination_by sizeOf t
decreasing_by
  rename_i h
  have := Array.sizeOf_lt_of_mem h
  cases t; simp_wf; simp at this; omega

@[leanto] def total (t : Tree) : Nat := t.total

@[leanto] def thrice : Nat → Nat
  | 0 => 1
  | n + 1 => Id.run do
    let r := thrice n
    let mut t := 0
    for _ in [0:3] do t := t + r
    return t

def full : Nat → Tree
  | 0 => ⟨1, #[]⟩
  | d + 1 => let t := full d; ⟨d + 2, #[t, ⟨d, #[]⟩, t]⟩

@[leanto] def report (n : Nat) : String :=
  s!"{total (full (n % 6))} {total ⟨n, #[]⟩} {thrice (n % 8)}"

end Small.Fixtures.ForRecursion
