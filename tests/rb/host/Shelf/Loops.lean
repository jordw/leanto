import Leanto
-- A loop that stores closures capturing its variable (finding #7 of
-- audit/rb/REPORT.md): it stayed a recursion, so SystemStackError at about
-- 10,000 iterations; now a loop whose iterations each have their own copy
namespace Shelf.Loops

@[leanto] def forAdders (n : Nat) : List Nat := Id.run do
  let mut fs : Array (Nat → Nat) := #[]
  for i in [0:n] do fs := fs.push (fun x => x + i)
  return fs.toList.map (· 100)

@[leanto] def adderSum (n : Nat) : Nat := (forAdders n).foldl (· + ·) 0

def muls (k : Nat) (acc : List (Nat → Nat)) : Nat → List (Nat → Nat)
  | 0 => acc
  | n + 1 => muls (k + 1) ((fun x => x * k + n) :: acc) n

@[leanto] def mulsAt (n x : Nat) : List Nat := (muls 0 [] n).map (· x)

@[leanto] def mulSum (n x : Nat) : Nat := (mulsAt n x).foldl (· + ·) 0

end Shelf.Loops
