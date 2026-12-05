import Leanto
namespace Probe.Long

def double : List Nat → List Nat
  | [] => []
  | x :: xs => (2 * x) :: double xs
def sumR : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumR xs
def evens : List Nat → List Nat
  | [] => []
  | x :: xs => if x % 2 == 0 then x :: evens xs else evens xs
mutual
def isEven : Nat → Bool
  | 0 => true
  | n + 1 => isOdd n
def isOdd : Nat → Bool
  | 0 => false
  | n + 1 => isEven n
end

@[leanto] def sorted (n : Nat) : Nat := ((List.range n).reverse.mergeSort (· ≤ ·)).headD 0
@[leanto] def folded (n : Nat) : Nat := (List.range n).foldr (· + ·) 0
@[leanto] def doubled (n : Nat) : Nat := (double (List.range n)).length
@[leanto] def summed (n : Nat) : Nat := sumR (List.range n)
@[leanto] def evensLen (n : Nat) : Nat := (evens (List.range n)).length
@[leanto] def shown (n : Nat) : Nat := (toString (List.range n)).length
@[leanto] def parity (n : Nat) : Bool := isEven n
@[leanto] def eqLists (n : Nat) : Bool := List.range n == List.range n
@[leanto] def zipped (n : Nat) : Nat := ((List.range n).zipWith (· + ·) (List.range n)).length
@[leanto] def appended (n : Nat) : Nat := (List.range n ++ List.range n).length

end Probe.Long
