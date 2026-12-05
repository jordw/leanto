import Probe.Common
/-! Depth: recursion shapes at 10^5 and the codecs and derived instances of
deep values. -/
namespace Probe.Deep
open Probe

@[leanto] inductive Chain where
  | nil
  | link (n : Nat) (rest : Chain)
  deriving BEq, Leanto.EncodeJson, Inhabited

@[leanto] inductive Tree where
  | leaf (n : Nat)
  | node (l r : Tree)
  deriving BEq, Leanto.EncodeJson, Inhabited

@[leanto] def build : Nat → Chain
  | 0 => .nil
  | k + 1 => .link k (build k)
@[leanto] def sumChain : Chain → Nat
  | .nil => 0
  | .link n r => n + sumChain r
@[leanto] def chainEq (n : Nat) : Bool := build n == build n
@[leanto] def chainLen (c : Chain) : Nat := match c with | .nil => 0 | .link _ r => 1 + chainLen r
@[leanto] def spine : Nat → Tree
  | 0 => .leaf 0
  | k + 1 => .node (spine k) (.leaf (k + 1))
@[leanto] def treeSum : Tree → Nat
  | .leaf n => n
  | .node l r => treeSum l + treeSum r
@[leanto] def spineSum (n : Nat) : Nat := treeSum (spine n)
@[leanto] def spineEq (n : Nat) : Bool := spine n == spine n
@[leanto] def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) + sumTo n
@[leanto] def countDown (n : Nat) : Nat := if n = 0 then 0 else 1 + countDown (n - 1)
@[leanto] def evens (n : Nat) : List Nat := (List.range n).filter (· % 2 == 0)
@[leanto] def foldrLen (n : Nat) : Nat := (List.range n).foldr (fun x acc => x + acc) 0
@[leanto] def mapRec : List Nat → List Nat
  | [] => []
  | x :: xs => (x + 1) :: mapRec xs
@[leanto] def mapRecSum (n : Nat) : Nat := (mapRec (List.range n)).foldl (· + ·) 0
@[leanto] def appendRec : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => x :: appendRec xs ys
@[leanto] def appendRecLen (n : Nat) : Nat := (appendRec (List.range n) [1, 2]).length
@[leanto] def zipRec : List Nat → List Nat → List (Nat × Nat)
  | x :: xs, y :: ys => (x, y) :: zipRec xs ys
  | _, _ => []
@[leanto] def zipRecLen (n : Nat) : Nat := (zipRec (List.range n) (List.range n)).length
mutual
@[leanto] def isEven : Nat → Bool
  | 0 => true
  | n + 1 => isOdd n
@[leanto] def isOdd : Nat → Bool
  | 0 => false
  | n + 1 => isEven n
end
@[leanto] def listEqDeep (n : Nat) : Bool := List.range n == List.range n
@[leanto] def sortDeep (n : Nat) : Nat := ((List.range n).reverse.mergeSort (· ≤ ·)).headD 7
@[leanto] def buildArr (n : Nat) : Nat := (Id.run do
  let mut a : Array Nat := #[]
  for i in [0:n] do a := a.push i
  return a).size
@[leanto] def strBuild (n : Nat) : Nat := (Id.run do
  let mut s := ""
  for _ in [0:n] do s := s ++ "ab"
  return s).length

def sizes : List Nat := [10, 1000, 100000]
def cases : List String :=
  sizes.flatMap (fun k => [case "sumChainN" [j k] (sumChain (build k)), case "chainEq" [j k] (chainEq k),
    case "chainLenN" [j k] (chainLen (build k)), case "spineSum" [j k] (spineSum k),
    case "spineEq" [j k] (spineEq k), case "sumTo" [j k] (sumTo k), case "countDown" [j k] (countDown k),
    case "evens" [j k] (evens k).length, case "foldrLen" [j k] (foldrLen k), case "mapRecSum" [j k] (mapRecSum k),
    case "appendRecLen" [j k] (appendRecLen k), case "zipRecLen" [j k] (zipRecLen k), case "isEven" [j k] (isEven k),
    case "listEqDeep" [j k] (listEqDeep k), case "sortDeep" [j k] (sortDeep k), case "buildArr" [j k] (buildArr k),
    case "strBuild" [j k] (strBuild k)]) ++
  [case "build" [j 3] (build 3), case "spine" [j 2] (spine 2)]

#eval emit "Deep" cases
end Probe.Deep
