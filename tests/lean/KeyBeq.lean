import Leanto.IR.Value

/-!
# `Key.beq` gives what `deriving BEq` gave (tests/lanes/build.sh)

`Key`'s `==` is written out (Leanto/IR/Value.lean, `Key.beq`): the derived one
is a `partial` function for this nested inductive, which no proof can look
into. Since the derived one cannot be reasoned about, this test runs both: a
copy of `Key` that keeps `deriving BEq` (`DKey`), and every pair of a set of
keys that covers each constructor, equal and unequal fields, and `obj` keys
nested in pairs and in each other's fields, of the same and different lengths.
-/

namespace KeyBeqTest

open Leanto.IR.Eval

inductive DKey where
  | nat (n : Nat)
  | int (i : Int)
  | uint (bits n : Nat)
  | sint (bits : Nat) (i : Int)
  | bool (b : Bool)
  | str (s : String)
  | char (c : Char)
  | prod (a b : DKey)
  | obj (ty : Lean.Name) (ctor : String) (idx : Nat) (fields : List (String × DKey))
  deriving BEq

mutual
def toD : Key → DKey
  | .nat n => .nat n
  | .int i => .int i
  | .uint b n => .uint b n
  | .sint b i => .sint b i
  | .bool b => .bool b
  | .str s => .str s
  | .char c => .char c
  | .prod a b => .prod (toD a) (toD b)
  | .obj t c i fs => .obj t c i (toDFields fs)

def toDFields : List (String × Key) → List (String × DKey)
  | [] => []
  | (n, k) :: r => (n, toD k) :: toDFields r
end

def leaves : List Key :=
  [.nat 0, .nat 1, .int (-1), .int 1, .uint 8 5, .uint 16 5, .uint 8 6, .sint 8 (-5), .sint 32 (-5),
   .bool true, .bool false, .str "", .str "a", .char 'a', .char 'b']

def objs : List Key :=
  [.obj `T "mk" 0 [], .obj `T "mk" 0 [("x", .nat 1)], .obj `T "mk" 0 [("x", .nat 2)],
   .obj `T "mk" 0 [("y", .nat 1)], .obj `U "mk" 0 [("x", .nat 1)], .obj `T "other" 0 [("x", .nat 1)],
   .obj `T "mk" 1 [("x", .nat 1)], .obj `T "mk" 0 [("x", .nat 1), ("y", .str "a")],
   .obj `T "mk" 0 [("x", .obj `T "mk" 0 [("x", .nat 1)])],
   .obj `T "mk" 0 [("x", .obj `T "mk" 0 [("x", .nat 2)])],
   .obj `T "mk" 0 [("x", .prod (.nat 1) (.obj `V "" 0 [("z", .str "a")]))],
   .obj `T "mk" 0 [("x", .prod (.nat 1) (.obj `V "" 0 [("z", .str "b")]))]]

def keys : List Key :=
  leaves ++ objs ++ [.prod (.nat 1) (.str "a"), .prod (.nat 1) (.str "b"), .prod (.str "a") (.nat 1),
    .prod (.prod (.nat 1) (.nat 2)) (.nat 3)] ++ objs.map (fun o => .prod o (.nat 0))
    ++ objs.map (fun o => .prod (.nat 0) o)

#guard keys.all fun a => keys.all fun b => (a == b) == (toD a == toD b)
-- the set is not trivially equal or unequal
#guard (keys.flatMap fun a => keys.filter fun b => a == b).length == keys.length
#guard keys.length == 55

end KeyBeqTest
