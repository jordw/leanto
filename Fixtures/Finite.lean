import Leanto

/-! `Fin n`, `Vector α n` and a structure with an instance parameter. `Fin n`
is its value (a `Nat`) and `Vector α n` its array in generated code: the
bound and the size are proofs, erased. An instance parameter (`[BEq K]`) is
not part of the type; functions take the instance as an argument.
`Fixtures.Cases` replays them (`fin`, `finIdx`, `vec`, `assoc`). -/

namespace Fixtures.Finite

/-- Arithmetic modulo 7: `+` wraps around. -/
@[leanto] def finAdd (a b : Fin 7) : Fin 7 := a + b

@[leanto] def finOps (a b : Fin 5) : Nat × Nat × Nat × Bool :=
  ((a * b).val, (a - b).val, (Fin.last 4).val, a < b)

/-- Indexing with a `Fin` of the array's size: no bounds check needed. -/
@[leanto] def at? (xs : Array String) (i : Fin xs.size) : String := xs[i]

@[leanto] def sumFin (n : Nat) : Nat := (List.finRange n).foldl (fun acc i => acc + i.val) 0

@[leanto] def vec : Vector Nat 3 := #v[1, 2, 3]

@[leanto] def vecOps (v : Vector Nat 3) (i : Fin 3) : Nat × Nat :=
  ((v.set i 10).toArray.foldl (· + ·) 0, v[i])

@[leanto] def vecMap (v : Vector Nat 3) : Vector Nat 3 := v.map (· * 2)

/-- A map from keys that only need `==`: the instance is a parameter. -/
@[leanto] structure AssocMap (K V : Type) [BEq K] where
  pairs : List (K × V)

@[leanto] def AssocMap.find? [BEq K] (m : AssocMap K V) (k : K) : Option V :=
  (m.pairs.find? (·.1 == k)).map (·.2)

@[leanto] def assocTest (k : String) : Option Nat :=
  AssocMap.find? ({ pairs := [("a", 1), ("b", 2)] } : AssocMap String Nat) k

end Fixtures.Finite
