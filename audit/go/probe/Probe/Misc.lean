import Leanto
/-! Fin, ByteArray, Subarray, Vector: types leanto maps to Nat / arrays. -/
namespace Probe.Misc

@[leanto] def finOps (i : Nat) : String :=
  let a : Fin 5 := Fin.ofNat 5 i
  let b : Fin 5 := Fin.ofNat 5 (i / 5)
  let z : Fin 1 := 0
  s!"{a + b} {a - b} {a * b} {a / b} {a % b} {a.val} {(a + 3).val} {Fin.last 4} {decide (a < b)} {z - z} {(Fin.rev a).val}"

@[leanto] def vec (i : Nat) : String :=
  let v : Vector Nat 3 := #v[i, i + 1, i + 2]
  let w := v.set 1 100 |>.push 5
  s!"{v.toList} {w.toList} {v[2]} {w.size} {(v.map (· * 2)).toList}"

@[leanto] def line (i : Nat) : String := " | ".intercalate [finOps i, vec i]

#eval show IO Unit from do
  IO.FS.writeFile "expected/misc.txt" (String.intercalate "\n" ((List.range 40).map line) ++ "\n")
end Probe.Misc
