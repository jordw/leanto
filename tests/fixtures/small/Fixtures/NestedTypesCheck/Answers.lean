import tests.fixtures.small.Fixtures.NestedTypes
/-! Lean's own answers for the host checks of types that are inside of lists, arrays and options of themselves, or are made of each
other (tests/fixtures/small/Fixtures/host-run.sh). Each host builds the same values and prints the same lines. -/
open Small.Fixtures.NestedTypes

def comment : Comment := .mk "a" 3 [.mk "b" 1 [.mk "c" 5 []], .mk "d" 4 []]
def folder : Folder := { name := "", parent := none, files := #["x"] }
def json : Json := .obj [("a", .arr #[.num (-1), .null, .bool true]), ("b", .str "x"), ("c", .obj [])]
def rose : Rose Nat := .node 1 [.node 2 [.node 3 []], .node 4 []]

def main : IO Unit := do
  IO.println s!"{count comment} {total comment}"
  IO.println s!"{count (above 2 comment)} {total (above 2 comment)}"
  IO.println s!"{count (reply comment "new")} {total (reply comment "new")}"
  let bin := sub (sub folder "usr") "bin"
  IO.println s!"{path bin} {parentName bin} {bin.files.size}"
  for k in ["a", "b", "zz"] do IO.println (match get json k with | none => "none" | some j => toString (nodes j))
  IO.println s!"{nodes json}"
  IO.println s!"{run (wrap 5)} {run (.block (.add (.lit 2) (.add (.block (.add (.lit 3) .done)) .done)))}"
  IO.println s!"{sum rose} {first (.node "x" [.node "y" [], .node "z" []])} {first (.node "x" [])}"
  IO.println s!"{same (indexOf [3, 1, 2, 1]) (indexOf [3, 1, 1, 2])} {same (indexOf [3, 1]) (indexOf [1, 3])}"
  IO.println s!"{count (Nat.repeat (fun c => .mk "up" 0 [c]) 200 comment)}"
