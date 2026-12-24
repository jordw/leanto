import tests.fixtures.small.Fixtures.CheckedFields
/-! Lean's own answers for the host checks of what fields hold (tests/fixtures/small/Fixtures/host-run.sh). Each host builds the same
values, calls the generated functions and prints the same lines; what isn't a value of a type it passes too, and that has to be refused. -/
open Small.Fixtures.CheckedFields

def main : IO Unit := do
  IO.println s!"{total ⟨[1000, 500], #["a"]⟩} {total ⟨[], #[]⟩}"
  IO.println s!"{size (.pay [1, 2])} {size (.log #[3, 4])} {size .stop} {paid [.pay [1, 2], .stop, .log #[5]]}"
  let grid : Grid := ⟨#[1, 2, 3], 4⟩
  IO.println s!"{(step grid).at_} {(steps grid 1000).at_} {sum grid} {sum (steps grid 10)}"
  IO.println s!"{weigh (.add #[1, 2] #[7])} {weigh (next (.add #[1, 2] #[7]))} {weigh (next (.rows #[#[5, 6], #[]]))} {weigh (next (.grid grid))}"
  IO.println s!"{weighAll #[.none, .grid grid, .rows #[#[], #[1]], .add #[9] #[]]}"
  IO.println s!"{score ⟨#[grid, step grid], some #[1, 1], (3, #[8]), some grid⟩} {score ⟨#[], none, (0, #[]), none⟩}"
  IO.println s!"{count ⟨1, #[2, 3]⟩} {letters ⟨"abc", #["d"]⟩}"
  IO.println s!"{weighCrate (.full #[1, 2] "abc")} {weighCrate (.lists [4, 5])} {weighCrate .empty} {(turn ⟨#[7, 8], 1⟩).turn}"
  IO.println s!"{weight (flip (.node (.leaf #[1, 2]) (.leaf #[])))}"
