import tests.fixtures.small.Fixtures.RecursiveTwoTypes
/-! Lean's own answers for the hosts in host/. -/
open Small.Fixtures.RecursiveTwoTypes

def main : IO Unit := do
  IO.println s!"{sumTree (.node (.node .leaf 7 .leaf) 3 .leaf)}"
  IO.println s!"{joinTree (.node (.node .leaf "a" .leaf) "b" .leaf)}"
  IO.println s!"{sumAll #[.node .leaf 4 .leaf, .leaf, .node .leaf 5 .leaf]}"
  IO.println s!"{sumWood ⟨"oak", .node .leaf 6 .leaf, #[1]⟩}"
  IO.println s!"{joinWood ⟨"oak", .node .leaf "s" .leaf, #[1]⟩}"
  IO.println s!"{ring ⟨"oak", .leaf, #[8, 9]⟩ 1}"
  IO.println s!"{moreNumber (.sheet .last 1 #[5, 6] #[7, 8]) 1} {moreText (.sheet .last "k" #["a", "b"] #[]) 1}"
  IO.println s!"{rootRing (.node .leaf ⟨"oak", .leaf, #[8, 9]⟩ .leaf) 1}"
  IO.println s!"{exprNumber (.lit 4)} {exprText (.add (.lit "a") (.lit "b"))} {binNumber (.tip #[3, 4]) 1} {binText (.one "x" (.tip #[]))}"
  IO.println s!"{shelfSize ⟨#[none, some .leaf], 2⟩}"
  IO.println s!"{rootNumber (.mk 1 #[.mk 2 #[]])} {rootText (.mk "r" #[.mk "s" #[]])}"
  IO.println s!"{firstNumber (.step 3 .here)} {firstText (.step "t" .here)} {firstLength (.step [1, 2] .here)}"
