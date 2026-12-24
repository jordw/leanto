import tests.fixtures.small.Fixtures.RecursiveShapes
/-! What the functions of RecursiveShapes.lean say of values that are made here, for report-run.sh. -/
namespace Small.Fixtures.RecursiveShapes

def put (k : Nat) : Tree → Tree
  | .leaf => .node .leaf k .leaf
  | .node l x r => if k < x then .node (put k l) x r else if x < k then .node l x (put k r) else .node l x r
def yes (b : Bool) : String := if b then "y" else "n"
def shown : List Nat → String
  | [] => "."
  | k :: ks => toString k ++ " " ++ shown ks
@[leanto] def report (n : Nat) : String :=
  let t := put (n % 7) (put (n % 5) (put 9 (put 2 (put 4 .leaf))))
  let e : Exp := .add (.add (.lit n) (.lit 2)) (.add (.add (.lit 1) (.lit 3)) (.add (.lit n) (.lit 3)))
  let r : Rule := .and (.not (.role "a")) (.role "b")
  yes (has n t) ++ yes (same t (put 6 t)) ++ yes (same t (put 4 t)) ++ yes (allows ["b"] r) ++ yes (allows ["a", "b"] r) ++ yes (grown n) ++ " " ++
    shown (sorted t) ++ shown [weigh t, fold e, fold (.add (.lit 1) e), named ["x", "y"] (.not r), named ["x"] r]

end Small.Fixtures.RecursiveShapes
