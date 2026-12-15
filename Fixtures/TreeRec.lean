import Leanto

/-! Tree recursion (two recursive calls on one path) and mutual recursion,
run on inputs far deeper than a host's call stack. leanto emits them as
recursion (docs/limitations.md, "Recursion depth"); only a direct self
tail call is a loop. Fixtures.Cases runs them at depth 100,000 and the
mutual tail calls at 1,000,000 (tests/vectors/Cases.lean, `rec.*`), where
a host may raise leanto's "recursion too deep" error instead. -/

namespace Fixtures.TreeRec

/-- A binary tree. -/
@[leanto] inductive BTree where
  | leaf
  | node (l : BTree) (v : Nat) (r : BTree)

/-- Nodes: work after both calls. -/
@[leanto] def BTree.size : BTree → Nat
  | .leaf => 0
  | .node l _ r => l.size + 1 + r.size

/-- The sum of the labels. -/
@[leanto] def BTree.sum : BTree → Nat
  | .leaf => 0
  | .node l v r => l.sum + v + r.sum

/-- Height: a `max` of both results. -/
@[leanto] def BTree.depth : BTree → Nat
  | .leaf => 0
  | .node l _ r => max l.depth r.depth + 1

/-- The mirror image: builds a tree from both results. -/
@[leanto] def BTree.mirror : BTree → BTree
  | .leaf => .leaf
  | .node l v r => .node r.mirror v l.mirror

/-- A `let` between the calls, and the second call only when the first
result is small (a call in one branch). -/
@[leanto] def BTree.capped (cap : Nat) : BTree → Nat
  | .leaf => 1
  | .node l v r =>
    let a := l.capped cap
    if a + v > cap then a else a + v + r.capped cap

/-- Labels whose subtrees both hold an even number of nodes, in order: a
match on the first result and a list built after both calls. -/
@[leanto] def BTree.balancedLabels : BTree → Nat × List Nat
  | .leaf => (0, [])
  | .node l v r =>
    let (nl, xs) := l.balancedLabels
    let (nr, ys) := r.balancedLabels
    (nl + 1 + nr, if nl % 2 == 0 && nr % 2 == 0 then v :: ys else xs)

/-- A path down the left: `node (node (… leaf …) 1 leaf) 0 leaf`, `n` deep. -/
@[leanto] def BTree.leftPath : Nat → BTree
  | 0 => .leaf
  | n + 1 => .node (BTree.leftPath n) n .leaf

/-- A path down the right. -/
@[leanto] def BTree.rightPath : Nat → BTree
  | 0 => .leaf
  | n + 1 => .node .leaf n (BTree.rightPath n)

/-- A zigzag: left, right, left, …, with a leaf beside every node. -/
@[leanto] def BTree.zigzag : Nat → Bool → BTree
  | 0, _ => .leaf
  | n + 1, true => .node (BTree.zigzag n false) n (.node .leaf 7 .leaf)
  | n + 1, false => .node (.node .leaf 3 .leaf) n (BTree.zigzag n true)

/-- A complete tree `d` levels deep (`2^d - 1` nodes), labelled by position. -/
@[leanto, leanto_cost_lint "deliberate complete-tree builder: 2^d nodes by construction, used at small d"] def BTree.complete : Nat → Nat → BTree
  | 0, _ => .leaf
  | d + 1, k => .node (BTree.complete d (2 * k)) k (BTree.complete d (2 * k + 1))

/-- Fibonacci: two calls and work after both, on a number. -/
@[leanto, leanto_cost_lint "deliberate naive Fibonacci (tree recursion benchmark)"] def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

/-- Natural numbers as a recursive type, for Fibonacci over a structure. -/
@[leanto] inductive Peano where
  | z
  | s (p : Peano)

@[leanto] def Peano.ofNat : Nat → Peano
  | 0 => .z
  | n + 1 => .s (Peano.ofNat n)

/-- Fibonacci by structural recursion on `Peano`. -/
@[leanto] def Peano.fib : Peano → Nat
  | .z => 0
  | .s .z => 1
  | .s (.s p) => Peano.fib p + Peano.fib (.s p)

/-! ## Mutual recursion -/

mutual
/-- Mutual tail calls. -/
@[leanto] def isEven : Nat → Bool
  | 0 => true
  | n + 1 => isOdd n
@[leanto] def isOdd : Nat → Bool
  | 0 => false
  | n + 1 => isEven n
end

mutual
/-- Mutual calls with work after them, and different result types. -/
@[leanto] def evenSum : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) + (oddWords n).length
@[leanto] def oddWords : Nat → List Nat
  | 0 => []
  | n + 1 => [evenSum n % 10, n]
end

mutual
/-- Expressions and statements of a small language: mutual inductives. -/
@[leanto] inductive Term where
  | num (n : Int)
  | var (x : String)
  | add (a b : Term)
  | neg (a : Term)
  /-- Run the statement, then evaluate the body. -/
  | seq (s : Cmd) (body : Term)
@[leanto] inductive Cmd where
  | set (x : String) (t : Term)
  | ifPos (c : Term) (t e : Cmd)
  | both (a b : Cmd)
  | skip
end

mutual
/-- The value of a term (unknown variables are 0). -/
@[leanto] def Term.eval (env : List (String × Int)) : Term → Int
  | .num n => n
  | .var x => ((env.find? (·.1 == x)).map (·.2)).getD 0
  | .add a b => a.eval env + b.eval env
  | .neg a => - a.eval env
  | .seq s b => b.eval (s.exec env)
/-- The environment after a statement (`set` replaces the binding, so the
environment stays small). -/
@[leanto] def Cmd.exec (env : List (String × Int)) : Cmd → List (String × Int)
  | .set x t => (x, t.eval env) :: env.filter (·.1 != x)
  | .ifPos c t e => if c.eval env > 0 then t.exec env else e.exec env
  | .both a b => b.exec (a.exec env)
  | .skip => env
end

mutual
/-- Constructors in a term. -/
@[leanto] def Term.size : Term → Nat
  | .num _ | .var _ => 1
  | .add a b => a.size + b.size + 1
  | .neg a => a.size + 1
  | .seq s b => s.size + b.size + 1
@[leanto] def Cmd.size : Cmd → Nat
  | .set _ t => t.size + 1
  | .ifPos c t e => c.size + t.size + e.size + 1
  | .both a b => a.size + b.size + 1
  | .skip => 1
end

/-- `1 + (2 + (… + n))`, nested to the right. -/
@[leanto] def Term.sumTo : Nat → Term
  | 0 => .num 0
  | n + 1 => .add (.num (n + 1)) (Term.sumTo n)

/-- `((0 + 1) + 2) + …`, nested to the left, with a negation every third. -/
@[leanto] def Term.leftSum : Nat → Term
  | 0 => .num 0
  | n + 1 => if n % 3 == 0 then .neg (.add (Term.leftSum n) (.num (n + 1)))
    else .add (Term.leftSum n) (.num (n + 1))

/-- Statements nested `n` deep through `ifPos` and `both`, each changing `x`
after the ones inside it; then `x`. -/
@[leanto] def Term.nestedCmds (n : Nat) : Term :=
  .seq (Cmd.nest n) (.var "x")
where
  /-- The statements, innermost first; at depth 3 the condition is false and
  the inner statements are skipped. -/
  Cmd.nest : Nat → Cmd
    | 0 => .set "x" (.num 1)
    | k + 1 =>
      if k % 2 == 0 then
        .both (Cmd.nest k) (.set "x" (.add (.var "x") (.num 2)))
      else
        .both (.ifPos (.num (if k == 3 then 0 else 1)) (Cmd.nest k) (.set "x" (.num 5)))
          (.set "x" (.neg (.var "x")))

/-! ## Runs, for `Fixtures.Cases` -/

/-- A tree's measures, as one string. -/
@[leanto] def BTree.describe (t : BTree) : String :=
  let (n, labels) := t.balancedLabels
  s!"size={t.size} sum={t.sum} depth={t.depth} mirror={t.mirror.sum} capped={t.capped 1000} " ++
    s!"balanced={n},{labels.length},{labels.take 3}"

/-- `rec.<which>` at `n`. -/
@[leanto] def runRec (which : String) (n : Nat) : String :=
  if which == "left" then (BTree.leftPath n).describe
  else if which == "right" then (BTree.rightPath n).describe
  else if which == "zigzag" then (BTree.zigzag n true).describe
  else if which == "complete" then (BTree.complete n 1).describe
  else if which == "fib" then s!"fib={fib n} peano={(Peano.ofNat n).fib}"
  else if which == "evenOdd" then s!"even={isEven n} odd={isOdd n}"
  else if which == "evenSum" then s!"sum={evenSum n} words={oddWords n}"
  else if which == "sumTo" then
    let t := Term.sumTo n
    s!"eval={t.eval []} size={t.size}"
  else if which == "leftSum" then
    let t := Term.leftSum n
    s!"eval={t.eval []} size={t.size}"
  else if which == "cmds" then
    let t := Term.nestedCmds n
    s!"eval={t.eval []} size={t.size}"
  else "unknown"

end Fixtures.TreeRec
