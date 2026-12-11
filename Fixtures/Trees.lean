import Leanto

/-! Nested and mutual inductive types, and functions over them: a rose tree
(children are a `List` of trees), a JSON-like value (nested through `Array`
and a `List` of pairs) and the expressions and statements of a small
language (mutual). Recursion goes through `attach`, `List.map`, `for` loops
and mutual definitions. `Fixtures.Cases` replays them (`trees.*`). -/

namespace Fixtures.Trees

/-- A rose tree: a nested inductive. -/
@[leanto] inductive Tree where
  | node (label : String) (children : List Tree)
  deriving Inhabited

/-- A JSON-like value: nested through `Array` and a `List` of pairs. -/
@[leanto] inductive Value where
  | null
  | bool (b : Bool)
  | num (n : Int)
  | str (s : String)
  | arr (xs : Array Value)
  | obj (kvs : List (String × Value))
  deriving Inhabited

mutual
/-- The expressions of a small language. -/
@[leanto] inductive Expr where
  | lit (n : Int)
  | var (x : String)
  | add (a b : Expr)
  | mul (a b : Expr)
  /-- Run the statements, then evaluate the result. -/
  | block (body : List Stmt) (result : Expr)
/-- Its statements. -/
@[leanto] inductive Stmt where
  | assign (x : String) (e : Expr)
  | ifPos (cond : Expr) (thenS elseS : List Stmt)
  | skip
end

mutual
/-- Mutual types that hold each other inline (not behind a list): generated
Rust boxes them. -/
@[leanto] inductive Even where
  | zero
  | succ (o : Odd)
@[leanto] inductive Odd where
  | succ (e : Even) (alt : Option Even)
end

/-- Nested through `Option`: a chain of links. -/
@[leanto] inductive Chain where
  | link (n : Nat) (next : Option Chain)

/-- A value held in a field: `Hold` keeps its parameter inline through
`Wrap`, so a `Held` holds a `Held` inline (Rust boxes the field). -/
@[leanto] structure Wrap (α : Type) where
  val : α
@[leanto] structure Hold (α : Type) where
  w : Wrap α

/-- Nested through `Hold`: a chain held two structures deep (its constructor
is not `link`: Python names a variant class after it, and `Chain.link` is
`Link`). -/
@[leanto] inductive Held where
  | stop
  | held (n : Nat) (next : Hold Held)

/-! ## Trees -/

mutual
/-- Nodes in a tree (mutual recursion with `sizeList`). -/
@[leanto] def Tree.size : Tree → Nat
  | .node _ cs => 1 + Tree.sizeList cs
@[leanto] def Tree.sizeList : List Tree → Nat
  | [] => 0
  | t :: ts => t.size + Tree.sizeList ts
end

/-- Labels in pre-order (recursion through `attach`). -/
@[leanto] def Tree.labels : Tree → List String
  | .node l cs => l :: (cs.attach.flatMap fun ⟨c, _⟩ => c.labels)

/-- Depth: through `attach.map` and a fold. -/
@[leanto] def Tree.depth : Tree → Nat
  | .node _ cs => 1 + (cs.attach.map fun ⟨c, _⟩ => c.depth).foldl max 0

/-- The same tree with every label changed by `f`. -/
@[leanto] def Tree.mapLabels (f : String → String) : Tree → Tree
  | .node l cs => .node (f l) (cs.attach.map fun ⟨c, _⟩ => c.mapLabels f)

/-- `a(b,c(d))`. -/
@[leanto] def Tree.render : Tree → String
  | .node l [] => l
  | .node l cs => l ++ "(" ++ ",".intercalate (cs.attach.map fun ⟨c, _⟩ => c.render) ++ ")"

/-- A complete tree: `width` children per node, `depth` levels. -/
@[leanto] def Tree.full (width : Nat) : Nat → String → Tree
  | 0, l => .node l []
  | d + 1, l => .node l ((List.range width).map fun i => Tree.full width d (l ++ toString i))

/-- A path of `n` nodes (a deep tree). -/
@[leanto] def Tree.path : Nat → Tree
  | 0 => .node "end" []
  | n + 1 => .node (toString n) [Tree.path n]

/-! ## Values -/

mutual
/-- Compact JSON text (`attach` over the array, mutual recursion over the
object's pairs). -/
@[leanto] def Value.render : Value → String
  | .null => "null"
  | .bool b => toString b
  | .num n => toString n
  | .str s => "\"" ++ s ++ "\""
  | .arr xs => "[" ++ ",".intercalate (xs.attach.toList.map fun ⟨x, _⟩ => x.render) ++ "]"
  | .obj kvs => "{" ++ ",".intercalate (Value.renderPairs kvs) ++ "}"
@[leanto] def Value.renderPairs : List (String × Value) → List String
  | [] => []
  | (k, v) :: rest => ("\"" ++ k ++ "\":" ++ v.render) :: Value.renderPairs rest
end

mutual
/-- Every number in a value, summed (a `for` loop over the array's elements). -/
@[leanto] def Value.sum : Value → Int
  | .num n => n
  | .arr xs => Id.run do
    let mut s := 0
    for ⟨x, _⟩ in xs.attach.toList do
      s := s + x.sum
    return s
  | .obj kvs => Value.sumPairs kvs
  | _ => 0
@[leanto] def Value.sumPairs : List (String × Value) → Int
  | [] => 0
  | (_, v) :: rest => v.sum + Value.sumPairs rest
end

/-- A value with every shape: an object holding arrays of numbers, strings
and nested objects, `n` deep. -/
@[leanto, leanto_cost_lint "deliberate exponential sample builder, used at small n in the vectors"] def Value.sample : Nat → Value
  | 0 => .arr #[.num 1, .num (-2), .null, .bool true, .str "x"]
  | n + 1 => .obj [("n", .num n), ("inner", Value.sample n), ("list", .arr #[Value.sample n, .num 10])]

/-- `obj[k]`, if `v` is an object with that key. -/
@[leanto] def Value.get? (v : Value) (k : String) : Option Value :=
  match v with
  | .obj kvs => (kvs.find? (·.1 == k)).map (·.2)
  | _ => none

/-! ## A small language -/

mutual
/-- The value of an expression in an environment (unknown variables are 0). -/
@[leanto] def Expr.eval (env : List (String × Int)) : Expr → Int
  | .lit n => n
  | .var x => ((env.find? (·.1 == x)).map (·.2)).getD 0
  | .add a b => a.eval env + b.eval env
  | .mul a b => a.eval env * b.eval env
  | .block body r => r.eval (Stmt.execList env body)
/-- The environment after a statement. -/
@[leanto] def Stmt.exec (env : List (String × Int)) : Stmt → List (String × Int)
  | .assign x e => (x, e.eval env) :: env
  | .ifPos c t e => if c.eval env > 0 then Stmt.execList env t else Stmt.execList env e
  | .skip => env
/-- The environment after statements in order. -/
@[leanto] def Stmt.execList (env : List (String × Int)) : List Stmt → List (String × Int)
  | [] => env
  | s :: ss => Stmt.execList (s.exec env) ss
end

mutual
/-- Source text. -/
@[leanto] def Expr.render : Expr → String
  | .lit n => toString n
  | .var x => x
  | .add a b => "(" ++ a.render ++ " + " ++ b.render ++ ")"
  | .mul a b => a.render ++ " * " ++ b.render
  | .block body r => "{ " ++ Stmt.renderList body ++ r.render ++ " }"
@[leanto] def Stmt.render : Stmt → String
  | .assign x e => x ++ " := " ++ e.render
  | .ifPos c t e => "if " ++ c.render ++ " { " ++ Stmt.renderList t ++ "} else { " ++ Stmt.renderList e ++ "}"
  | .skip => "skip"
@[leanto] def Stmt.renderList : List Stmt → String
  | [] => ""
  | s :: ss => s.render ++ "; " ++ Stmt.renderList ss
end

/-- `x0 := 1; x1 := x0 + 1; …` (`n` assignments), then `x(n-1) * 2`. -/
@[leanto] def Expr.chain (n : Nat) : Expr :=
  let assigns := (List.range n).map fun i =>
    Stmt.assign s!"x{i}" (if i == 0 then .lit 1 else .add (.var s!"x{i - 1}") (.lit 1))
  .block (assigns ++ [.ifPos (.var "x0") [.assign "y" (.lit 7)] [.skip]]) (.mul (.var s!"x{n - 1}") (.lit 2))

/-! ## Mutual types held inline -/

mutual
@[leanto] def Even.ofNat : Nat → Even
  | 0 => .zero
  | n + 1 => .succ (Odd.ofNat n)
@[leanto] def Odd.ofNat : Nat → Odd
  | 0 => .succ .zero none
  | n + 1 => .succ (Even.ofNat n) (if n % 3 == 0 then some .zero else none)
end

mutual
/-- Constructors on the main path, and the alternatives seen. -/
@[leanto] def Even.count : Even → Nat × Nat
  | .zero => (1, 0)
  | .succ o => let (a, b) := o.count; (a + 1, b)
@[leanto] def Odd.count : Odd → Nat × Nat
  | .succ e alt => let (a, b) := e.count; (a + 1, b + (if alt.isSome then 1 else 0))
end

/-- `n`, `n-1`, …, `0`. -/
@[leanto] def Chain.down : Nat → Chain
  | 0 => .link 0 none
  | n + 1 => .link (n + 1) (some (Chain.down n))

/-- The sum of the links. -/
@[leanto] def Chain.sum : Chain → Nat
  | .link n none => n
  | .link n (some c) => n + c.sum

/-- `n`, `n-1`, …, `1`, then `stop`. -/
@[leanto] def Held.down : Nat → Held
  | 0 => .stop
  | n + 1 => .held (n + 1) ⟨⟨Held.down n⟩⟩

/-- The sum of the links. -/
@[leanto] def Held.sum : Held → Nat
  | .stop => 0
  | .held n h => n + h.w.val.sum

end Fixtures.Trees
