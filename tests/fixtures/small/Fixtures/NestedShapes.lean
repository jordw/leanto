import Leanto
/-! More ways for a type to be inside of itself, and what functions do with them: Lean's answers in `report`, for report-run.sh. -/
open Leanto
namespace Small.Fixtures.NestedShapes

/-- Through an option and a pair. -/
inductive Step where | stop | go (next : Option (Nat × Step))
def Step.length : Step → Nat
  | .stop => 0
  | .go none => 1
  | .go (some (n, s)) => n + s.length
@[leanto] def stops (s : Step) : Bool := match s with | .stop => true | .go _ => false

/-- Lists in lists, and an option of a list. -/
inductive Table where
  | cell (n : Nat)
  | rows (xss : List (List Table))
  | maybe (o : Option (List Table))
mutual
def Table.cells : Table → Nat
  | .cell _ => 1
  | .rows xss => Table.inRows xss
  | .maybe none => 0
  | .maybe (some xs) => (xs.map cells).foldl (· + ·) 0
def Table.inRows : List (List Table) → Nat
  | [] => 0
  | xs :: xss => (xs.map cells).foldl (· + ·) (inRows xss)
end
@[leanto] def cells (t : Table) : Nat := t.cells
@[leanto] def cellsOf (ts : List Table) : Nat := (ts.map Table.cells).foldl (· + ·) 0

/-- A tree of maps. -/
inductive Folder where
  | file (size : Nat)
  | dir (entries : Map String Folder)
@[leanto] def sizeAt (d : Folder) (name : String) : Option Nat := match d with
  | .file n => some n
  | .dir es => match es.get? name with
    | some (.file n) => some n
    | _ => none
@[leanto] def put (d : Folder) (name : String) (e : Folder) : Folder := match d with
  | .file _ => .dir (Map.empty.insert name e)
  | .dir es => .dir (es.insert name e)

/-- With a parameter, and lists of it beside the type itself. -/
inductive Tips (α : Type) where
  | tip (xs : List α)
  | fork (l r : Tips α)
def Tips.all : Tips Nat → List Nat
  | .tip xs => xs
  | .fork l r => l.all ++ r.all
@[leanto] def tips (t : Tips Nat) : List Nat := t.all
@[leanto] def isTip (t : Tips String) : Bool := match t with | .tip _ => true | .fork _ _ => false

mutual
/-- Three types made of each other, one a structure. -/
inductive Doc where
  | text (s : String)
  | section_ (h : Heading)
  | list (items : Array Item)
structure Heading where
  level : Nat
  body : List Doc
inductive Item where
  | item (d : Doc) (done : Option Bool)
end
mutual
def Doc.size : Doc → Nat
  | .text s => s.length
  | .section_ h => h.size
  | .list items => Item.sizes items.toList
termination_by d => sizeOf d
decreasing_by all_goals (try cases items); simp_wf; try omega
def Heading.size : Heading → Nat
  | ⟨n, body⟩ => n + Doc.sizes body
termination_by h => sizeOf h
def Item.sizes : List Item → Nat
  | [] => 0
  | .item d done :: rest => d.size + (if done == some true then 100 else 0) + Item.sizes rest
termination_by xs => sizeOf xs
def Doc.sizes : List Doc → Nat
  | [] => 0
  | d :: ds => d.size + Doc.sizes ds
termination_by xs => sizeOf xs
end
@[leanto] def docSize (d : Doc) : Nat := d.size
@[leanto] def deeper (d : Doc) : Doc := match d with
  | .section_ h => .section_ { h with level := h.level + 1 }
  | d => .section_ { level := 1, body := [d] }

/-- Compared by a function of its own. -/
inductive Tree where
  | node (label : String) (kids : List Tree)
mutual
def Tree.same : Tree → Tree → Bool
  | .node a xs, .node b ys => a == b && Tree.sameAll xs ys
def Tree.sameAll : List Tree → List Tree → Bool
  | [], [] => true
  | x :: xs, y :: ys => x.same y && Tree.sameAll xs ys
  | _, _ => false
end
def Tree.find (s : String) : Tree → Bool
  | .node l ks => l == s || ks.any (find s)
@[leanto] def sameTree (a b : Tree) : Bool := a.same b
@[leanto] def finds (s : String) (t : Tree) : Bool := t.find s

def shown (xs : List Nat) : String := " ".intercalate (xs.map toString)
def yes (b : Bool) : String := if b then "y" else "n"
@[leanto] def report (n : Nat) : String :=
  let table := Table.rows [[.cell 1, .maybe (some [.cell n, .cell 2])], [], [.rows [[.cell 3]], .maybe none]]
  let dir := put (put (.file 0) "a" (.file n)) "b" (put (.file 1) "c" (.file 2))
  let doc := Doc.section_ { level := n % 7, body := [.text "abc", .list #[.item (.text "de") (some true), .item (.section_ ⟨2, []⟩) none]] }
  let tree (k : Nat) := Tree.node "r" [.node "a" [], .node (toString k) [.node "b" []]]
  "; ".intercalate [
    toString (Step.length (.go (some (n, .go (some (2, .go none)))))), toString (cells table), toString (cellsOf [table, .cell 1]),
    shown ((sizeAt dir "a").toList ++ (sizeAt dir "b").toList ++ (sizeAt (.file n) "").toList),
    shown (Tips.all (.fork (.tip [1, n]) (.fork (.tip []) (.tip [3])))),
    shown [docSize doc, docSize (deeper doc), docSize (deeper (.text "x"))],
    yes (sameTree (tree n) (tree 5)) ++ yes (sameTree (tree 1) (.node "r" [])) ++ yes (finds "5" (tree n)) ++ yes (finds "b" (tree n))]

end Small.Fixtures.NestedShapes
