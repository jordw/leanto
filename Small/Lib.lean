import Small.Core
/-!
# What generated code gets from Lean itself

Ordinary Lean, translated and proved like a user's code: nothing here is an operation, and no
target language has its own version.

* A map: a balanced tree.
* Lean's list functions as loops, each proved equal to Lean's own, so that a long list does not
  exhaust the stack.
-/
namespace Small

/-! ## Maps -/

/-- A type that can be a map's key. `lt` must be a strict total order. -/
class Key (α : Type) where
  lt : α → α → Bool

instance : Key Nat := ⟨fun a b => decide (a < b)⟩
instance : Key Int := ⟨fun a b => decide (a < b)⟩
instance : Key String := ⟨fun a b => decide (a < b)⟩

/-- A map: a search tree, balanced by size. Two maps with the same entries can be different trees:
compare `toList`. -/
inductive Map (α β : Type) where
  | leaf
  | node (size : Nat) (key : α) (val : β) (left right : Map α β)

noncomputable instance {α β} [Enc α] [Enc β] : Enc (Map α β) :=
  ⟨fun m => Map.rec (.con 0 []) (fun n k v _ _ l r => .con 1 [enc n, enc k, enc v, l, r]) m⟩

namespace Map
variable {α β : Type}

def empty : Map α β := .leaf
def size : Map α β → Nat
  | leaf => 0
  | node n .. => n
def mk (k : α) (v : β) (l r : Map α β) : Map α β := node (l.size + r.size + 1) k v l r

def rotateL (k : α) (v : β) (l r : Map α β) : Map α β :=
  match r with
  | leaf => mk k v l r
  | node _ rk rv rl rr =>
    if rl.size < 2 * rr.size then mk rk rv (mk k v l rl) rr
    else match rl with
      | leaf => mk rk rv (mk k v l rl) rr
      | node _ k' v' a b => mk k' v' (mk k v l a) (mk rk rv b rr)
def rotateR (k : α) (v : β) (l r : Map α β) : Map α β :=
  match l with
  | leaf => mk k v l r
  | node _ lk lv ll lr =>
    if lr.size < 2 * ll.size then mk lk lv ll (mk k v lr r)
    else match lr with
      | leaf => mk lk lv ll (mk k v lr r)
      | node _ k' v' a b => mk k' v' (mk lk lv ll a) (mk k v b r)
/-- A node of trees that were balanced before one entry came or went. -/
def balance (k : α) (v : β) (l r : Map α β) : Map α β :=
  if l.size + r.size ≤ 1 then mk k v l r
  else if 3 * l.size < r.size then rotateL k v l r
  else if 3 * r.size < l.size then rotateR k v l r
  else mk k v l r

def get? [Key α] (m : Map α β) (k : α) : Option β :=
  match m with
  | leaf => none
  | node _ a b l r => if Key.lt k a then l.get? k else if Key.lt a k then r.get? k else some b
def contains [Key α] (m : Map α β) (k : α) : Bool :=
  match m with
  | leaf => false
  | node _ a _ l r => if Key.lt k a then l.contains k else if Key.lt a k then r.contains k else true
def insert [Key α] (m : Map α β) (k : α) (v : β) : Map α β :=
  match m with
  | leaf => node 1 k v leaf leaf
  | node n a b l r =>
    if Key.lt k a then balance a b (l.insert k v) r
    else if Key.lt a k then balance a b l (r.insert k v)
    else node n k v l r
/-- The first entry, and the rest. -/
def popFirst : Map α β → Option ((α × β) × Map α β)
  | leaf => none
  | node _ k v l r => match l.popFirst with
    | none => some ((k, v), r)
    | some (e, l') => some (e, balance k v l' r)
def join (l r : Map α β) : Map α β :=
  match r.popFirst with
  | none => l
  | some ((k, v), r') => balance k v l r'
def erase [Key α] (m : Map α β) (k : α) : Map α β :=
  match m with
  | leaf => leaf
  | node _ a b l r =>
    if Key.lt k a then balance a b (l.erase k) r
    else if Key.lt a k then balance a b l (r.erase k)
    else join l r
def toListGo (m : Map α β) (acc : List (α × β)) : List (α × β) :=
  match m with
  | leaf => acc
  | node _ k v l r => l.toListGo ((k, v) :: r.toListGo acc)
/-- The entries, in key order. -/
def toList (m : Map α β) : List (α × β) := m.toListGo []
def ofList [Key α] (es : List (α × β)) : Map α β := es.foldl (fun m e => m.insert e.1 e.2) empty
end Map

/-! ## Lean's list functions as loops -/
namespace Loop
variable {α β : Type}

def length (n : Nat) : List α → Nat
  | [] => n
  | _ :: t => length (n + 1) t
def map (f : α → β) (acc : List β) : List α → List β
  | [] => acc.reverse
  | x :: t => map f (f x :: acc) t
def filter (p : α → Bool) (acc : List α) : List α → List α
  | [] => acc.reverse
  | x :: t => if p x then filter p (x :: acc) t else filter p acc t
def filterMap (f : α → Option β) (acc : List β) : List α → List β
  | [] => acc.reverse
  | x :: t => match f x with
    | none => filterMap f acc t
    | some y => filterMap f (y :: acc) t
def flatMap (f : α → List β) (acc : List β) : List α → List β
  | [] => acc.reverse
  | x :: t => flatMap f ((f x).reverseAux acc) t

theorem length_go (xs : List α) : ∀ n, length n xs = n + xs.length := by
  induction xs with
  | nil => intro n; rfl
  | cons _ _ ih => intro n; simp [length, ih]; omega
theorem map_go (f : α → β) (xs : List α) : ∀ acc, map f acc xs = acc.reverse ++ xs.map f := by
  induction xs with
  | nil => intro acc; simp [map]
  | cons _ _ ih => intro acc; simp [map, ih]
theorem filter_go (p : α → Bool) (xs : List α) : ∀ acc, filter p acc xs = acc.reverse ++ xs.filter p := by
  induction xs with
  | nil => intro acc; simp [filter]
  | cons x _ ih => intro acc; cases h : p x <;> simp [filter, ih, h]
theorem filterMap_go (f : α → Option β) (xs : List α) : ∀ acc, filterMap f acc xs = acc.reverse ++ xs.filterMap f := by
  induction xs with
  | nil => intro acc; simp [filterMap]
  | cons x _ ih => intro acc; cases h : f x <;> simp [filterMap, ih, h]
theorem flatMap_go (f : α → List β) (xs : List α) : ∀ acc, flatMap f acc xs = acc.reverse ++ xs.flatMap f := by
  induction xs with
  | nil => intro acc; simp [flatMap]
  | cons x _ ih => intro acc; simp [flatMap, ih, List.reverseAux_eq]

theorem length_eq (xs : List α) : xs.length = length 0 xs := by simp [length_go]
theorem map_eq (f : α → β) (xs : List α) : xs.map f = map f [] xs := by simp [map_go]
theorem filter_eq (p : α → Bool) (xs : List α) : xs.filter p = filter p [] xs := by simp [filter_go]
theorem filterMap_eq (f : α → Option β) (xs : List α) : xs.filterMap f = filterMap f [] xs := by simp [filterMap_go]
theorem flatMap_eq (f : α → List β) (xs : List α) : xs.flatMap f = flatMap f [] xs := by simp [flatMap_go]
theorem append_eq (xs ys : List α) : xs.append ys = xs.reverse.reverseAux ys := by
  simp [List.reverseAux_eq]
theorem foldr_eq (f : α → β → β) (b : β) (xs : List α) : xs.foldr f b = xs.reverse.foldl (fun b a => f a b) b := by
  simp
theorem arrayMap_eq (f : α → β) (xs : Array α) : xs.map f = (xs.toList.map f).toArray := by
  apply Array.toList_inj.mp; exact Array.toList_map
end Loop

/-- The equation a library function is translated by, instead of its definition. -/
def loopEqn : List (Lean.Name × Lean.Name) := [
  (``List.length, ``Loop.length_eq), (``List.map, ``Loop.map_eq), (``List.filter, ``Loop.filter_eq),
  (``List.filterMap, ``Loop.filterMap_eq), (``List.flatMap, ``Loop.flatMap_eq), (``List.append, ``Loop.append_eq),
  (``List.foldr, ``Loop.foldr_eq), (``Array.map, ``Loop.arrayMap_eq)]

end Small
