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

instance : Key Char := ⟨fun a b => decide (a < b)⟩
/-- By the first part, then by the second. -/
instance {α β} [Key α] [Key β] : Key (α × β) :=
  ⟨fun a b => Key.lt a.1 b.1 || (!Key.lt b.1 a.1 && Key.lt a.2 b.2)⟩

/-- A map: a search tree, balanced by size. Two maps with the same entries can be different trees:
compare `toList`. -/
inductive Map (α β : Type) where
  | leaf
  | node (size : Nat) (key : α) (val : β) (left right : Map α β)
  deriving Inhabited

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
def getD [Key α] (m : Map α β) (k : α) (d : β) : β := (m.get? k).getD d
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
instance : EmptyCollection (Map α β) := ⟨empty⟩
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

def take (acc : List α) (n : Nat) : List α → List α
  | [] => acc.reverse
  | x :: t => if n = 0 then acc.reverse else take (x :: acc) (n - 1) t
def takeWhile (p : α → Bool) (acc : List α) : List α → List α
  | [] => acc.reverse
  | x :: t => if p x then takeWhile p (x :: acc) t else acc.reverse
def zipWith {γ : Type} (f : α → β → γ) (acc : List γ) : List α → List β → List γ
  | x :: t, y :: u => zipWith f (f x y :: acc) t u
  | _, _ => acc.reverse

theorem take_go (xs : List α) : ∀ n acc, take acc n xs = acc.reverse ++ xs.take n := by
  induction xs with
  | nil => intro n acc; simp [take]
  | cons x _ ih => intro n acc; cases n <;> simp [take, ih]
theorem takeWhile_go (p : α → Bool) (xs : List α) : ∀ acc, takeWhile p acc xs = acc.reverse ++ xs.takeWhile p := by
  induction xs with
  | nil => intro acc; simp [takeWhile]
  | cons x _ ih => intro acc; cases h : p x <;> simp [takeWhile, ih, h]
theorem zipWith_go {γ : Type} (f : α → β → γ) (xs : List α) : ∀ ys acc, zipWith f acc xs ys = acc.reverse ++ xs.zipWith f ys := by
  induction xs with
  | nil => intro ys acc; simp [zipWith]
  | cons x _ ih => intro ys acc; cases ys <;> simp [zipWith, ih]
def merge (le : α → α → Bool) (acc : List α) : List α → List α → List α
  | [], ys => acc.reverseAux ys
  | xs, [] => acc.reverseAux xs
  | x :: xs, y :: ys => if le x y then merge le (x :: acc) xs (y :: ys) else merge le (y :: acc) (x :: xs) ys
theorem merge_go (le : α → α → Bool) (xs ys : List α) (acc : List α) :
    merge le acc xs ys = acc.reverse ++ List.merge xs ys le := by
  fun_induction merge le acc xs ys <;> simp_all [List.merge, List.reverseAux_eq]
theorem merge_eq (xs ys : List α) (le : α → α → Bool) : List.merge xs ys le = merge le [] xs ys := by simp [merge_go]
theorem mergeSort_eq (xs : List α) (le : α → α → Bool) : xs.mergeSort le = if xs.length ≤ 1 then xs else
    List.merge ((xs.take ((xs.length + 1) / 2)).mergeSort le) ((xs.drop ((xs.length + 1) / 2)).mergeSort le) le := by
  match xs with
  | [] => simp
  | [a] => simp
  | a :: b :: xs =>
    rw [if_neg (by simp)]
    conv => lhs; rw [List.mergeSort]
    simp [List.MergeSort.Internal.splitInTwo_fst, List.MergeSort.Internal.splitInTwo_snd]
theorem getLast_eq (xs : List α) : xs.getLast? = xs.foldl (fun _ x => some x) none := by
  have : ∀ (xs : List α) (o : Option α), xs.foldl (fun _ x => some x) o = if xs = [] then o else xs.getLast? := by
    intro xs
    induction xs with
    | nil => intro o; simp
    | cons x xs ih =>
      intro o; rw [List.foldl_cons, ih]
      cases xs <;> simp [List.getLast?_cons]
  rw [this]; split <;> simp_all
theorem arrAppend (xs ys : Array α) : xs.append ys = (xs.toList ++ ys.toList).toArray := by
  apply Array.toList_inj.mp; simp
theorem arrExtract (xs : Array α) (a b : Nat) : xs.extract a b = ((xs.toList.drop a).take (b - a)).toArray := by
  apply Array.toList_inj.mp; simp [List.extract_eq_take_drop]
theorem arrSetBang (xs : Array α) (i : Nat) (x : α) : xs.set! i x = if h : i < xs.size then xs.set i x h else xs := by
  simp only [Array.set!, Array.setIfInBounds]
theorem arrModify (xs : Array α) (i : Nat) (f : α → α) :
    xs.modify i f = if h : i < xs.size then xs.set i (f xs[i]) h else xs := by
  apply Array.ext
  · split <;> simp
  · intro j h1 h2
    rw [Array.getElem_modify]
    split
    · rename_i e; subst e
      have hj : i < xs.size := by simpa using h1
      simp [hj]
    · split <;> simp_all [Array.getElem_set]
theorem arrEraseBang (xs : Array α) (i : Nat) : xs.eraseIdx! i = if i < xs.size then (xs.toList.eraseIdx i).toArray else #[] := by
  unfold Array.eraseIdx!
  split
  · apply Array.toList_inj.mp; simp [*]
  · rfl
theorem arrAll (xs : Array α) (p : α → Bool) : xs.all p = xs.toList.all p := by simp
theorem arrAny (xs : Array α) (p : α → Bool) : xs.any p = xs.toList.any p := by simp
theorem arrFoldl (f : β → α → β) (i : β) (xs : Array α) : xs.foldl f i = xs.toList.foldl f i := by simp
theorem arrFilter (p : α → Bool) (xs : Array α) : xs.filter p = (xs.toList.filter p).toArray := by
  apply Array.toList_inj.mp; simp
theorem arrContains [BEq α] (xs : Array α) (a : α) : xs.contains a = xs.toList.contains a := by simp
theorem arrIsEmpty (xs : Array α) : xs.isEmpty = decide (xs.size = 0) := rfl
theorem take_eq (n : Nat) (xs : List α) : xs.take n = take [] n xs := by simp [take_go]
theorem takeWhile_eq (p : α → Bool) (xs : List α) : xs.takeWhile p = takeWhile p [] xs := by simp [takeWhile_go]
theorem zipWith_eq {γ : Type} (f : α → β → γ) (xs : List α) (ys : List β) : xs.zipWith f ys = zipWith f [] xs ys := by simp [zipWith_go]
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

/-! ## Conditions and conversions in terms of the operations -/
namespace Loop
/-- Equality of lists, options, from equality of their elements. -/
def eqList {α : Type} (eq : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | x :: xs, y :: ys => if eq x y then eqList eq xs ys else false
  | _, _ => false
def eqOption {α : Type} (eq : α → α → Bool) : Option α → Option α → Bool
  | none, none => true
  | some x, some y => eq x y
  | _, _ => false
end Loop

namespace AsOp
theorem not_ (p : Prop) [i : Decidable (¬p)] [j : Decidable p] : @decide (¬p) i = !(@decide p j) := by
  by_cases h : p <;> simp [h]
theorem and_ (p q : Prop) [i : Decidable (p ∧ q)] [Decidable p] [Decidable q] : @decide (p ∧ q) i = (decide p && decide q) := by
  by_cases h : p <;> by_cases h' : q <;> simp [h, h']
theorem or_ (p q : Prop) [i : Decidable (p ∨ q)] [Decidable p] [Decidable q] : @decide (p ∨ q) i = (decide p || decide q) := by
  by_cases h : p <;> by_cases h' : q <;> simp [h, h']
theorem charEq (a b : Char) [i : Decidable (a = b)] : @decide (a = b) i = decide (a.toNat = b.toNat) := by
  simp only [decide_eq_decide]
  exact ⟨fun h => h ▸ rfl, fun h => Char.ext (UInt32.toNat_inj.mp h)⟩
theorem charLe (a b : Char) [i : Decidable (a ≤ b)] : @decide (a ≤ b) i = decide (a.toNat ≤ b.toNat) := by
  simp only [decide_eq_decide]; exact Iff.rfl
theorem charLt (a b : Char) [i : Decidable (a < b)] : @decide (a < b) i = decide (a.toNat < b.toNat) := by
  simp only [decide_eq_decide]; exact Iff.rfl
theorem charVal (c : Char) : c.val = UInt32.ofNat c.toNat := UInt32.ofNat_toNat.symm
theorem u8Eq (a b : UInt8) [i : Decidable (a = b)] : @decide (a = b) i = decide (a.toNat = b.toNat) := by
  simp only [decide_eq_decide]; exact UInt8.toNat_inj.symm
theorem u8Le (a b : UInt8) [i : Decidable (a ≤ b)] : @decide (a ≤ b) i = decide (a.toNat ≤ b.toNat) := by
  simp only [decide_eq_decide]; exact Iff.rfl
theorem u8Lt (a b : UInt8) [i : Decidable (a < b)] : @decide (a < b) i = decide (a.toNat < b.toNat) := by
  simp only [decide_eq_decide]; exact Iff.rfl
theorem u16Eq (a b : UInt16) [i : Decidable (a = b)] : @decide (a = b) i = decide (a.toNat = b.toNat) := by
  simp only [decide_eq_decide]; exact UInt16.toNat_inj.symm
theorem u16Le (a b : UInt16) [i : Decidable (a ≤ b)] : @decide (a ≤ b) i = decide (a.toNat ≤ b.toNat) := by
  simp only [decide_eq_decide]; exact Iff.rfl
theorem u16Lt (a b : UInt16) [i : Decidable (a < b)] : @decide (a < b) i = decide (a.toNat < b.toNat) := by
  simp only [decide_eq_decide]; exact Iff.rfl
theorem u32Eq (a b : UInt32) [i : Decidable (a = b)] : @decide (a = b) i = decide (a.toNat = b.toNat) := by
  simp only [decide_eq_decide]; exact UInt32.toNat_inj.symm
theorem u32Le (a b : UInt32) [i : Decidable (a ≤ b)] : @decide (a ≤ b) i = decide (a.toNat ≤ b.toNat) := by
  simp only [decide_eq_decide]; exact Iff.rfl
theorem u32Lt (a b : UInt32) [i : Decidable (a < b)] : @decide (a < b) i = decide (a.toNat < b.toNat) := by
  simp only [decide_eq_decide]; exact Iff.rfl
theorem u64Eq (a b : UInt64) [i : Decidable (a = b)] : @decide (a = b) i = decide (a.toNat = b.toNat) := by
  simp only [decide_eq_decide]; exact UInt64.toNat_inj.symm
theorem u64Le (a b : UInt64) [i : Decidable (a ≤ b)] : @decide (a ≤ b) i = decide (a.toNat ≤ b.toNat) := by
  simp only [decide_eq_decide]; exact Iff.rfl
theorem u64Lt (a b : UInt64) [i : Decidable (a < b)] : @decide (a < b) i = decide (a.toNat < b.toNat) := by
  simp only [decide_eq_decide]; exact Iff.rfl
theorem charValNat (c : Char) : c.val.toNat = c.toNat := rfl
theorem intNeg (a : Int) : -a = 0 - a := by omega
theorem natAbs (a : Int) : a.natAbs = if a < 0 then (0 - a).toNat else a.toNat := by split <;> omega
theorem strIsEmpty (s : String) : s.isEmpty = decide (s = "") := by
  rw [Bool.eq_iff_iff]; simp
theorem strLength (s : String) : s.length = s.toList.length := String.length_toList.symm
theorem natCases {β : Type} (n : Nat) (z : β) (s : Nat → β) :
    @Nat.casesOn (fun _ => β) n z s = if n = 0 then z else s (n - 1) := by cases n <;> rfl
theorem ndrecSymm {α β : Type} {a b : α} (m : β) (h : b = a) : @Eq.ndrec_symm α a (fun _ => β) m b h = m := by cases h; rfl
theorem ndrec {α β : Type} {a b : α} (m : β) (h : a = b) : @Eq.ndrec α a (fun _ => β) m b h = m := by cases h; rfl
theorem eqRec {α β : Type} {a b : α} (m : β) (h : a = b) : @Eq.rec α a (fun _ _ => β) m b h = m := by cases h; rfl
theorem boolEq (a b : Bool) [i : Decidable (a = b)] : @decide (a = b) i = if a then b else !b := by
  cases a <;> cases b <;> simp
theorem listEq {α : Type} (a b : List α) [i : Decidable (a = b)] [DecidableEq α] :
    @decide (a = b) i = Loop.eqList (fun x y => decide (x = y)) a b := by
  rw [Bool.eq_iff_iff]
  induction a generalizing b with
  | nil => cases b <;> simp [Loop.eqList]
  | cons x xs ih => cases b with
    | nil => simp [Loop.eqList]
    | cons y ys =>
      have : DecidableEq (List α) := inferInstance
      have := @ih ys (this _ _)
      simp only [decide_eq_true_eq] at this
      simp [Loop.eqList, ← this]
theorem optionEq {α : Type} (a b : Option α) [i : Decidable (a = b)] [DecidableEq α] :
    @decide (a = b) i = Loop.eqOption (fun x y => decide (x = y)) a b := by
  rw [Bool.eq_iff_iff]; cases a <;> cases b <;> simp [Loop.eqOption]
theorem pairEq {α β : Type} (a b : α × β) [i : Decidable (a = b)] [DecidableEq α] [DecidableEq β] :
    @decide (a = b) i = (decide (a.1 = b.1) && decide (a.2 = b.2)) := by
  rw [Bool.eq_iff_iff]; simp [Prod.ext_iff]
theorem arrayEq {α : Type} (a b : Array α) [i : Decidable (a = b)] [DecidableEq α] :
    @decide (a = b) i = decide (a.toList = b.toList) := by
  rw [Bool.eq_iff_iff]; simp
theorem strCompare (a b : String) : compare a b = if a < b then .lt else if a = b then .eq else .gt := by
  by_cases h : a < b
  · rw [if_pos h]; exact Std.compare_eq_lt.mpr h
  · rw [if_neg h]
    by_cases e : a = b
    · rw [if_pos e]; exact Std.LawfulEqOrd.compare_eq_iff_eq.mpr e
    · rw [if_neg e]
      cases hc : compare a b with
      | lt => exact absurd (Std.compare_eq_lt.mp hc) h
      | eq => exact absurd (Std.LawfulEqOrd.compare_eq_iff_eq.mp hc) e
      | gt => rfl
theorem bne_ {α : Type} [BEq α] (a b : α) : (a != b) = !(a == b) := rfl
theorem arrGetBang {α : Type} [Inhabited α] (xs : Array α) (i : Nat) : xs[i]! = if h : i < xs.size then xs[i] else default := by
  split <;> simp_all
theorem listGetBang {α : Type} [Inhabited α] (xs : List α) (i : Nat) : xs[i]! = xs.getD i default := by simp [List.getD]
theorem arrEq {α : Type} [BEq α] (xs ys : Array α) : (xs == ys) = (xs.toList == ys.toList) := by simp
theorem id_ {α : Type} (a : α) : id a = a := rfl
theorem natZero : Nat.zero = 0 := rfl
theorem natSucc (n : Nat) : Nat.succ n = n + 1 := rfl
theorem natCast (n : Nat) : @Nat.cast Int instNatCastInt n = Int.ofNat n := rfl
theorem natCast' (n : Nat) : @IntCast.intCast Int instIntCastInt (Int.ofNat n) = Int.ofNat n := rfl
theorem ofNat_val {n : Nat} (h : n < 55296) : (Char.ofNat n).val.toNat = n := by
  have hv : n.isValidChar := .inl h
  simp [Char.ofNat, hv, Char.ofNatAux]
theorem toUpper (c : Char) : c.toUpper = if 97 ≤ c.toNat ∧ c.toNat ≤ 122 then Char.ofNat (c.toNat - 32) else c := by
  have hc : ('a'.val ≤ c.val ∧ c.val ≤ 'z'.val) ↔ (97 ≤ c.toNat ∧ c.toNat ≤ 122) := Iff.rfl
  unfold Char.toUpper
  by_cases h : 97 ≤ c.toNat ∧ c.toNat ≤ 122
  · rw [dif_pos (hc.mpr h), if_pos h]
    apply Char.ext; apply UInt32.toNat_inj.mp
    rw [ofNat_val (by omega)]
    show (c.val + ('A'.val - 'a'.val)).toNat = _
    have h1 : ('A'.val - 'a'.val).toNat = 4294967264 := by decide
    have h2 : c.val.toNat = c.toNat := rfl
    rw [UInt32.toNat_add, h1, h2]; omega
  · rw [dif_neg (fun x => h (hc.mp x)), if_neg h]
theorem toLower (c : Char) : c.toLower = if 65 ≤ c.toNat ∧ c.toNat ≤ 90 then Char.ofNat (c.toNat + 32) else c := by
  have hc : (c.val ≥ 'A'.val ∧ c.val ≤ 'Z'.val) ↔ (65 ≤ c.toNat ∧ c.toNat ≤ 90) := Iff.rfl
  unfold Char.toLower
  by_cases h : 65 ≤ c.toNat ∧ c.toNat ≤ 90
  · rw [dif_pos (hc.mpr h), if_pos h]
    apply Char.ext; apply UInt32.toNat_inj.mp
    rw [ofNat_val (by omega)]
    show (c.val + ('a'.val - 'A'.val)).toNat = _
    have h1 : ('a'.val - 'A'.val).toNat = 32 := by decide
    have h2 : c.val.toNat = c.toNat := rfl
    rw [UInt32.toNat_add, h1, h2]; omega
  · rw [dif_neg (fun x => h (hc.mp x)), if_neg h]
end AsOp

/-- Rewrites by the head of the term; for `decide p`, by the head of `p` and the type it compares (`none`: any). -/
def asOp : List (Lean.Name × Option Lean.Name × Lean.Name) := [
  (``Not, none, ``AsOp.not_), (``Ne, none, ``AsOp.not_), (``And, none, ``AsOp.and_), (``Or, none, ``AsOp.or_),
  (``Eq, some ``Char, ``AsOp.charEq), (``LE.le, some ``Char, ``AsOp.charLe), (``LT.lt, some ``Char, ``AsOp.charLt),
  (``GE.ge, some ``Char, ``AsOp.charLe), (``GT.gt, some ``Char, ``AsOp.charLt),
  (``Eq, some ``UInt8, ``AsOp.u8Eq), (``LE.le, some ``UInt8, ``AsOp.u8Le), (``LT.lt, some ``UInt8, ``AsOp.u8Lt),
  (``GE.ge, some ``UInt8, ``AsOp.u8Le), (``GT.gt, some ``UInt8, ``AsOp.u8Lt),
  (``Eq, some ``UInt16, ``AsOp.u16Eq), (``LE.le, some ``UInt16, ``AsOp.u16Le), (``LT.lt, some ``UInt16, ``AsOp.u16Lt),
  (``GE.ge, some ``UInt16, ``AsOp.u16Le), (``GT.gt, some ``UInt16, ``AsOp.u16Lt),
  (``Eq, some ``UInt32, ``AsOp.u32Eq), (``LE.le, some ``UInt32, ``AsOp.u32Le), (``LT.lt, some ``UInt32, ``AsOp.u32Lt),
  (``GE.ge, some ``UInt32, ``AsOp.u32Le), (``GT.gt, some ``UInt32, ``AsOp.u32Lt),
  (``Eq, some ``UInt64, ``AsOp.u64Eq), (``LE.le, some ``UInt64, ``AsOp.u64Le), (``LT.lt, some ``UInt64, ``AsOp.u64Lt),
  (``GE.ge, some ``UInt64, ``AsOp.u64Le), (``GT.gt, some ``UInt64, ``AsOp.u64Lt),
  (``Nat.casesOn, none, ``AsOp.natCases), (``Eq.ndrec_symm, none, ``AsOp.ndrecSymm), (``Eq.ndrec, none, ``AsOp.ndrec),
  (``Eq.rec, none, ``AsOp.eqRec), (``Eq, some ``Bool, ``AsOp.boolEq), (``Eq, some ``List, ``AsOp.listEq),
  (``Eq, some ``Option, ``AsOp.optionEq), (``Eq, some ``Prod, ``AsOp.pairEq), (``Eq, some ``Array, ``AsOp.arrayEq),
  (``id, none, ``AsOp.id_), (``bne, none, ``AsOp.bne_), (``Nat.zero, none, ``AsOp.natZero), (``Nat.succ, none, ``AsOp.natSucc), (``Array.all, none, ``Loop.arrAll), (``Array.any, none, ``Loop.arrAny), (``Array.isEmpty, none, ``Loop.arrIsEmpty),
  (``Array.foldl, none, ``Loop.arrFoldl), (``Array.filter, none, ``Loop.arrFilter), (``Array.contains, none, ``Loop.arrContains), (``GetElem?.getElem!, some ``Array, ``AsOp.arrGetBang), (``GetElem?.getElem!, some ``List, ``AsOp.listGetBang),
  (``BEq.beq, some ``Array, ``AsOp.arrEq), (``Ord.compare, some ``String, ``AsOp.strCompare), (``Nat.cast, some ``Int, ``AsOp.natCast),
  (``Char.toUpper, none, ``AsOp.toUpper), (``Char.toLower, none, ``AsOp.toLower),
  (``UInt32.toNat, none, ``AsOp.charValNat), (``Char.val, none, ``AsOp.charVal),
  (``Neg.neg, some ``Int, ``AsOp.intNeg), (``Int.neg, none, ``AsOp.intNeg), (``Int.natAbs, none, ``AsOp.natAbs),
  (``String.isEmpty, none, ``AsOp.strIsEmpty), (``String.length, none, ``AsOp.strLength)]

/-- The equation a library function is translated by, instead of its definition. -/
def loopEqn : List (Lean.Name × Lean.Name) := [
  (``List.length, ``Loop.length_eq), (``List.map, ``Loop.map_eq), (``List.filter, ``Loop.filter_eq),
  (``List.filterMap, ``Loop.filterMap_eq), (``List.flatMap, ``Loop.flatMap_eq), (``List.append, ``Loop.append_eq),
  (``List.foldr, ``Loop.foldr_eq), (``List.take, ``Loop.take_eq), (``List.getLast?, ``Loop.getLast_eq),
  (``List.merge, ``Loop.merge_eq), (``List.mergeSort, ``Loop.mergeSort_eq), (``Array.append, ``Loop.arrAppend),
  (``Array.extract, ``Loop.arrExtract), (``Array.set!, ``Loop.arrSetBang), (``Array.modify, ``Loop.arrModify),
  (``Array.eraseIdx!, ``Loop.arrEraseBang),
  (``List.takeWhile, ``Loop.takeWhile_eq), (``List.zipWith, ``Loop.zipWith_eq), (``Array.map, ``Loop.arrayMap_eq)]

end Small
