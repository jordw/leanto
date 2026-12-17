import Small.Lib
/-!
# `for` as ordinary recursion

`for x in xs do …` in any monad is Lean's `forIn`, with a body that says whether to go on. Here it is a function
over the list (or a count), proved equal to Lean's own: nothing here is an operation.
-/
namespace Small.For
variable {m : Type → Type} [Monad m] {α β : Type}

/-- `for x in xs`: `b` is what the loop has so far. -/
def each (f : α → β → m (ForInStep β)) (b : β) : List α → m β
  | [] => pure b
  | x :: xs => f x b >>= fun r =>
    match r with
    | .done b => pure b
    | .yield b => each f b xs

/-- `for i in [i : …]`, `k` times, `step` apart. -/
def count (f : Nat → β → m (ForInStep β)) (step : Nat) (b : β) (i k : Nat) : m β :=
  match k with
  | 0 => pure b
  | k + 1 => f i b >>= fun r =>
    match r with
    | .done b => pure b
    | .yield b => count f step b (i + step) k

theorem list (xs : List α) (b : β) (f : α → β → m (ForInStep β)) : forIn xs b f = each f b xs := by
  induction xs generalizing b with
  | nil => simp [each]
  | cons x xs ih =>
    rw [List.forIn_cons, each]; congr 1; funext r; cases r <;> simp [ih]
theorem array (xs : Array α) (b : β) (f : α → β → m (ForInStep β)) : forIn xs b f = each f b xs.toList := by
  rw [← Array.forIn_toList, list]
theorem string [LawfulMonad m] (s : String) (b : β) (f : Char → β → m (ForInStep β)) : forIn s b f = each f b s.toList := by
  rw [String.forIn_eq_forIn_toList, list]
theorem count_eq (f : Nat → β → m (ForInStep β)) (step : Nat) : ∀ (k : Nat) (b : β) (i : Nat),
    each f b (List.range' i k step) = count f step b i k
  | 0, b, i => by simp [each, count]
  | k + 1, b, i => by
    rw [List.range'_succ, each, count]; congr 1; funext r; cases r <;> simp [count_eq f step k]
theorem range1 (a n : Nat) (h : 0 < 1) (b : β) (f : Nat → β → m (ForInStep β)) :
    forIn (Std.Legacy.Range.mk a n 1 h) b f = count f 1 b a (n - a) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', list, count_eq]; simp [Std.Legacy.Range.size]
theorem range (r : Std.Legacy.Range) (b : β) (f : Nat → β → m (ForInStep β)) :
    forIn r b f = count f r.step b r.start ((r.stop - r.start + r.step - 1) / r.step) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', list, count_eq]; rfl
theorem rco [LawfulMonad m] (a n : Nat) (b : β) (f : Nat → β → m (ForInStep β)) :
    forIn (Std.Rco.mk a n) b f = count f 1 b a (n - a) := by
  rw [← count_eq, ← list]
  show forIn' (Std.Rco.mk a n) b (fun a _ => f a) = _
  rw [Std.Rco.forIn'_eq_forIn'_toList]
  show forIn (Std.Rco.mk a n).toList b f = _
  have : (Std.Rco.mk a n).toList = List.range' a (n - a) := by
    apply List.ext_getElem?; intro i
    rw [Nat.getElem?_toList_rco]
    by_cases h : i < n - a
    · rw [List.getElem?_range' h]; simp [h]
    · rw [List.getElem?_eq_none (by simp; omega)]; simp [h]
  rw [this]
theorem rcc [LawfulMonad m] (a n : Nat) (b : β) (f : Nat → β → m (ForInStep β)) :
    forIn (Std.Rcc.mk a n) b f = count f 1 b a (n + 1 - a) := by
  rw [← count_eq, ← list]
  show forIn' (Std.Rcc.mk a n) b (fun a _ => f a) = _
  rw [Std.Rcc.forIn'_eq_forIn'_toList]
  show forIn (Std.Rcc.mk a n).toList b f = _
  have : (Std.Rcc.mk a n).toList = List.range' a (n + 1 - a) := by
    apply List.ext_getElem?; intro i
    rw [Nat.getElem?_toList_rcc]
    by_cases h : i < n + 1 - a
    · rw [List.getElem?_range' h]; simp [h]
    · rw [List.getElem?_eq_none (by simp; omega)]; simp [h]
  rw [this]
/-- These equations, as `asOp`. -/
def table : List (Lean.Name × Option Lean.Name × Lean.Name) :=
  [``list, ``array, ``string, ``range1, ``range, ``rco, ``rcc].map fun t => (``ForIn.forIn, none, t)
end Small.For
