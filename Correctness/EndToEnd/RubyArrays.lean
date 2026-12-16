import Correctness.EndToEnd.RubySInt

/-!
# Ruby links: arrays, positions and options (`option_map`, `array_size`, `array_get`,
`array_set`, `array_push`, `array_foldl`, `array_all`, `list_take`, `list_dropn`,
`list_last`, `list_erase_idx`, `list_range`, `list_at`, `list_done`, `index_zero`,
`index_add`, `panic_unless`)

The runtime functions are quoted from runtime/rb/lib/leanto/runtime.rb. Where the
printer writes a primitive inline because it knows the sequence's kind (`xs.length`,
`xs[i]`, `[*xs, x]`, `xs.head`, `xs.nil?`, `i >= xs.length`), the inline form is the
runtime function's branch for that kind, so one statement covers both.
-/

namespace Correctness.EndToEnd

open Leanto.IR Leanto.IR.Eval Leanto.EndToEnd Correctness.Eval
open Correctness.Runtime.Ruby

/- source: runtime/rb/lib/leanto/runtime.rb
    def option_map(o) = o.equal?(NONE) ? NONE : Some.new(yield(o.value))
-/
def rbOptionMap (ap : Val → List Val → EvalM Val) (f : Val) (o : Option Val) : EvalM Val :=
  if rbIsNone o then pure (.opt rbNone) else do return .opt (rbSome (← rbYield ap f [rbValue o .unit]))

-- model: `xs.length` is the number of elements of an Array (Array#length); `xs[i]`, for
-- `0 <= i < xs.length`, the element at `i`, and `nil` for `i >= xs.length` (Array#[]).
def rbArrIndex (xs : List Val) (i : Nat) : Option Val := if i < xs.length then xs[i]? else none

/- source: runtime/rb/lib/leanto/runtime.rb
    def array_size(xs) = xs.is_a?(Array) ? xs.length : list_length(xs)
-/
def rbArraySize (q : RSeq) : Nat := rbListLength q

/- source: runtime/rb/lib/leanto/runtime.rb
    def list_dropn(n, xs)
      return (n >= xs.length ? [] : xs.drop(n)) if xs.is_a?(Array)

      while xs && n.positive?
        xs = xs.tail
        n -= 1
      end
      xs
    end
-/
-- model: `xs.drop(n)` is the array without its first `n` elements (Array#drop).
/-- The chain loop of `list_dropn` (and of `list_nth`). -/
def rbDropLoop : Nat → List Val → List Val
  | _, [] => []
  | 0, xs => xs
  | n + 1, _ :: xs => rbDropLoop n xs

def rbListDropn (n : Nat) : RSeq → RSeq
  | .arr xs => .arr (if n ≥ xs.length then [] else xs.drop n)
  | .chain xs => .chain (rbDropLoop n xs)

/- source: runtime/rb/lib/leanto/runtime.rb
    def list_nth(xs, i)
      return xs[i] if xs.is_a?(Array) && i < xs.length
      return nil if xs.is_a?(Array)

      while xs && i.positive?
        xs = xs.tail
        i -= 1
      end
      xs&.head
    end
-/
-- model: `xs&.head` is `nil` for `nil` and the head of a cell (Ruby docs, safe navigation).
/-- The element at `i` (`some`), or `nil` past the end (`none`). -/
def rbListNth : RSeq → Nat → Option Val
  | .arr xs, i => rbArrIndex xs i
  | .chain xs, i => (rbDropLoop i xs).head?

/- source: runtime/rb/lib/leanto/runtime.rb
    def array_get(xs, i) = xs.is_a?(Array) ? xs[i] : list_nth(xs, i)
-/
def rbArrayGet : RSeq → Nat → Option Val
  | .arr xs, i => rbArrIndex xs i
  | .chain xs, i => rbListNth (.chain xs) i

/- source: runtime/rb/lib/leanto/runtime.rb
    def list_at(xs, i) = xs.is_a?(Array) ? xs[i] : list_nth(xs, i)
-/
def rbListAt : RSeq → Nat → Option Val
  | .arr xs, i => rbArrIndex xs i
  | .chain xs, i => rbListNth (.chain xs) i

/- source: runtime/rb/lib/leanto/runtime.rb
    def list_done(xs, i) = xs.is_a?(Array) ? i >= xs.length : list_dropn(i, xs).nil?
-/
def rbListDone : RSeq → Nat → Bool
  | .arr xs, i => decide (i ≥ xs.length)
  | .chain xs, i => (rbDropLoop i xs).isEmpty

/- source: runtime/rb/lib/leanto/runtime.rb
    def array_set(xs, i, v)
      xs = seq_a(xs)
      return xs if i >= xs.length

      xs.dup.tap { |out| out[i] = v }
    end
-/
-- model: `xs.dup` is a new Array of the same elements, and `out[i] = v`, for
-- `0 <= i < out.length`, replaces its element at `i` (Array#dup, Array#[]=; `tap` returns
-- its receiver).
def rbArraySet (q : RSeq) (i : Nat) (v : Val) : List Val :=
  let xs := rbSeqA q
  if i ≥ xs.length then xs else xs.set i v

/- source: runtime/rb/lib/leanto/runtime.rb
    def array_push(xs, v) = [*seq_a(xs), v]
-/
-- model: `[*a, v]` is the Array of `a`'s elements followed by `v` (Ruby docs, Array
-- literals and the splat operator).
def rbArrayPush (q : RSeq) (v : Val) : List Val := rbSeqA q ++ [v]

/- source: runtime/rb/lib/leanto/runtime.rb
    def list_take(n, xs)
      return (n >= xs.length ? xs : xs.take(n)) if xs.is_a?(Array)

      out = []
      while xs && n.positive?
        out << xs.head
        xs = xs.tail
        n -= 1
      end
      list_of_array(out)
    end
-/
-- model: `xs.take(n)` is the array of the first `n` elements (Array#take).
def rbTakeLoop : List Val → Nat → List Val → List Val
  | out, _, [] => out
  | out, 0, _ => out
  | out, n + 1, x :: xs => rbTakeLoop (out ++ [x]) n xs

def rbListTake (n : Nat) : RSeq → RSeq
  | .arr xs => .arr (if n ≥ xs.length then xs else xs.take n)
  | .chain xs => .chain (rbListOfArray (rbTakeLoop [] n xs))

/- source: runtime/rb/lib/leanto/runtime.rb
    def list_last(xs)
      return (xs.empty? ? NONE : Some.new(xs[-1])) if xs.is_a?(Array)
      return NONE if xs.nil?

      xs = xs.tail while xs.tail
      Some.new(xs.head)
    end
-/
-- model: `xs[-1]` is the last element of a non-empty array (Array#[]).
def rbLastLoop : Val → List Val → Val
  | x, [] => x
  | _, y :: ys => rbLastLoop y ys

def rbListLast : RSeq → Option Val
  | .arr xs => if xs.isEmpty then rbNone else rbSome (xs.getLast?.getD .unit)
  | .chain [] => rbNone
  | .chain (x :: xs) => rbSome (rbLastLoop x xs)

/- source: runtime/rb/lib/leanto/runtime.rb
    def list_erase_idx(xs, i)
      a = seq_a(xs)
      return xs if i >= a.length

      same_kind(xs, a[0...i] + a[(i + 1)..])
    end
-/
-- model: `a[0...i]` and `a[(i + 1)..]` are the elements before `i` and after it, and `+`
-- concatenates (Array#[] with a Range, Array#+).
def rbListEraseIdx (q : RSeq) (i : Nat) : RSeq :=
  let a := rbSeqA q
  if i ≥ a.length then q else rbSameKind q (a.take i ++ a.drop (i + 1))

/- source: runtime/rb/lib/leanto/runtime.rb
    def list_range(n)
      l = nil
      i = n - 1
      while i >= 0
        l = Cons.new(i, l)
        i -= 1
      end
      l
    end
-/
/-- The loop of `list_range`, with `k` the iterations left (`i = k - 1`). -/
def rbRangeLoop : Nat → List Val → List Val
  | 0, l => l
  | k + 1, l => rbRangeLoop k (.nat k :: l)

def rbListRange (n : Nat) : List Val := rbRangeLoop n []

/- source: runtime/rb/lib/leanto/runtime.rb
    def panic_unless(ok, msg, val)
      $stderr.puts(msg) unless ok
      val
    end
-/
-- model: `$stderr.puts(msg)` writes the message and returns `nil` (IO#puts); the method's
-- value is `val`.
def rbPanicUnless (_ok : Bool) (_msg val : Val) : Val := val

-- model: `f.(a, …)` calls the Proc `f` (a lambda generated code wrote) on the arguments
-- (Ruby docs, Proc#call; `.()` is its shorthand): the Ruby semantics' application of the
-- closure, which `ruby_lambda_eq_ir` proves the IR's `applyValD`, the `apply` the
-- evaluator passes to `evalPrim`.
def rbCall (ap : Val → List Val → EvalM Val) (f : Val) (args : List Val) : EvalM Val := ap f args

/- source: runtime/rb/lib/leanto/runtime.rb
    def array_foldl(f, init, xs, start, stop) = array_range(xs, start, stop).reduce(init) { |acc, x| f.(acc, x) }
-/
-- model: `xs.reduce(init) { |acc, x| … }` runs the block on the accumulator and each
-- element in order, from `init` (Enumerable#reduce).
def rbReduce (ap : Val → List Val → EvalM Val) (f : Val) : Val → List Val → EvalM Val
  | acc, [] => pure acc
  | acc, x :: xs => do let acc ← rbCall ap f [acc, x]; rbReduce ap f acc xs

def rbArrayFoldl (ap : Val → List Val → EvalM Val) (f init : Val) (q : RSeq) (i j : Nat) : EvalM Val :=
  rbReduce ap f init (rbArrayRange q i j)

/- source: runtime/rb/lib/leanto/runtime.rb
    def array_all(xs, p, start, stop) = array_range(xs, start, stop).all? { |x| p.(x) }
-/
def rbArrayAll (ap : Val → List Val → EvalM Val) (f : Val) (q : RSeq) (i j : Nat) : EvalM Bool :=
  rbAll ap f (rbArrayRange q i j)

/-! ## The links -/

def RLOptionMap : Prop :=
  ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (f : Val) (o : Option Val) (v : Val),
    runM (evalPrim ap .option_map [f, .opt o]) p s = .ok (v, s') → runM (rbOptionMap ap f o) p s = .ok (v, s')

def RLArraySize : Prop :=
  ∀ (a : Val) (q : RSeq) v, rseqOf a = some q → RRan .array_size [a] v → v = .nat (rbArraySize q)

def RLArrayGet : Prop :=
  ∀ (a : Val) (q : RSeq) (i : Nat) v, rseqOf a = some q → RRan .array_get [a, .nat i] v → rbArrayGet q i = some v

def RLListAt : Prop :=
  ∀ (a : Val) (q : RSeq) (i : Nat) v, rseqOf a = some q → RRan .list_at [a, .nat i] v → rbListAt q i = some v

def RLListDone : Prop :=
  ∀ (a : Val) (q : RSeq) (i : Nat) v, rseqOf a = some q → RRan .list_done [a, .nat i] v → v = .bool (rbListDone q i)

def RLArraySet : Prop :=
  ∀ (a : Val) (q : RSeq) (i : Nat) x v, rseqOf a = some q → RRan .array_set [a, .nat i, x] v →
    v = .array (rbArraySet q i x).toArray

def RLArrayPush : Prop :=
  ∀ (a : Val) (q : RSeq) x v, rseqOf a = some q → RRan .array_push [a, x] v → v = .array (rbArrayPush q x).toArray

def RLListTake : Prop :=
  ∀ (a : Val) (q : RSeq) (n : Nat) v, rseqOf a = some q → RRan .list_take [.nat n, a] v → v = (rbListTake n q).val

def RLListDropn : Prop :=
  ∀ (a : Val) (q : RSeq) (n : Nat) v, rseqOf a = some q → RRan .list_dropn [.nat n, a] v → v = (rbListDropn n q).val

def RLListLast : Prop :=
  ∀ (a : Val) (q : RSeq) v, rseqOf a = some q → RRan .list_last [a] v → v = .opt (rbListLast q)

def RLListEraseIdx : Prop :=
  ∀ (a : Val) (q : RSeq) (i : Nat) v, rseqOf a = some q → RRan .list_erase_idx [a, .nat i] v →
    v = (rbListEraseIdx q i).val

def RLListRange : Prop :=
  ∀ (n : Nat) v, RRan .list_range [.nat n] v → v = .list (rbListRange n)

def RLPanicUnless : Prop :=
  ∀ (ok : Bool) (msg e v : Val), RRan .panic_unless [.bool ok, msg, e] v → v = rbPanicUnless ok msg e

def RLIndexZero : Prop := ∀ v, RRan .index_zero [] v → v = .nat 0

def RLIndexAdd : Prop :=
  ∀ (a b : Nat) v, RRan .index_add [.nat a, .nat b] v → ∃ n : Nat, v = .nat n ∧ (n : Int) = rbAdd a b

def RLArrayFoldl : Prop :=
  ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (f init a : Val) (q : RSeq) (i j : Nat) (v : Val),
    rseqOf a = some q → runM (evalPrim ap .array_foldl [f, init, a, .nat i, .nat j]) p s = .ok (v, s') →
    runM (rbArrayFoldl ap f init q i j) p s = .ok (v, s')

def RLArrayAll : Prop :=
  ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (a f : Val) (q : RSeq) (i j : Nat) (v : Val),
    rseqOf a = some q → runM (evalPrim ap .array_all [a, f, .nat i, .nat j]) p s = .ok (v, s') →
    ∃ s'', runM (do return Val.bool (← rbArrayAll ap f q i j)) p s = .ok (v, s'')

/-! ## Loops -/

theorem rbDropLoop_eq : ∀ (n : Nat) (xs : List Val), rbDropLoop n xs = xs.drop n
  | _, [] => by simp [rbDropLoop]
  | 0, _ :: _ => rfl
  | n + 1, _ :: xs => by simp [rbDropLoop, rbDropLoop_eq n xs]

theorem rbTakeLoop_eq : ∀ (out : List Val) (n : Nat) (xs : List Val), rbTakeLoop out n xs = out ++ xs.take n
  | _, _, [] => by simp [rbTakeLoop]
  | _, 0, _ :: _ => by simp [rbTakeLoop]
  | out, n + 1, x :: xs => by simp [rbTakeLoop, rbTakeLoop_eq (out ++ [x]) n xs]

theorem rbLastLoop_eq : ∀ (x : Val) (xs : List Val), some (rbLastLoop x xs) = (x :: xs).getLast?
  | _, [] => rfl
  | _, y :: ys => by rw [rbLastLoop, rbLastLoop_eq y ys]; simp

theorem rbRangeLoop_eq : ∀ (k : Nat) (l : List Val), rbRangeLoop k l = (List.range k).map .nat ++ l
  | 0, l => rfl
  | k + 1, l => by simp [rbRangeLoop, rbRangeLoop_eq k, List.range_succ]

theorem rbReduce_eq (ap : Val → List Val → EvalM Val) (f : Val) :
    ∀ (acc : Val) (xs : List Val), rbReduce ap f acc xs = xs.foldlM (fun acc x => ap f [acc, x]) acc
  | _, [] => rfl
  | acc, x :: xs => by
    simp only [rbReduce, rbCall, List.foldlM_cons]
    congr 1; funext a; exact rbReduce_eq ap f a xs

theorem rbArrayRange_eq (q : RSeq) (i j : Nat) :
    rbArrayRange q i j = (q.elems.drop i).take (j - i) := by
  unfold rbArrayRange
  rw [rbSeqA_elems]
  generalize q.elems = xs
  by_cases h : i < min j xs.length
  · simp only [h, ↓reduceIte]
    rw [← range_sub xs i j, Nat.min_eq_left (by omega : i ≤ xs.length)]
  · simp only [h, ↓reduceIte]
    symm; rw [List.take_eq_nil_iff]
    by_cases hj : j ≤ i
    · left; omega
    · right; simp; omega

/-! ## The proofs -/

theorem arrayOf_q {a : Val} {q : RSeq} (h : rseqOf a = some q) {p : Program} {st : EvalState} :
    runM (arrayOf a) p st = .ok (q.elems.toArray, st) := by
  cases a <;> simp [rseqOf] at h <;> subst h <;> rfl

theorem listOf_q {a : Val} {q : RSeq} (h : rseqOf a = some q) {p : Program} {st : EvalState} :
    runM (listOf a) p st = .ok (q.elems, st) := by
  cases a <;> simp [rseqOf] at h <;> subst h <;> rfl

theorem rlink_option_map : RLOptionMap := by
  intro ap p s s' f o v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [optOf] at h
  simp only [pure_bind] at h
  cases o with
  | none => simpa [rbOptionMap, rbIsNone, rbNone] using h
  | some x => simpa [rbOptionMap, rbIsNone, rbSome, rbValue, rbYield] using h

theorem rlink_array_size : RLArraySize := by
  rintro a q v hq ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨xs, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  rw [arrayOf_q hq] at h1; cases h1
  rw [(runM_pure_ok' h2).1]
  cases q <;> simp [rbArraySize, rbListLength, rbLenLoop_eq, RSeq.elems]

theorem rbArrIndex_eq (xs : List Val) (i : Nat) : rbArrIndex xs i = xs[i]? := by
  unfold rbArrIndex
  by_cases h : i < xs.length
  · simp [h]
  · simp [h]

theorem rbListNth_eq (q : RSeq) (i : Nat) : rbListNth q i = q.elems[i]? := by
  cases q with
  | arr xs => exact rbArrIndex_eq xs i
  | chain xs =>
    simp only [rbListNth, rbDropLoop_eq, RSeq.elems]
    rw [List.head?_drop]

theorem rlink_array_get : RLArrayGet := by
  rintro a q i v hq ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨xs, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  rw [arrayOf_q hq] at h1; cases h1
  dsimp only [natOf] at h2; simp only [pure_bind] at h2
  have e : rbArrayGet q i = q.elems[i]? := by
    cases q
    · exact rbArrIndex_eq _ i
    · simp only [rbArrayGet]; exact rbListNth_eq _ i
  rw [e]
  revert h2
  simp only [List.getElem?_toArray]
  cases q.elems[i]? with
  | some w => intro h2; exact congrArg some (runM_pure_ok' h2).1.symm
  | none => intro h2; exact (runM_failWith_ne h2).elim

theorem rlink_list_at : RLListAt := by
  rintro a q i v hq ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨xs, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  rw [listOf_q hq] at h1; cases h1
  dsimp only [natOf] at h2; simp only [pure_bind] at h2
  have e : rbListAt q i = q.elems[i]? := by
    cases q
    · exact rbArrIndex_eq _ i
    · simp only [rbListAt]; exact rbListNth_eq _ i
  rw [e]
  revert h2
  cases q.elems[i]? with
  | some w => intro h2; exact congrArg some (runM_pure_ok' h2).1.symm
  | none => intro h2; exact (runM_failWith_ne h2).elim

theorem rlink_list_done : RLListDone := by
  rintro a q i v hq ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨xs, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  rw [listOf_q hq] at h1; cases h1
  dsimp only [natOf] at h2; simp only [pure_bind] at h2
  rw [(runM_pure_ok' h2).1]
  cases q with
  | arr xs => simp only [rbListDone, RSeq.elems]; exact congrArg Val.bool (decide_eq_decide.mpr (by omega))
  | chain xs =>
    show Val.bool (decide (xs.length ≤ i)) = Val.bool ((rbDropLoop i xs).isEmpty)
    rw [rbDropLoop_eq]
    congr 1
    by_cases hl : xs.length ≤ i
    · simp [hl, List.drop_eq_nil_iff]
    · have h1 : (List.drop i xs).isEmpty = false := by
        rw [Bool.eq_false_iff]; simp [List.isEmpty_iff, List.drop_eq_nil_iff]; omega
      rw [h1]; simp only [decide_eq_false_iff_not]; omega

theorem rlink_array_set : RLArraySet := by
  rintro a q i x v hq ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨xs, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  rw [arrayOf_q hq] at h1; cases h1
  dsimp only [natOf] at h2; simp only [pure_bind] at h2
  rw [(runM_pure_ok' h2).1]
  unfold rbArraySet
  rw [rbSeqA_elems]
  by_cases hi : i < q.elems.length
  · simp only [show ¬ i ≥ q.elems.length by omega, ↓reduceIte]
    congr 1
    apply Array.ext'
    simp [hi, Array.set!, Array.setIfInBounds]
  · simp only [List.size_toArray, hi, ↓reduceIte, show i ≥ q.elems.length by omega]

theorem rlink_array_push : RLArrayPush := by
  rintro a q x v hq ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨xs, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  rw [arrayOf_q hq] at h1; cases h1
  rw [(runM_pure_ok' h2).1]
  simp [rbArrayPush, rbSeqA_elems]

theorem rlink_list_take : RLListTake := by
  rintro a q n v hq ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨xs, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  rw [rseqOf_elems hq] at h1; cases h1
  dsimp only [natOf] at h2; simp only [pure_bind] at h2
  rw [(runM_pure_ok' h2).1]
  cases q with
  | arr xs =>
    simp only [rbListTake, RSeq.val, RSeq.elems, RSeq.isArray, seqVal, ↓reduceIte]
    by_cases hn : n ≥ xs.length
    · simp [hn, List.take_of_length_le hn]
    · simp [hn]
  | chain xs => simp [rbListTake, RSeq.val, RSeq.elems, RSeq.isArray, seqVal, rbTakeLoop_eq]

theorem rlink_list_dropn : RLListDropn := by
  rintro a q n v hq ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨xs, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  rw [rseqOf_elems hq] at h1; cases h1
  dsimp only [natOf] at h2; simp only [pure_bind] at h2
  rw [(runM_pure_ok' h2).1]
  cases q with
  | arr xs =>
    simp only [rbListDropn, RSeq.val, RSeq.elems, RSeq.isArray, seqVal, ↓reduceIte]
    by_cases hn : n ≥ xs.length
    · simp [hn, List.drop_of_length_le hn]
    · simp [hn]
  | chain xs => simp [rbListDropn, RSeq.val, RSeq.elems, RSeq.isArray, seqVal, rbDropLoop_eq]

theorem rlink_list_last : RLListLast := by
  rintro a q v hq ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨xs, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  rw [rseqOf_elems hq] at h1; cases h1
  rw [(runM_pure_ok' h2).1]
  cases q with
  | arr xs =>
    cases hx : xs.getLast? with
    | none => simp [rbListLast, RSeq.elems, rbNone, List.getLast?_eq_none_iff.mp hx]
    | some y =>
      have hne : xs ≠ [] := by intro e; subst e; simp at hx
      simp [rbListLast, RSeq.elems, rbSome, hx, hne]
  | chain xs =>
    cases xs with
    | nil => rfl
    | cons x xs => simp only [rbListLast, RSeq.elems, rbSome]; rw [rbLastLoop_eq]

theorem rlink_list_erase_idx : RLListEraseIdx := by
  rintro a q i v hq ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨xs, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  rw [rseqOf_elems hq] at h1; cases h1
  dsimp only [natOf] at h2; simp only [pure_bind] at h2
  rw [(runM_pure_ok' h2).1]
  unfold rbListEraseIdx
  rw [rbSeqA_elems]
  by_cases hi : i ≥ q.elems.length
  · simp only [hi, ↓reduceIte, List.eraseIdx_of_length_le hi]
    cases q <;> simp [RSeq.val, RSeq.isArray, seqVal, RSeq.elems]
  · simp only [hi, ↓reduceIte, rbSameKind_val, List.eraseIdx_eq_take_drop_succ]

theorem rlink_list_range : RLListRange := by
  rintro n v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [natOf] at h
  simp only [pure_bind] at h
  rw [(runM_pure_ok' h).1, rbListRange, rbRangeLoop_eq]; simp

theorem rlink_panic_unless : RLPanicUnless := by
  rintro ok msg e v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [boolOf] at h
  simp only [pure_bind] at h
  exact (runM_pure_ok' h).1

theorem rlink_index_zero : RLIndexZero := by
  rintro v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  exact (runM_pure_ok' h).1

theorem rlink_index_add : RLIndexAdd := by
  rintro a b v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [natOf] at h
  simp only [pure_bind] at h
  exact ⟨_, (runM_pure_ok' h).1, by simp [rbAdd]⟩

theorem rlink_array_foldl : RLArrayFoldl := by
  intro ap p s s' f init a q i j v hq h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨xs, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  rw [arrayOf_q hq] at h1; cases h1
  dsimp only [natOf] at h2; simp only [pure_bind] at h2
  rw [rbArrayFoldl, rbArrayRange_eq, rbReduce_eq]
  simpa using h2

theorem rlink_array_all : RLArrayAll := by
  intro ap p s s' a f q i j v hq h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨xs, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  rw [arrayOf_q hq] at h1; cases h1
  dsimp only [natOf] at h2; simp only [pure_bind] at h2
  obtain ⟨bs, s3, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
  obtain ⟨rfl, rfl⟩ := runM_pure_ok' h4
  obtain ⟨s'', h5⟩ := jAll_prefix ap f p _ s bs _ h3
  refine ⟨s'', ?_⟩
  rw [rbArrayAll, rbArrayRange_eq, rbAll_eq]
  exact runM_bind_ok _ _ _ _ _ _ h5

end Correctness.EndToEnd
