import Correctness.Runtime.Ruby
import Correctness.Target.TS.IRInv
import Leanto.EndToEnd.RubyPrims

/-!
# The models of Ruby and of its runtime that the primitive links rest on

Ruby's values and core methods (`-- model:` clauses) and the runtime functions the
generated Ruby calls (quoted from runtime/rb/lib/leanto/runtime.rb), for the links of
Correctness/EndToEnd/RubyPrims.lean (link 4) and the files of its families
(RubySeqs.lean, RubyStrings.lean, ...). What each primitive's spelling calls is listed
in RubyPrims.lean's header.
-/

namespace Correctness.EndToEnd

open Leanto.IR Leanto.IR.Eval Leanto.EndToEnd Correctness.Eval
open Correctness.Runtime.Ruby
open Lean (Name)

/-! ## The host and runtime models -/

-- model: `Integer#+`, `#-`, `#*` are exact (Integer is arbitrary precision: Ruby
-- docs, class Integer, "Integer#+", "Integer#-", "Integer#*").
def rbAdd (a b : Int) : Int := a + b
def rbSub (a b : Int) : Int := a - b
def rbMul (a b : Int) : Int := a * b

-- model: `Integer#==`, `#<`, `#<=` compare the numbers (Ruby docs, class Integer).
def rbEq (a b : Int) : Bool := decide (a = b)
def rbLt (a b : Int) : Bool := decide (a < b)
def rbLe (a b : Int) : Bool := decide (a ≤ b)

-- model: unary `Integer#-@` is the negation, `Integer#abs` the absolute value
-- (Ruby docs, class Integer, "-@", "abs").
def rbNeg (a : Int) : Int := -a
def rbAbs (a : Int) : Int := if a < 0 then -a else a

-- model: `[a, b].max` and `.min` are the largest and the smallest element by `<=>`,
-- which on Integers is the numerical order (Ruby docs, Array#max, Array#min).
def rbMax (a b : Int) : Int := max a b
def rbMin (a b : Int) : Int := min a b

-- model: `!x` is `true` iff `x` is `nil` or `false`; `a && b` is `b` when `a` is
-- truthy, else `a`; `a || b` is `a` when `a` is truthy, else `b` (Ruby docs,
-- doc/syntax/operators.rdoc and control_expressions.rdoc). On the booleans these
-- are negation, conjunction and disjunction.
def rbNot (a : Bool) : Bool := !a
def rbAnd (a b : Bool) : Bool := if a then b else a
def rbOr (a b : Bool) : Bool := if a then a else b

-- model: `String#+` is the concatenation and `String#==` is true iff both have the
-- same length and content (Ruby docs, String#+, String#==); generated code's strings
-- are UTF-8, so a string is its characters, Lean's `String`.
def rbConcat (a b : String) : String := a ++ b
def rbStrEq (a b : String) : Bool := decide (a = b)

-- model: `String#length` is the number of characters (code points, for UTF-8), and
-- `String#ord` the code point of the first character (Ruby docs, String#length,
-- String#ord). A `Char` is a string of its one character.
def rbLength (t : String) : Int := t.length

-- model: `==` on two one-character strings is true iff their characters are equal
-- (String#==: same length and content).
def rbCharEq (a b : Char) : Bool := decide (a = b)
def rbOrd (c : Char) : Int := c.toNat

-- model: `Integer#to_s` (base 10) is the decimal digits, after `-` for a negative
-- number (Ruby docs, Integer#to_s).
def rbToS (a : Int) : String := Int.repr a

-- model: `[a, b]` is the two-element array; `p[0]`, `p[1]` its elements (Ruby docs,
-- Array#[]); the runtime's `Ok`/`Err` are `Data.define(:value)`/`(:error)`, whose
-- `new` stores the member (Ruby docs, Data). They are the IR's pair and `Except`.
def rbPair (a b : Val) : Val := .prod a b
def rbAt0 : Val → Option Val
  | .prod a _ => some a
  | _ => none
def rbAt1 : Val → Option Val
  | .prod _ b => some b
  | _ => none
def rbOk (a : Val) : Val := .exc (.ok a)
def rbErr (e : Val) : Val := .exc (.error e)

-- model: `Rt::NONE` is one frozen object and every `Rt::Some.new(x)` is another
-- object holding `x` (runtime.rb, `NONE`, `Some = Data.define(:value)`), so
-- `o.equal?(Rt::NONE)` (identity: Ruby docs, BasicObject#equal?) is true iff `o` is
-- none; `o.value` is the value of a `Some`.
def rbNone : Option Val := none
def rbSome (a : Val) : Option Val := some a
def rbIsNone (o : Option Val) : Bool := o.isNone
def rbValue (o : Option Val) (d : Val) : Val := o.getD d

/-- A sequence a runtime function is given: an `Array` (its elements) or a chain of
`Cons` cells (the heads, in order; `nil` is the empty chain). -/
inductive RSeq where
  | arr (xs : List Val)
  | chain (xs : List Val)

/-- The IR value a sequence is. -/
def RSeq.val : RSeq → Val
  | .arr xs => .array xs.toArray
  | .chain xs => .list xs

-- model: `x.is_a?(Array)` is true for an `Array` and false for `nil` and a `Cons`
-- (Ruby docs, Object#is_a?); `Cons.new(h, t)` is a cell with `head` `h` and `tail`
-- `t` (runtime.rb, `Cons`); `while xs` runs while `xs` is not `nil` (a cell is
-- truthy); `out << x` appends `x` to the array `out` (Array#<<); `xs.length`,
-- `xs.reverse`, `xs + ys`, `xs.empty?` are the array's length, reversal,
-- concatenation and emptiness (Ruby docs, class Array).
def RSeq.isArray : RSeq → Bool
  | .arr _ => true
  | .chain _ => false

/- source: runtime/rb/lib/leanto/runtime.rb
    def cons(h, t) = t.is_a?(Array) ? [h, *t] : Cons.new(h, t)
-/
def rbCons (h : Val) : RSeq → RSeq
  | .arr t => .arr (h :: t)
  | .chain t => .chain (h :: t)

/- source: runtime/rb/lib/leanto/runtime.rb
    def list_of_array(xs)
      l = nil
      i = xs.length - 1
      if block_given?
        while i >= 0
          l = Cons.new(yield(xs[i]), l)
          i -= 1
        end
      else
        while i >= 0
          l = Cons.new(xs[i], l)
          i -= 1
        end
      end
      l
    end
-/
/-- `list_of_array` without a block: the loop from the last element, consing each onto
the chain built so far (`rbOnto`). -/
def rbOnto : List Val → List Val → List Val
  | [], l => l
  | x :: xs, l => x :: rbOnto xs l

theorem rbOnto_eq : ∀ (xs l : List Val), rbOnto xs l = xs ++ l
  | [], _ => rfl
  | x :: xs, l => by simp [rbOnto, rbOnto_eq xs l]

def rbListOfArray (xs : List Val) : List Val := rbOnto xs []

@[simp] theorem rbListOfArray_eq (xs : List Val) : rbListOfArray xs = xs := by
  simp [rbListOfArray, rbOnto_eq]

/- source: runtime/rb/lib/leanto/runtime.rb
    def list(*xs) = list_of_array(xs)
-/
def rbList (xs : List Val) : List Val := rbListOfArray xs

/- source: runtime/rb/lib/leanto/runtime.rb
    def list_to(*xs)
      t = xs.pop
      return xs.concat(t) if t.is_a?(Array)

      i = xs.length - 1
      while i >= 0
        t = Cons.new(xs[i], t)
        i -= 1
      end
      t
    end
-/
def rbListTo (xs : List Val) (t : List Val) : List Val := rbOnto xs t

/-- `Rt.list(a, b, c)` is the chain `a :: b :: c :: nil` (the printer's spelling of
nested `list_cons` ending in `list_nil`). -/
theorem rbList_eq (xs : List Val) : rbList xs = xs := by
  simp [rbList, rbListOfArray, rbOnto_eq]

/-- `Rt.list_to(a, b, t)` is the chain `a :: b :: t`. -/
theorem rbListTo_eq (xs t : List Val) : rbListTo xs t = xs ++ t := rbOnto_eq xs t

/- source: runtime/rb/lib/leanto/runtime.rb
    def array_of_list(l)
      out = []
      if block_given?
        while l
          out << yield(l.head)
          l = l.tail
        end
      else
        while l
          out << l.head
          l = l.tail
        end
      end
      out
    end
-/
/-- `array_of_list` without a block: the loop, from the array built so far. -/
def rbArrayOfListLoop : List Val → List Val → List Val
  | out, [] => out
  | out, x :: xs => rbArrayOfListLoop (out ++ [x]) xs

theorem rbArrayOfListLoop_eq : ∀ (out xs : List Val), rbArrayOfListLoop out xs = out ++ xs
  | _, [] => by simp [rbArrayOfListLoop]
  | out, x :: xs => by simp [rbArrayOfListLoop, rbArrayOfListLoop_eq (out ++ [x]) xs]

/- source: runtime/rb/lib/leanto/runtime.rb
    def seq_a(xs) = xs.is_a?(Array) ? xs : array_of_list(xs)
-/
def rbSeqA : RSeq → List Val
  | .arr xs => xs
  | .chain xs => rbArrayOfListLoop [] xs

theorem rbSeqA_eq (s : RSeq) : rbSeqA s = (match s with | .arr xs => xs | .chain xs => xs) := by
  cases s <;> simp [rbSeqA, rbArrayOfListLoop_eq]

/- source: runtime/rb/lib/leanto/runtime.rb
    def list_length(xs)
      return xs.length if xs.is_a?(Array)

      n = 0
      while xs
        n += 1
        xs = xs.tail
      end
      n
    end
-/
def rbLenLoop : Nat → List Val → Nat
  | n, [] => n
  | n, _ :: xs => rbLenLoop (n + 1) xs

def rbListLength : RSeq → Nat
  | .arr xs => xs.length
  | .chain xs => rbLenLoop 0 xs

theorem rbLenLoop_eq : ∀ (n : Nat) (xs : List Val), rbLenLoop n xs = n + xs.length
  | _, [] => by simp [rbLenLoop]
  | n, _ :: xs => by simp [rbLenLoop, rbLenLoop_eq (n + 1) xs]; omega

/- source: runtime/rb/lib/leanto/runtime.rb
    def list_is_empty(xs) = xs.is_a?(Array) ? xs.empty? : xs.nil?
-/
-- model: `x.nil?` is true iff `x` is `nil` (Ruby docs, Object#nil?): for a chain, iff
-- it has no cell. The printer writes `xs.nil?` alone where the check knows `xs` is a
-- list (`RubyCheck.kindE`): the chain case of this function.
def rbListIsEmpty : RSeq → Bool
  | .arr xs => xs.isEmpty
  | .chain xs => xs.isEmpty

/- source: runtime/rb/lib/leanto/runtime.rb
    def list_reverse(xs)
      return xs.reverse if xs.is_a?(Array)

      out = nil
      while xs
        out = Cons.new(xs.head, out)
        xs = xs.tail
      end
      out
    end
-/
def rbRevLoop : List Val → List Val → List Val
  | out, [] => out
  | out, x :: xs => rbRevLoop (x :: out) xs

def rbListReverse : RSeq → RSeq
  | .arr xs => .arr xs.reverse
  | .chain xs => .chain (rbRevLoop [] xs)

theorem rbRevLoop_eq : ∀ (out xs : List Val), rbRevLoop out xs = xs.reverse ++ out
  | _, [] => by simp [rbRevLoop]
  | out, x :: xs => by simp [rbRevLoop, rbRevLoop_eq (x :: out) xs]

/- source: runtime/rb/lib/leanto/runtime.rb
    def array_to_list_aux(xs, acc)
      return seq_a(xs) + acc if acc.is_a?(Array)

      a = seq_a(xs)
      i = a.length - 1
      while i >= 0
        acc = Cons.new(a[i], acc)
        i -= 1
      end
      acc
    end
-/
def rbArrayToListAux (xs : RSeq) : RSeq → RSeq
  | .arr acc => .arr (rbSeqA xs ++ acc)
  | .chain acc => .chain (rbOnto (rbSeqA xs) acc)

/- source: runtime/rb/lib/leanto/runtime.rb
    def list_append(xs, ys)
      return xs + ys if xs.is_a?(Array) && ys.is_a?(Array)

      ys = list_of_array(ys) if ys.is_a?(Array)
      return ys if xs.nil?

      array_to_list_aux(xs, ys)
    end
-/
def rbListAppend : RSeq → RSeq → RSeq
  | .arr xs, .arr ys => .arr (xs ++ ys)
  | xs, ys =>
    let ys : List Val := match ys with
      | .arr ys => rbListOfArray ys
      | .chain ys => ys
    match xs with
    | .chain [] => .chain ys
    | xs => rbArrayToListAux xs (.chain ys)

-- model: `yield(a, …)` in a runtime function runs the block it was given on those
-- arguments (Ruby docs, doc/syntax/methods.rdoc, "Block Argument"); the block is the
-- function value generated code passes (`{ |x| e }` or `&f`), so running it is the
-- Ruby semantics' application of the closure (Correctness/Target/Ruby/Sem.lean),
-- which is the `apply` the IR evaluator passes to `evalPrim`.
def rbYield (ap : Val → List Val → EvalM Val) (f : Val) (args : List Val) : EvalM Val := ap f args

/- source: runtime/rb/lib/leanto/runtime.rb
    def list_foldl(init, xs)
      acc = init
      if xs.is_a?(Array)
        xs.each { |x| acc = yield(acc, x) }
      else
        while xs
          acc = yield(acc, xs.head)
          xs = xs.tail
        end
      end
      acc
    end
-/
-- model: `xs.each { |x| … }` runs the block on each element in order (Array#each).
/-- Both loops of `list_foldl`, from the accumulator so far. -/
def rbFoldl (ap : Val → List Val → EvalM Val) (f : Val) : Val → List Val → EvalM Val
  | acc, [] => pure acc
  | acc, x :: xs => do
    let acc ← rbYield ap f [acc, x]
    rbFoldl ap f acc xs

def rbListFoldl (ap : Val → List Val → EvalM Val) (f init : Val) : RSeq → EvalM Val
  | .arr xs => rbFoldl ap f init xs
  | .chain xs => rbFoldl ap f init xs

/- source: runtime/rb/lib/leanto/runtime.rb
    def list_map(xs)
      return xs.map { |x| yield(x) } if xs.is_a?(Array)

      out = []
      while xs
        out << yield(xs.head)
        xs = xs.tail
      end
      list_of_array(out)
    end
-/
-- model: `xs.map { |x| … }` is the array of the block's values on the elements, in
-- order (Array#map).
def rbMapLoop (ap : Val → List Val → EvalM Val) (f : Val) : List Val → List Val → EvalM (List Val)
  | out, [] => pure out
  | out, x :: xs => do
    let y ← rbYield ap f [x]
    rbMapLoop ap f (out ++ [y]) xs

def rbListMap (ap : Val → List Val → EvalM Val) (f : Val) : RSeq → EvalM RSeq
  | .arr xs => do return .arr (← rbMapLoop ap f [] xs)
  | .chain xs => do return .chain (rbListOfArray (← rbMapLoop ap f [] xs))

/- source: runtime/rb/lib/leanto/runtime.rb
    def option_get_d(o, d) = o.equal?(NONE) ? d : o.value
-/
def rbOptionGetD (o : Option Val) (d : Val) : Val := if rbIsNone o then d else rbValue o d

/- source: runtime/rb/lib/leanto/runtime.rb
    def int_to_nat(a) = a.negative? ? 0 : a
-/
-- model: `Integer#negative?` is `self < 0` (Ruby docs).
def rbIntToNat (a : Int) : Int := if a < 0 then 0 else a

/- source: runtime/rb/lib/leanto/runtime.rb
    def array_get_d(xs, i, d) = (xs = seq_a(xs)) && i < xs.length ? xs[i] : d
-/
-- model: `xs[i]` is the element at index `i` for `0 <= i < xs.length` (Array#[]); an
-- `Array` is truthy, so `(xs = seq_a(xs)) && c` is `c`.
def rbArrayGetD (xs : RSeq) (i : Nat) (d : Val) : Val :=
  if i < (rbSeqA xs).length then ((rbSeqA xs)[i]?).getD d else d

/-! ## The links -/

/-- Arguments the IR accepts, the run that returned. -/
abbrev RRan (op : Prim) (args : List Val) (v : Val) : Prop :=
  ∃ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState),
    runM (evalPrim ap op args) p s = .ok (v, s')

def RNatBin (op : Prim) (rt : Int → Int → Int) : Prop :=
  ∀ (a b : Nat) (v : Val), RRan op [.nat a, .nat b] v → ∃ n : Nat, v = .nat n ∧ (n : Int) = rt a b

def RIntBin (op : Prim) (rt : Int → Int → Int) : Prop :=
  ∀ (a b : Val) (x y : Int) (v : Val), IntV a x → IntV b y → RRan op [a, b] v → v = .int (rt x y)

def RNatRel (op : Prim) (rt : Int → Int → Bool) : Prop :=
  ∀ (a b : Nat) (v : Val), RRan op [.nat a, .nat b] v → v = .bool (rt a b)

def RIntRel (op : Prim) (rt : Int → Int → Bool) : Prop :=
  ∀ (a b : Val) (x y : Int) (v : Val), IntV a x → IntV b y → RRan op [a, b] v → v = .bool (rt x y)

/-- The sequence an IR value is, for a runtime function. -/
def rseqOf : Val → Option RSeq
  | .list xs => some (.chain xs)
  | .array xs => some (.arr xs.toList)
  | _ => none

theorem rintV_fun {a : Val} {x y : Int} (hx : IntV a x) (hy : IntV a y) : x = y := by
  rcases hx with hx | ⟨n, hn, hxn⟩ <;> rcases hy with hy | ⟨m, hm, hym⟩
  · subst hx; cases hy; rfl
  · subst hx; cases hm
  · subst hn; cases hy
  · subst hn; cases hm; omega

theorem rseqOf_some {a : Val} {q : RSeq} (h : rseqOf a = some q) : q.val = a ∧
    (∀ {p : Program} {st : EvalState}, runM (seqOf a) p st =
      .ok ((match q with | .arr xs => xs | .chain xs => xs, q.isArray), st)) := by
  cases a <;> simp [rseqOf] at h <;> subst h <;>
    refine ⟨by simp [RSeq.val], fun {_ _} => rfl⟩

section
variable {ap : Val → List Val → EvalM Val} {p : Program} {s s' : EvalState} {v : Val}

theorem rb_arms_bool_bin {op : Prim} {f : Bool → Bool → Bool} {x y : Bool}
    (hbody : ∀ {a b : Val}, runM (evalPrimArms ap op [a, b]) p s =
      runM (do let x ← boolOf a; let y ← boolOf b; pure (Val.bool (f x y)) : EvalM Val) p s)
    (hr : runM (evalPrimArms ap op [.bool x, .bool y]) p s = .ok (v, s')) : v = .bool (f x y) := by
  rw [hbody] at hr
  obtain ⟨x', y', s1, s2, hx, hy, rfl, -⟩ := bin_arm hr
  obtain ⟨hx', rfl⟩ := boolOf_ok' hx
  obtain ⟨hy', rfl⟩ := boolOf_ok' hy
  cases hx'; cases hy'
  rfl

end

end Correctness.EndToEnd
