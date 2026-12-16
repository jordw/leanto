import Correctness.Runtime.Ruby
import Correctness.Target.TS.IRInv
import Leanto.EndToEnd.RubyPrims

/-!
# Ruby primitives: what the generated Ruby calls returns what `evalPrim` returns (link 4)

The Ruby semantics (Correctness/Target/Ruby/Sem.lean) evaluates a primitive as
the IR evaluator does, `evalPrim`; the generated Ruby spells it with a Ruby
operator, a core method or a runtime function (`Leanto/Backend/Ruby.lean`,
`bPrim`). `RubyLink op` states, for one primitive, that the two agree: whenever
`evalPrim` returns a value `v`, what the Ruby spelling computes on the Ruby
values the arguments are denotes `v`.

Ruby's values mirror the IR's (Correctness/Target/Ruby/Sem.lean): a `Nat` or an
`Int` is an `Integer` (arbitrary precision: modelled as `Int`), a `String` a
UTF-8 `String` (its characters, Lean's `String`), a `Char` a one-character
`String`, a pair a two-element `Array`, an `Except` the runtime's `Ok`/`Err`, an
`Option` the runtime's `NONE` or a `Some`, an `Array` an `Array` and a `List` a
chain of the runtime's `Cons` cells ending in `nil` (`RSeq`: a runtime function's
sequence argument is either).

What each primitive's spelling calls:
* `nat_add`, `nat_mul`, `int_add`, `int_sub`, `int_mul`: `Integer#+`, `#*`, `#-`;
  `nat_eq`, `int_eq`, `nat_lt`, `nat_le`, `int_lt`, `int_le`: `==`, `<`, `<=`;
  `int_of_nat`: nothing; `int_neg`: unary `-`; `int_nat_abs`: `Integer#abs`;
  `nat_max`, `nat_min`: `[a, b].max`, `.min`;
* `nat_sub`, `nat_div`, `nat_mod`, `int_div`, `int_mod`, `int_to_nat`: the
  runtime's `Rt.nat_sub` … `Rt.int_to_nat` (Correctness/Runtime/Ruby.lean);
* `bool_not`, `bool_and`, `bool_or`: `!`, `&&`, `||`; `string_append`,
  `string_eq`: `String#+`, `String#==`; `nat_repr`, `int_repr`: `Integer#to_s`;
  `string_length`: `String#length`; `char_to_nat`: `String#ord`; `char_eq`: `==`;
* `prod_mk`/`fst`/`snd`: `[a, b]`, `p[0]`, `p[1]`; `except_ok`/`error`:
  `Rt::Ok.new(x)`, `Rt::Err.new(e)`; `option_none`, `option_some`,
  `option_is_some`, `option_is_none`, `option_get_d`: `Rt::NONE`,
  `Rt::Some.new(x)`, `!o.equal?(Rt::NONE)`, `o.equal?(Rt::NONE)`,
  `o.equal?(Rt::NONE) ? d : o.value` (or `Rt.option_get_d`, the same);
* `list_nil`: `nil`; `list_cons`: `Rt.cons` (and, for a chain of them, `Rt.list`
  and `Rt.list_to`: `rbList_eq`, `rbListTo_eq`); `list_length`, `list_is_empty`,
  `list_reverse`, `list_append`, `list_map`, `list_foldl`, `array_get_d`: the
  runtime's functions of those names (quoted below; `list_map` and `list_foldl`
  run their block, the function value, by the evaluator's `apply`).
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

/-- The link of each primitive (`False` for one not linked). -/
def RubyLink : Prim → Prop
  | .nat_add => RNatBin .nat_add rbAdd
  | .nat_sub => RNatBin .nat_sub rb_nat_sub
  | .nat_mul => RNatBin .nat_mul rbMul
  | .nat_div => RNatBin .nat_div rb_nat_div
  | .nat_mod => RNatBin .nat_mod rb_nat_mod
  | .nat_eq => RNatRel .nat_eq rbEq
  | .nat_lt => RNatRel .nat_lt rbLt
  | .nat_le => RNatRel .nat_le rbLe
  | .int_add => RIntBin .int_add rbAdd
  | .int_sub => RIntBin .int_sub rbSub
  | .int_mul => RIntBin .int_mul rbMul
  | .int_div => RIntBin .int_div rb_int_div
  | .int_mod => RIntBin .int_mod rb_int_mod
  | .int_eq => RIntRel .int_eq rbEq
  | .int_lt => RIntRel .int_lt rbLt
  | .int_le => RIntRel .int_le rbLe
  | .int_of_nat => ∀ (a : Nat) (v : Val), RRan .int_of_nat [.nat a] v → v = .int (a : Int)
  | .int_to_nat => ∀ (a : Val) (x : Int) (v : Val), IntV a x → RRan .int_to_nat [a] v →
      ∃ n : Nat, v = .nat n ∧ (n : Int) = rbIntToNat x
  | .int_nat_abs => ∀ (a : Val) (x : Int) (v : Val), IntV a x → RRan .int_nat_abs [a] v →
      ∃ n : Nat, v = .nat n ∧ (n : Int) = rbAbs x
  | .int_neg => ∀ (a : Val) (x : Int) (v : Val), IntV a x → RRan .int_neg [a] v → v = .int (rbNeg x)
  | .nat_max => RNatBin .nat_max rbMax
  | .nat_min => RNatBin .nat_min rbMin
  | .bool_not => ∀ (a : Bool) v, RRan .bool_not [.bool a] v → v = .bool (rbNot a)
  | .bool_and => ∀ (a b : Bool) v, RRan .bool_and [.bool a, .bool b] v → v = .bool (rbAnd a b)
  | .bool_or => ∀ (a b : Bool) v, RRan .bool_or [.bool a, .bool b] v → v = .bool (rbOr a b)
  | .string_append => ∀ (a b : String) v, RRan .string_append [.str a, .str b] v →
      v = .str (rbConcat a b)
  | .string_eq => ∀ (a b : String) v, RRan .string_eq [.str a, .str b] v → v = .bool (rbStrEq a b)
  | .nat_repr => ∀ (a : Nat) v, RRan .nat_repr [.nat a] v → v = .str (rbToS a)
  | .int_repr => ∀ (a : Val) (x : Int) v, IntV a x → RRan .int_repr [a] v → v = .str (rbToS x)
  | .prod_mk => ∀ a b v, RRan .prod_mk [a, b] v → v = rbPair a b
  | .prod_fst => ∀ a v, RRan .prod_fst [a] v → rbAt0 a = some v
  | .prod_snd => ∀ a v, RRan .prod_snd [a] v → rbAt1 a = some v
  | .except_ok => ∀ a v, RRan .except_ok [a] v → v = rbOk a
  | .except_error => ∀ a v, RRan .except_error [a] v → v = rbErr a
  | .option_none => ∀ v, RRan .option_none [] v → v = .opt rbNone
  | .option_some => ∀ a v, RRan .option_some [a] v → v = .opt (rbSome a)
  | .option_is_some => ∀ o v, RRan .option_is_some [.opt o] v → v = .bool (!rbIsNone o)
  | .option_is_none => ∀ o v, RRan .option_is_none [.opt o] v → v = .bool (rbIsNone o)
  | .option_get_d => ∀ o d v, RRan .option_get_d [.opt o, d] v → v = rbOptionGetD o d
  | .list_nil => ∀ v, RRan .list_nil [] v → v = .list []
  | .list_cons => ∀ (h t : Val) (s : RSeq) (v : Val), rseqOf t = some s → RRan .list_cons [h, t] v →
      v = (rbCons h s).val
  | .list_length => ∀ (a : Val) (s : RSeq) v, rseqOf a = some s → RRan .list_length [a] v →
      v = .nat (rbListLength s)
  | .list_is_empty => ∀ (a : Val) (s : RSeq) v, rseqOf a = some s → RRan .list_is_empty [a] v →
      v = .bool (rbListIsEmpty s)
  | .list_reverse => ∀ (a : Val) (s : RSeq) v, rseqOf a = some s → RRan .list_reverse [a] v →
      v = (rbListReverse s).val
  | .list_append => ∀ (a b : Val) (s t : RSeq) v, rseqOf a = some s → rseqOf b = some t →
      RRan .list_append [a, b] v → v = (rbListAppend s t).val
  | .list_foldl => ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (f init a : Val)
      (q : RSeq) (v : Val), rseqOf a = some q → runM (evalPrim ap .list_foldl [f, init, a]) p s = .ok (v, s') →
      runM (rbListFoldl ap f init q) p s = .ok (v, s')
  | .list_map => ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (f a : Val)
      (q : RSeq) (v : Val), rseqOf a = some q → runM (evalPrim ap .list_map [f, a]) p s = .ok (v, s') →
      runM (do return (← rbListMap ap f q).val) p s = .ok (v, s')
  | .string_length => ∀ (t : String) v, RRan .string_length [.str t] v →
      ∃ n : Nat, v = .nat n ∧ (n : Int) = rbLength t
  | .char_to_nat => ∀ (c : Char) v, RRan .char_to_nat [.char c] v →
      ∃ n : Nat, v = .nat n ∧ (n : Int) = rbOrd c
  | .char_eq => ∀ (a b : Char) v, RRan .char_eq [.char a, .char b] v → v = .bool (rbCharEq a b)
  | .array_get_d => ∀ (a : Val) (q : RSeq) (i : Nat) d v, rseqOf a = some q →
      RRan .array_get_d [a, .nat i, d] v → v = rbArrayGetD q i d
  | _ => False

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

/-! ## The table, entry by entry -/

theorem rlink_nat_bin {op : Prim} {rt : Int → Int → Int} {f : Nat → Nat → Nat}
    (harm : ∀ {ap p s s' v} {a b : Val}, runM (evalPrimArms ap op [a, b]) p s = .ok (v, s') →
      ∃ x y, a = .nat x ∧ b = .nat y ∧ v = .nat (f x y) ∧ s' = s)
    (hspec : ∀ a b : Nat, rt a b = ((f a b : Nat) : Int)) : RNatBin op rt := by
  rintro a b v ⟨ap, p, s, s', h⟩
  obtain ⟨x, y, hx, hy, hv, -⟩ := harm (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; cases hy
  exact ⟨_, hv, (hspec a b).symm⟩

theorem rlink_int_bin {op : Prim} {rt : Int → Int → Int} {f : Int → Int → Int}
    (harm : ∀ {ap p s s' v} {a b : Val}, runM (evalPrimArms ap op [a, b]) p s = .ok (v, s') →
      ∃ x y, IntV a x ∧ IntV b y ∧ v = .int (f x y) ∧ s' = s)
    (hspec : ∀ a b : Int, rt a b = f a b) : RIntBin op rt := by
  rintro a b x y v hx hy ⟨ap, p, s, s', h⟩
  obtain ⟨x', y', hx', hy', hv, -⟩ := harm (evalPrim_ok _ _ _ _ _ _ _ h)
  rw [rintV_fun hx hx', rintV_fun hy hy', hspec, hv]

theorem rlink_nat_rel {op : Prim} {rt : Int → Int → Bool} {f : Nat → Nat → Bool}
    (harm : ∀ {ap p s s' v} {a b : Val}, runM (evalPrimArms ap op [a, b]) p s = .ok (v, s') →
      ∃ x y, a = .nat x ∧ b = .nat y ∧ v = .bool (f x y) ∧ s' = s)
    (hspec : ∀ a b : Nat, rt a b = f a b) : RNatRel op rt := by
  rintro a b v ⟨ap, p, s, s', h⟩
  obtain ⟨x, y, hx, hy, hv, -⟩ := harm (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; cases hy
  rw [hv, hspec]

theorem rlink_int_rel {op : Prim} {rt : Int → Int → Bool} {f : Int → Int → Bool}
    (harm : ∀ {ap p s s' v} {a b : Val}, runM (evalPrimArms ap op [a, b]) p s = .ok (v, s') →
      ∃ x y, IntV a x ∧ IntV b y ∧ v = .bool (f x y) ∧ s' = s)
    (hspec : ∀ a b : Int, rt a b = f a b) : RIntRel op rt := by
  rintro a b x y v hx hy ⟨ap, p, s, s', h⟩
  obtain ⟨x', y', hx', hy', hv, -⟩ := harm (evalPrim_ok _ _ _ _ _ _ _ h)
  rw [rintV_fun hx hx', rintV_fun hy hy', hspec, hv]

theorem rlink_nat_add : RubyLink .nat_add := rlink_nat_bin arms_nat_add (fun a b => by simp [rbAdd])
theorem rlink_nat_sub : RubyLink .nat_sub := rlink_nat_bin arms_nat_sub rb_nat_sub_eq
theorem rlink_nat_mul : RubyLink .nat_mul := rlink_nat_bin arms_nat_mul (fun a b => by simp [rbMul])
theorem rlink_nat_div : RubyLink .nat_div := rlink_nat_bin arms_nat_div rb_nat_div_eq
theorem rlink_nat_mod : RubyLink .nat_mod := rlink_nat_bin arms_nat_mod rb_nat_mod_eq
theorem rlink_nat_eq : RubyLink .nat_eq := rlink_nat_rel arms_nat_eq (fun a b => by simp [rbEq]; omega)
theorem rlink_nat_lt : RubyLink .nat_lt := rlink_nat_rel arms_nat_lt (fun a b => by simp [rbLt])
theorem rlink_nat_le : RubyLink .nat_le := rlink_nat_rel arms_nat_le (fun a b => by simp [rbLe])
theorem rlink_int_add : RubyLink .int_add := rlink_int_bin arms_int_add (fun _ _ => rfl)
theorem rlink_int_sub : RubyLink .int_sub := rlink_int_bin arms_int_sub (fun _ _ => rfl)
theorem rlink_int_mul : RubyLink .int_mul := rlink_int_bin arms_int_mul (fun _ _ => rfl)
theorem rlink_int_div : RubyLink .int_div := rlink_int_bin arms_int_div rb_int_div_eq
theorem rlink_int_mod : RubyLink .int_mod := rlink_int_bin arms_int_mod rb_int_mod_eq
theorem rlink_int_eq : RubyLink .int_eq := rlink_int_rel arms_int_eq (fun _ _ => rfl)
theorem rlink_int_lt : RubyLink .int_lt := rlink_int_rel arms_int_lt (fun _ _ => rfl)
theorem rlink_int_le : RubyLink .int_le := rlink_int_rel arms_int_le (fun _ _ => rfl)

theorem rlink_int_of_nat : RubyLink .int_of_nat := by
  rintro a v ⟨ap, p, s, s', h⟩
  obtain ⟨x, hx, hv, -⟩ := arms_int_of_nat (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; exact hv

theorem rlink_int_to_nat : RubyLink .int_to_nat := by
  rintro a x v hx ⟨ap, p, s, s', h⟩
  obtain ⟨y, hy, hv, -⟩ := arms_int_to_nat (evalPrim_ok _ _ _ _ _ _ _ h)
  rw [rintV_fun hx hy]
  exact ⟨_, hv, by unfold rbIntToNat; split <;> omega⟩

theorem rlink_int_nat_abs : RubyLink .int_nat_abs := by
  rintro a x v hx ⟨ap, p, s, s', h⟩
  obtain ⟨y, hy, hv, -⟩ := arms_int_nat_abs (evalPrim_ok _ _ _ _ _ _ _ h)
  rw [rintV_fun hx hy]
  exact ⟨_, hv, by unfold rbAbs; split <;> omega⟩

theorem rlink_int_neg : RubyLink .int_neg := by
  rintro a x v hx ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨y, s1, hy, rfl, -⟩ := un_arm h
  obtain ⟨hy, -⟩ := intOf_ok hy
  rw [rintV_fun hx hy]; rfl

theorem rlink_nat_max : RubyLink .nat_max := by
  rintro a b v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [natOf] at h
  simp only [pure_bind] at h
  exact ⟨_, (runM_pure_ok' h).1, by simp only [rbMax, Nat.max_def]; split <;> omega⟩

theorem rlink_nat_min : RubyLink .nat_min := by
  rintro a b v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [natOf] at h
  simp only [pure_bind] at h
  exact ⟨_, (runM_pure_ok' h).1, by simp only [rbMin, Nat.min_def]; split <;> omega⟩

theorem rlink_bool_not : RubyLink .bool_not := by
  rintro a v ⟨ap, p, s, s', h⟩
  obtain ⟨x, hx, hv, -⟩ := arms_bool_not (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx
  exact hv

theorem rlink_bool_and : RubyLink .bool_and := by
  rintro a b v ⟨ap, p, s, s', h⟩
  have := rb_arms_bool_bin (f := fun x y => x && y) (fun {_ _} => by unfold evalPrimArms; rfl)
    (evalPrim_ok _ _ _ _ _ _ _ h)
  rw [this]; cases a <;> rfl

theorem rlink_bool_or : RubyLink .bool_or := by
  rintro a b v ⟨ap, p, s, s', h⟩
  have := rb_arms_bool_bin (f := fun x y => x || y) (fun {_ _} => by unfold evalPrimArms; rfl)
    (evalPrim_ok _ _ _ _ _ _ _ h)
  rw [this]; cases a <;> rfl

theorem rlink_string_append : RubyLink .string_append := by
  rintro a b v ⟨ap, p, s, s', h⟩
  obtain ⟨x, y, hx, hy, hv, -⟩ := arms_string_append (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; cases hy
  exact hv

theorem rlink_string_eq : RubyLink .string_eq := by
  rintro a b v ⟨ap, p, s, s', h⟩
  obtain ⟨x, y, hx, hy, hv, -⟩ := arms_string_eq (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; cases hy
  exact hv

theorem rlink_nat_repr : RubyLink .nat_repr := by
  rintro a v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [natOf] at h
  simp only [pure_bind] at h
  rw [(runM_pure_ok' h).1]; rfl

theorem rlink_int_repr : RubyLink .int_repr := by
  rintro a x v hx ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨y, s1, hy, rfl, -⟩ := un_arm h
  obtain ⟨hy, -⟩ := intOf_ok hy
  rw [rintV_fun hx hy]; rfl

theorem rlink_prod_mk : RubyLink .prod_mk := by
  rintro a b v ⟨ap, p, s, s', h⟩
  exact (arms_prod_mk (evalPrim_ok _ _ _ _ _ _ _ h)).1

theorem rlink_prod_fst : RubyLink .prod_fst := by
  rintro a v ⟨ap, p, s, s', h⟩
  obtain ⟨x, y, rfl, rfl, -⟩ := arms_prod_fst (evalPrim_ok _ _ _ _ _ _ _ h)
  rfl

theorem rlink_prod_snd : RubyLink .prod_snd := by
  rintro a v ⟨ap, p, s, s', h⟩
  obtain ⟨x, y, rfl, rfl, -⟩ := arms_prod_snd (evalPrim_ok _ _ _ _ _ _ _ h)
  rfl

theorem rlink_except_ok : RubyLink .except_ok := by
  rintro a v ⟨ap, p, s, s', h⟩
  exact (arms_except_ok (evalPrim_ok _ _ _ _ _ _ _ h)).1

theorem rlink_except_error : RubyLink .except_error := by
  rintro a v ⟨ap, p, s, s', h⟩
  exact (arms_except_error (evalPrim_ok _ _ _ _ _ _ _ h)).1

theorem rlink_option_none : RubyLink .option_none := by
  rintro v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  exact (runM_pure_ok' h).1

theorem rlink_option_some : RubyLink .option_some := by
  rintro a v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  exact (runM_pure_ok' h).1

theorem rlink_option_is_some : RubyLink .option_is_some := by
  rintro o v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [optOf] at h
  rw [(runM_pure_ok' h).1]
  cases o <;> rfl

theorem rlink_option_is_none : RubyLink .option_is_none := by
  rintro o v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [optOf] at h
  exact (runM_pure_ok' h).1

theorem rlink_option_get_d : RubyLink .option_get_d := by
  rintro o d v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [optOf] at h
  rw [(runM_pure_ok' h).1]
  cases o <;> rfl

theorem rlink_list_nil : RubyLink .list_nil := by
  rintro v ⟨ap, p, s, s', h⟩
  exact (arms_list_nil (evalPrim_ok _ _ _ _ _ _ _ h)).1

theorem rlink_list_cons : RubyLink .list_cons := by
  rintro hd t q v hq ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  obtain ⟨-, hs⟩ := rseqOf_some hq
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨xs, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  rw [hs] at h1; cases h1
  rw [(runM_pure_ok' h2).1]
  cases q <;> simp [seqVal, rbCons, RSeq.val, RSeq.isArray]

theorem rlink_list_length : RubyLink .list_length := by
  rintro a q v hq ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  obtain ⟨-, hs⟩ := rseqOf_some hq
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨xs, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  rw [hs] at h1; cases h1
  rw [(runM_pure_ok' h2).1]
  cases q <;> simp [rbListLength, rbLenLoop_eq]

theorem rlink_list_is_empty : RubyLink .list_is_empty := by
  rintro a q v hq ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  obtain ⟨-, hs⟩ := rseqOf_some hq
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨xs, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  rw [hs] at h1; cases h1
  rw [(runM_pure_ok' h2).1]
  cases q <;> simp [rbListIsEmpty]

theorem rlink_list_reverse : RubyLink .list_reverse := by
  rintro a q v hq ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  obtain ⟨-, hs⟩ := rseqOf_some hq
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨xs, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  rw [hs] at h1; cases h1
  rw [(runM_pure_ok' h2).1]
  cases q <;> simp [rbListReverse, rbRevLoop_eq, seqVal, RSeq.val, RSeq.isArray]

theorem rbListAppend_val (q r : RSeq) : (rbListAppend q r).val =
    seqVal (q.isArray && r.isArray)
      ((match q with | .arr xs => xs | .chain xs => xs) ++ (match r with | .arr xs => xs | .chain xs => xs)) := by
  cases q with
  | arr xs => cases r <;> simp [rbListAppend, rbArrayToListAux, rbSeqA_eq, rbOnto_eq, seqVal, RSeq.val, RSeq.isArray]
  | chain xs =>
    cases xs with
    | nil => cases r <;> simp [rbListAppend, seqVal, RSeq.val, RSeq.isArray]
    | cons x xs => cases r <;> simp [rbListAppend, rbArrayToListAux, rbSeqA_eq, rbOnto_eq, seqVal, RSeq.val, RSeq.isArray]

theorem rlink_list_append : RubyLink .list_append := by
  rintro a b q r v hq hr ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  obtain ⟨-, hs⟩ := rseqOf_some hq
  obtain ⟨-, ht⟩ := rseqOf_some hr
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨xs, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  rw [hs] at h1; cases h1
  obtain ⟨⟨ys, arr2⟩, s2, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
  rw [ht] at h3; cases h3
  rw [(runM_pure_ok' h4).1, rbListAppend_val]
  cases q <;> cases r <;> rfl

theorem rbFoldl_eq (ap : Val → List Val → EvalM Val) (f : Val) :
    ∀ (acc : Val) (xs : List Val), rbFoldl ap f acc xs = xs.foldlM (fun acc x => ap f [acc, x]) acc
  | _, [] => rfl
  | acc, x :: xs => by
    simp only [rbFoldl, rbYield, List.foldlM_cons]
    congr 1; funext a; exact rbFoldl_eq ap f a xs

theorem rbMapLoop_eq (ap : Val → List Val → EvalM Val) (f : Val) :
    ∀ (out xs : List Val), rbMapLoop ap f out xs = (do let ys ← xs.mapM (fun x => ap f [x]); pure (out ++ ys))
  | out, [] => by simp [rbMapLoop]
  | out, x :: xs => by
    simp only [rbMapLoop, rbYield, List.mapM_cons, bind_assoc, pure_bind]
    congr 1; funext y
    rw [rbMapLoop_eq ap f (out ++ [y]) xs]
    congr 1; funext ys
    simp

theorem rlink_list_foldl : RubyLink .list_foldl := by
  intro ap p s s' f init a q v hq h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  obtain ⟨-, hs⟩ := rseqOf_some hq
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨xs, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  rw [hs] at h1; cases h1
  cases q <;> simpa [rbListFoldl, rbFoldl_eq] using h2

theorem rlink_list_map : RubyLink .list_map := by
  intro ap p s s' f a q v hq h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  obtain ⟨-, hs⟩ := rseqOf_some hq
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨xs, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  rw [hs] at h1; cases h1
  cases q <;> simpa [rbListMap, rbMapLoop_eq, rbListOfArray, rbOnto_eq, seqVal, RSeq.val, RSeq.isArray] using h2

theorem rlink_string_length : RubyLink .string_length := by
  rintro t v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [strOf] at h
  simp only [pure_bind] at h
  exact ⟨_, (runM_pure_ok' h).1, rfl⟩

theorem rlink_char_to_nat : RubyLink .char_to_nat := by
  rintro c v ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [charOf] at h
  simp only [pure_bind] at h
  exact ⟨_, (runM_pure_ok' h).1, rfl⟩

theorem rlink_char_eq : RubyLink .char_eq := by
  rintro a b v ⟨ap, p, s, s', h⟩
  obtain ⟨x, y, hx, hy, hv, -⟩ := arms_char_eq (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; cases hy
  exact hv

theorem rbArrayGetD_eq (xs : List Val) (i : Nat) (d : Val) :
    rbArrayGetD (.arr xs) i d = (xs[i]?).getD d ∧ rbArrayGetD (.chain xs) i d = (xs[i]?).getD d := by
  unfold rbArrayGetD
  simp only [rbSeqA_eq]
  by_cases hi : i < xs.length
  · simp [hi]
  · simp [hi]

theorem rlink_array_get_d : RubyLink .array_get_d := by
  rintro a q i d v hq ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h
  cases a <;> simp [rseqOf] at hq <;> subst hq
  · dsimp only [arrayOf, natOf] at h
    simp only [pure_bind] at h
    rw [(runM_pure_ok' h).1, (rbArrayGetD_eq _ i d).2]
    simp
  · dsimp only [arrayOf, natOf] at h
    simp only [pure_bind] at h
    rw [(runM_pure_ok' h).1, (rbArrayGetD_eq _ i d).1]
    simp

/-- **Every primitive of the table is linked.** -/
theorem rubyLink_of_linked {op : Prim} (h : rubyLinked op = true) : RubyLink op := by
  cases op
  case nat_add => exact rlink_nat_add
  case nat_sub => exact rlink_nat_sub
  case nat_mul => exact rlink_nat_mul
  case nat_div => exact rlink_nat_div
  case nat_mod => exact rlink_nat_mod
  case nat_eq => exact rlink_nat_eq
  case nat_lt => exact rlink_nat_lt
  case nat_le => exact rlink_nat_le
  case int_add => exact rlink_int_add
  case int_sub => exact rlink_int_sub
  case int_mul => exact rlink_int_mul
  case int_div => exact rlink_int_div
  case int_mod => exact rlink_int_mod
  case int_eq => exact rlink_int_eq
  case int_lt => exact rlink_int_lt
  case int_le => exact rlink_int_le
  case int_of_nat => exact rlink_int_of_nat
  case int_to_nat => exact rlink_int_to_nat
  case int_nat_abs => exact rlink_int_nat_abs
  case int_neg => exact rlink_int_neg
  case nat_max => exact rlink_nat_max
  case nat_min => exact rlink_nat_min
  case bool_not => exact rlink_bool_not
  case bool_and => exact rlink_bool_and
  case bool_or => exact rlink_bool_or
  case string_append => exact rlink_string_append
  case string_eq => exact rlink_string_eq
  case nat_repr => exact rlink_nat_repr
  case int_repr => exact rlink_int_repr
  case prod_mk => exact rlink_prod_mk
  case prod_fst => exact rlink_prod_fst
  case prod_snd => exact rlink_prod_snd
  case except_ok => exact rlink_except_ok
  case except_error => exact rlink_except_error
  case option_none => exact rlink_option_none
  case option_some => exact rlink_option_some
  case option_is_some => exact rlink_option_is_some
  case option_is_none => exact rlink_option_is_none
  case option_get_d => exact rlink_option_get_d
  case list_nil => exact rlink_list_nil
  case list_cons => exact rlink_list_cons
  case list_length => exact rlink_list_length
  case list_is_empty => exact rlink_list_is_empty
  case list_reverse => exact rlink_list_reverse
  case list_append => exact rlink_list_append
  case list_foldl => exact rlink_list_foldl
  case list_map => exact rlink_list_map
  case string_length => exact rlink_string_length
  case char_to_nat => exact rlink_char_to_nat
  case char_eq => exact rlink_char_eq
  case array_get_d => exact rlink_array_get_d
  all_goals simp [rubyLinked, rubyLinkedPrims] at h

end Correctness.EndToEnd

/-- info: 'Correctness.EndToEnd.rubyLink_of_linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.EndToEnd.rubyLink_of_linked
