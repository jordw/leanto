/-!
# Ruby: the boundary conversions round-trip

Inside generated Ruby a `List` is a chain of the runtime's `Cons` cells (`nil` is
the empty list) and an `Option` is `Rt::NONE` or an `Rt::Some`; at the API
boundary (an exported function's arguments and result, Leanto/Backend/Ruby.lean,
`convE`) host code sees a frozen `Array` and `nil`-or-the-value. The wrapper
converts arguments in (`list_in`, `opt_in`, `boxed_in`) and results out
(`list_out`, `opt_out`, `boxed_out`), each element by the conversion of its type
(the block). This file proves the two directions inverse: a host value converted
in and back out is itself, and a mirrored value converted out and back in is
itself, whenever the element conversions are inverse.

Values are modelled by kind: a host `Array` and a chain of cells by `List` (their
elements in order), a host value that is `nil` or not by `Option`, an `Rt::Some`
by `some`, `Rt::NONE` by `none`, and a block by the function it computes.
-/

namespace Correctness.Runtime.RubyBoundary

-- model: `Cons.new(h, t)` is a cell holding `h` and `t` (runtime.rb, `Cons`); `while l`
-- runs while `l` is a cell, as only `nil` and `false` are falsy (Ruby docs,
-- doc/syntax/control_expressions.rdoc); `out << x` appends to the array `out`
-- (Array#<<); `xs.map(&f)` is the array of `f`'s values on the elements, in order
-- (Array#map); `yield(x)` runs the block given on `x` (doc/syntax/methods.rdoc); a
-- conversion given no block is the identity (`block_given?` is false: the element
-- needs no conversion).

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
/-- The loop of `list_of_array` from index `i - 1` down to 0, consing onto `l`. -/
-- model: `xs[i]` for `0 <= i < xs.length` is the element at `i` (Array#[]); the loop
-- reads no other index.
def listOfArrayLoop {α β : Type} (f : α → β) (xs : List α) : Nat → List β → List β
  | 0, l => l
  | i + 1, l => listOfArrayLoop f xs i (match xs[i]? with
      | some x => f x :: l
      | none => l)

/-- `list_of_array`: the loop from the last index. -/
def listOfArray {α β : Type} (f : α → β) (xs : List α) : List β := listOfArrayLoop f xs xs.length []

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
def arrayOfListLoop {α β : Type} (f : α → β) : List β → List α → List β
  | out, [] => out
  | out, x :: l => arrayOfListLoop f (out ++ [f x]) l

def arrayOfList {α β : Type} (f : α → β) (l : List α) : List β := arrayOfListLoop f [] l

/- source: runtime/rb/lib/leanto/runtime.rb
    def list_in(xs, &) = list_of_array(xs, &)
-/
def listIn {α β : Type} (f : α → β) (xs : List α) : List β := listOfArray f xs

/- source: runtime/rb/lib/leanto/runtime.rb
    def list_out(xs, &) = xs.is_a?(Array) ? (block_given? ? xs.map(&) : xs) : array_of_list(xs, &)
-/
/-- `list_out` of a chain (the mirrored form of a `List`). -/
def listOut {α β : Type} (g : α → β) (l : List α) : List β := arrayOfList g l

/- source: runtime/rb/lib/leanto/runtime.rb
    def opt_in(v) = v.nil? ? NONE : Some.new(block_given? ? yield(v) : v)
-/
-- model: `v.nil?` is true iff `v` is `nil` (Object#nil?); `o.equal?(NONE)` is true iff
-- `o` is the one `NONE` object (BasicObject#equal?: identity), and `o.value` is the
-- member of a `Some` (Data). The value of a non-nullable option is never `nil`
-- (`opt_in`/`opt_out` are used only there; `boxed_in`/`boxed_out` otherwise:
-- Leanto/Backend/Ruby.lean, `convE`), which the model's types state.
def optIn {α β : Type} (f : α → β) : Option α → Option β
  | none => none
  | some v => some (f v)

/- source: runtime/rb/lib/leanto/runtime.rb
    def opt_out(o) = o.equal?(NONE) ? nil : (block_given? ? yield(o.value) : o.value)
-/
def optOut {α β : Type} (g : α → β) : Option α → Option β
  | none => none
  | some v => some (g v)

/- source: runtime/rb/lib/leanto/runtime.rb
    def boxed_in(v) = v.nil? ? NONE : (block_given? ? Some.new(yield(v.value)) : v)
-/
/-- `boxed_in`: host code's `nil` or a `Some` box (whose member may be `nil`) to the
mirrored option. A box is modelled as `some`: with no block, `v` is that box itself. -/
def boxedIn {α β : Type} (f : α → β) : Option α → Option β
  | none => none
  | some v => some (f v)

/- source: runtime/rb/lib/leanto/runtime.rb
    def boxed_out(o) = o.equal?(NONE) ? nil : (block_given? ? Some.new(yield(o.value)) : o)
-/
def boxedOut {α β : Type} (g : α → β) : Option α → Option β
  | none => none
  | some v => some (g v)

/-! ## What they compute -/

theorem listOfArrayLoop_eq {α β : Type} (f : α → β) (xs : List α) :
    ∀ (i : Nat) (l : List β), i ≤ xs.length →
      listOfArrayLoop f xs i l = (xs.take i).map f ++ l
  | 0, l, _ => by simp [listOfArrayLoop]
  | i + 1, l, hi => by
    rw [listOfArrayLoop, listOfArrayLoop_eq f xs i _ (by omega)]
    have hlt : i < xs.length := by omega
    rw [List.getElem?_eq_getElem hlt]
    simp only
    rw [List.take_add_one, List.map_append, List.getElem?_eq_getElem hlt]
    simp

theorem listOfArray_eq {α β : Type} (f : α → β) (xs : List α) : listOfArray f xs = xs.map f := by
  rw [listOfArray, listOfArrayLoop_eq f _ _ _ (Nat.le_refl _), List.take_length, List.append_nil]

theorem arrayOfListLoop_eq {α β : Type} (f : α → β) :
    ∀ (out : List β) (l : List α), arrayOfListLoop f out l = out ++ l.map f
  | _, [] => by simp [arrayOfListLoop]
  | out, x :: l => by simp [arrayOfListLoop, arrayOfListLoop_eq f (out ++ [f x]) l]

theorem arrayOfList_eq {α β : Type} (f : α → β) (l : List α) : arrayOfList f l = l.map f := by
  simp [arrayOfList, arrayOfListLoop_eq]

/-! ## The round trips -/

/-- **A host array converted in and back out is itself** (elements by inverse conversions). -/
theorem list_out_in {α β : Type} (f : α → β) (g : β → α) (hgf : ∀ x, g (f x) = x) (xs : List α) :
    listOut g (listIn f xs) = xs := by
  simp [listOut, listIn, arrayOfList_eq, listOfArray_eq, Function.comp_def, hgf]

/-- **A chain converted out and back in is itself.** -/
theorem list_in_out {α β : Type} (f : α → β) (g : β → α) (hfg : ∀ y, f (g y) = y) (l : List β) :
    listIn f (listOut g l) = l := by
  simp [listOut, listIn, arrayOfList_eq, listOfArray_eq, Function.comp_def, hfg]

/-- **A host option (`nil` or a value) converted in and back out is itself.** -/
theorem opt_out_in {α β : Type} (f : α → β) (g : β → α) (hgf : ∀ x, g (f x) = x) (v : Option α) :
    optOut g (optIn f v) = v := by
  cases v <;> simp [optIn, optOut, hgf]

/-- **A mirrored option converted out and back in is itself.** -/
theorem opt_in_out {α β : Type} (f : α → β) (g : β → α) (hfg : ∀ y, f (g y) = y) (o : Option β) :
    optIn f (optOut g o) = o := by
  cases o <;> simp [optIn, optOut, hfg]

/-- **A boxed host option converted in and back out is itself.** -/
theorem boxed_out_in {α β : Type} (f : α → β) (g : β → α) (hgf : ∀ x, g (f x) = x) (v : Option α) :
    boxedOut g (boxedIn f v) = v := by
  cases v <;> simp [boxedIn, boxedOut, hgf]

/-- **A mirrored option of a nullable value converted out and back in is itself.** -/
theorem boxed_in_out {α β : Type} (f : α → β) (g : β → α) (hfg : ∀ y, f (g y) = y) (o : Option β) :
    boxedIn f (boxedOut g o) = o := by
  cases o <;> simp [boxedIn, boxedOut, hfg]

end Correctness.Runtime.RubyBoundary
