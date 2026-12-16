import Correctness.Runtime.Python
import Correctness.Runtime.PyCons
import Correctness.Target.TS.IRInv
import Leanto.EndToEnd.PyPrims

/-!
# Python primitives: the spelling returns what `evalPrim` returns (link 4)

The Python semantics (Correctness/Target/Py/Sem.lean) evaluates a primitive as
the IR evaluator does, `evalPrim`; the generated Python spells it as a host
operator or a call of the runtime (`Leanto/Backend/Python.lean`: `binOps`,
`primSp`, whose last case is `rt.<name>`). `PyLink op` states, for one
primitive, that its spellings agree with `evalPrim`: whenever `evalPrim`
returns `v` on arguments, the spelling, applied to the Python values that
represent those arguments, returns the Python value that represents `v`.

A `Nat` and an `Int` are represented by the Python `int` of the same value; a
`Bool` by `bool`; a `String` by the `str` of the same code points, a `Char` by
the `str` of its one code point; a pair by the 2-tuple of its components'
representations.

Each entry of `pyLinkedPrims` (Leanto/EndToEnd/PyPrims.lean) is proved here
(`pyLink_of_linked`, by cases on the table); any other primitive has no link
(`PyLink op = False`), and a function that evaluates one is not proved end to
end.

What each spelling is:
* `a + b`, `a - b`, `a * b`, `a == b`, `a < b`, `a <= b`, `-a`, `min(a, b)`,
  `max(a, b)` on ints: H1 of Correctness/Runtime/Python.lean (Python's `int` is
  arbitrary precision and these are Lean's `Int` operations), named below
  (`pyAdd` …) so that each link says which one it uses;
* `rt.nat_sub`, `rt.nat_div`, `rt.nat_mod`, `rt.nat_pow`, `rt.int_div`,
  `rt.int_mod`: the runtime's functions, transcribed and proved in
  Correctness/Runtime/Python.lean (`rt_nat_sub_eq` …); `a ** k` for a literal
  `k`: H7 there; `abs(a)`: H5 (`HostPyAbs`); `max(a, 0)`: H1;
* `not`, `and`, `or` on `bool`; `+` and `==` on `str`; `(a, b)`, `p[0]`, `p[1]`
  on tuples: the `-- model:` clauses below.

Fused spellings (`primSp`): `not (a == b)` is printed `a != b`, so `bool_not`'s
link also says that `!=` is the negation of `==` on the linked types; `-(-a)` is
printed `a`, so `int_neg`'s link also says the two negations cancel; and
`a <= x and x <= b` is printed `a <= x <= b`, which Python evaluates as the
`and` of the two comparisons with `x` evaluated once (Python reference,
"Comparisons"; `x` is an expression with no effects, so once and twice agree).
-/

namespace Correctness.EndToEnd.Py

open Leanto.IR Leanto.IR.Eval Leanto.EndToEnd Correctness.Eval Correctness.Runtime.Python
open Lean (Name)

/-! ## The host operations each spelling uses -/

-- model: H1 (Correctness/Runtime/Python.lean): `a + b`, `a - b`, `a * b` and `-a` on Python ints
-- are exact (Python reference, "Numeric Types": integers have unlimited precision).
def pyAdd (a b : Int) : Int := a + b
def pySub (a b : Int) : Int := a - b
def pyMul (a b : Int) : Int := a * b
def pyNeg (a : Int) : Int := -a

-- model: H1: `==`, `<`, `<=` on Python ints compare their values (Python reference, "Value
-- comparisons": numbers compare mathematically).
def pyEq (a b : Int) : Bool := decide (a = b)
def pyLt (a b : Int) : Bool := decide (a < b)
def pyLe (a b : Int) : Bool := decide (a ≤ b)

-- model: H1: the built-ins `min(a, b)` and `max(a, b)` on ints return the smaller and the
-- larger of the two (Python reference, "Built-in Functions", `min`, `max`).
def pyMin (a b : Int) : Int := min a b
def pyMax (a b : Int) : Int := max a b

-- model: H7 (Correctness/Runtime/Python.lean): `a ** k` with a nonnegative int exponent is the
-- exact power (Python reference, "The power operator").
def pyPow (a : Int) (k : Nat) : Int := a ^ k

-- model: `not a`, `a and b`, `a or b` on `bool` operands are Boolean negation, conjunction and
-- disjunction (Python reference, "Boolean operations"; on `bool` operands the result is the
-- `bool` the operator selects).
def pyNot (a : Bool) : Bool := !a

-- model: `a != b` on two ints, two strs (a `Char` is a `str`) is the negation of `a == b`
-- (Python reference, "Value comparisons": for these built-in types `!=` is the inverse of `==`).
def pyNeInt (a b : Int) : Bool := !decide (a = b)
def pyNeStr (a b : String) : Bool := !decide (a = b)
-- model: `a == b` and `a != b` on two bools are equality and its negation (Python reference,
-- "Value comparisons": `bool` is a subclass of `int`, `True` is 1 and `False` 0).
def pyBoolEq (a b : Bool) : Bool := decide (a = b)
def pyNeBool (a b : Bool) : Bool := !decide (a = b)
def pyAnd (a b : Bool) : Bool := a && b
def pyOr (a b : Bool) : Bool := a || b

-- model: a `str` is a sequence of code points (Python reference, "Text Sequence Type"); `a + b`
-- is the concatenation, and `a == b` holds when the two sequences are equal ("Value
-- comparisons": strings compare by code points). A Lean `String` is the sequence of its `Char`s,
-- each a code point, and a `Char` is the `str` of its one code point.
def pyStrCat (a b : String) : String := a ++ b
def pyStrEq (a b : String) : Bool := decide (a = b)
def pyCharEq (a b : Char) : Bool := decide (a.toString = b.toString)
-- model: `a < b` and `a <= b` on two strs of one code point each compare the code points
-- ("Value comparisons": strings compare lexicographically by the numeric values of their
-- characters), and `ord(c)` is the code point of the one-character str `c` (built-in `ord`).
def pyCharLt (a b : Char) : Bool := decide (a.val < b.val)
def pyCharLe (a b : Char) : Bool := decide (a.val ≤ b.val)
def pyOrd (c : Char) : Int := c.val.toNat

-- model: `(a, b)` is the 2-tuple of `a` and `b`, and `t[0]`, `t[1]` are its first and second
-- items (Python reference, "Parenthesized forms" and "Subscriptions").
def pyTuple (a b : Val) : Val × Val := (a, b)
def pyIdx0 (t : Val × Val) : Val := t.1
def pyIdx1 (t : Val × Val) : Val := t.2


/-! ## Options: `rt.Some(v)` or `None`

Inside generated code an IR option is `rt.Some(v)` or `None` at every type, nested options
included (runtime/py/leanto_rt/__init__.py, "Lists and options"). -/

/- source: runtime/py/leanto_rt/__init__.py
@dataclass(frozen=True, slots=True)
class Some[A]:
-/
-- model: `None` is the option with no value and `rt.Some(v)` the option of `v` (the runtime's
-- frozen dataclass, quoted above, whose one field `value` is `v`); `o is None` holds of `None`
-- only and `o is not None` is its negation (Python reference, "Identity comparisons": `None` is
-- one object, and a `Some` is never it); `o.value` of `Some(v)` is `v`.
def pyNoneOpt : Option Val := none
def pySomeOpt (v : Val) : Option Val := some v
def pyIsNone (o : Option Val) : Bool := o.isNone
def pyIsNotNone (o : Option Val) : Bool := !pyIsNone o

/- source: runtime/py/leanto_rt/__init__.py
def option_get_d[A](o: Some[A] | None, d: A) -> A:
    return d if o is None else o.value
-/
/-- `rt.option_get_d(o, d)`, and its inline spelling `d if o is None else o.value` (the same
expression, for `o` a variable). -/
def rt_option_get_d (o : Option Val) (d : Val) : Val :=
  if pyIsNone o then d else
  match o with
  | some v => v
  | none => d

/-! ## Lists and arrays: chains of cons cells and tuples

Inside generated code an IR list is a chain of the runtime's cons cells and an IR
array is a tuple (runtime/py/leanto_rt/__init__.py, "Lists and options"). A
sequence the runtime's dispatching functions receive (`Seq[A]`) is one or the
other: `PySeq`. -/

/-- A Python sequence of generated code: a tuple (an IR array) or a chain of cons
cells (an IR list), each by the items it holds, in order. -/
inductive PySeq where
  | tuple (xs : List Val)
  | chain (xs : List Val)

/-- The IR value a sequence stands for. -/
def PySeq.val : PySeq → Val
  | .tuple xs => .array xs.toArray
  | .chain xs => .list xs

/- source: runtime/py/leanto_rt/__init__.py
NIL: Final = Nil()
-/
/- source: runtime/py/leanto_rt/__init__.py
        def __init__(self, head, tail):
            self.head = head
            self.tail = tail
-/
-- model: `NIL` (the one `Nil()`) is the chain of no cells, and `Cons(h, t)` is the cell whose
-- `head` is `h` and whose `tail` is the chain `t` (the runtime's classes, quoted above; the
-- cells are never changed after they are made): a chain stands for the list of its heads.
def pyNil : List Val := []
def pyCons (h : Val) (t : List Val) : List Val := h :: t

-- model: `isinstance(xs, Cons)` on a chain holds when it has a first cell, `isinstance(xs, Nil)`
-- when it is `NIL`, and `xs.tail` of a cell is the chain after it (Python reference, built-in
-- `isinstance`, "Attribute references").
def pyIsCons : List Val → Bool
  | [] => false
  | _ :: _ => true
def pyIsNil (xs : List Val) : Bool := !pyIsCons xs

-- model: `len(t)` of a tuple is its number of items, and `isinstance(xs, tuple)` holds for a
-- tuple and not for a chain (Python reference, built-ins `len`, `isinstance`).
def pyLen (t : List Val) : Int := t.length

-- model: `(x, *t)` is the tuple of `x` then `t`'s items (Python reference, "Expression lists":
-- iterable unpacking), and `for x in reversed(t)` over a tuple visits its items from the last
-- to the first (built-in `reversed`).
def pyTupleCons (x : Val) (t : List Val) : List Val := x :: t
def pyReversed (t : List Val) : List Val := t.reverse

/- source: runtime/py/leanto_rt/__init__.py
def cons_length[A](xs: List[A]) -> int:
    n = 0
    while isinstance(xs, Cons):
        n += 1
        xs = xs.tail
    return n
-/
def rt_cons_length_loop : List Val → Int → Int
  | [], n => n
  | _ :: t, n => rt_cons_length_loop t (n + 1)
def rt_cons_length (xs : List Val) : Int := rt_cons_length_loop xs 0

/- source: runtime/py/leanto_rt/__init__.py
def _arr[A](xs: Seq[A]) -> tuple[A, ...] | None:
    return xs if isinstance(xs, tuple) else None
-/
/- source: runtime/py/leanto_rt/__init__.py
def list_length[A](xs: Seq[A]) -> int:
    t = _arr(xs)
    return len(t) if t is not None else cons_length(cast("List[A]", xs))
-/
def rt_list_length : PySeq → Int
  | .tuple t => pyLen t
  | .chain xs => rt_cons_length xs

/- source: runtime/py/leanto_rt/__init__.py
def list_is_empty[A](xs: Seq[A]) -> bool:
    return len(xs) == 0 if isinstance(xs, tuple) else isinstance(xs, Nil)
-/
def rt_list_is_empty : PySeq → Bool
  | .tuple t => pyEq (pyLen t) 0
  | .chain xs => pyIsNil xs

/- source: runtime/py/leanto_rt/__init__.py
def list_cons[A](x: A, xs: Seq[A]) -> Seq[A]:
    t = _arr(xs)
    return (x, *t) if t is not None else Cons(x, cast("List[A]", xs))
-/
def rt_list_cons (x : Val) : PySeq → PySeq
  | .tuple t => .tuple (pyTupleCons x t)
  | .chain xs => .chain (pyCons x xs)

/- source: runtime/py/leanto_rt/__init__.py
def list_of[A](xs: Iterable[A]) -> List[A]:
    """The list of the elements of `xs`, in order (a tuple, a list, a map's keys)."""
    out: List[A] = NIL
    for x in reversed(xs if isinstance(xs, (tuple, list)) else list(xs)):
        out = Cons(x, out)
    return out
-/
/-- `list_of` of a tuple (the spelling of a list literal of two or more items). -/
def rt_list_of (t : List Val) : List Val := (pyReversed t).foldl (fun out x => pyCons x out) pyNil

theorem rt_cons_length_loop_eq : ∀ (xs : List Val) (n : Int), rt_cons_length_loop xs n = n + xs.length
  | [], n => by simp [rt_cons_length_loop]
  | _ :: t, n => by
    simp only [rt_cons_length_loop, rt_cons_length_loop_eq t, List.length_cons]
    push_cast; omega

theorem rt_cons_length_eq (xs : List Val) : rt_cons_length xs = xs.length := by
  simp [rt_cons_length, rt_cons_length_loop_eq]

theorem rt_list_of_eq (t : List Val) : rt_list_of t = t := by
  unfold rt_list_of pyReversed pyNil pyCons
  rw [List.foldl_reverse]
  induction t with
  | nil => rfl
  | cons x t ih => simp [ih]

/-! ## Folds over a lambda

`rt.foldl(f, xs, init)` calls the closure from Python, once per element in order. -/

-- model: calling a function value, `f(a, b)`, runs it as the IR evaluator's `apply` does
-- (the Python semantics, Correctness/Target/Py/Sem.lean, evaluates a closure call so; a
-- lambda written in place is such a value).
def pyCall (ap : Val → List Val → EvalM Val) (f : Val) (args : List Val) : EvalM Val := ap f args

-- model: `for x in xs` visits a tuple's items in order, and a chain's heads as `Cons.__iter__`
-- yields them (Correctness/Runtime/PyCons.lean, `iter`); `typing.cast(T, x)` returns `x`
-- (Python library reference, `typing.cast`: it does nothing at run time).
def pySeqItems : PySeq → List Val
  | .tuple t => t
  | .chain xs => Correctness.Runtime.PyCons.iter xs
def pyTypingCast (v : Val) : Val := v

/- source: runtime/py/leanto_rt/__init__.py
def foldl[A, B](f: Callable[[B, A], B], xs: Iterable[A], init: B) -> B:
    """`List.foldl f init xs` (`functools.reduce` with the callback called from Python)."""
    for x in xs:
        init = f(init, x)
    return init
-/
def rt_foldl (ap : Val → List Val → EvalM Val) (f : Val) : Val → List Val → EvalM Val
  | acc, [] => pure acc
  | acc, x :: xs => do
    let acc ← pyCall ap f [acc, x]
    rt_foldl ap f acc xs

theorem rt_foldl_eq (ap : Val → List Val → EvalM Val) (f : Val) :
    ∀ (acc : Val) (xs : List Val), rt_foldl ap f acc xs = xs.foldlM (fun acc x => ap f [acc, x]) acc
  | acc, [] => rfl
  | acc, x :: xs => by
    simp only [rt_foldl, pyCall, List.foldlM_cons]
    exact congrArg _ (funext fun a => rt_foldl_eq ap f a xs)

/- source: runtime/py/leanto_rt/__init__.py
def _onto[A](xs: list[A], tail: List[A]) -> List[A]:
    """The elements of `xs` (in order) consed onto `tail`."""
    out = tail
    for x in reversed(xs):
        out = Cons(x, out)
    return out
-/
def rt_onto (xs tail : List Val) : List Val := (pyReversed xs).foldl (fun out x => pyCons x out) tail

theorem rt_onto_eq (xs tail : List Val) : rt_onto xs tail = xs ++ tail := by
  unfold rt_onto pyReversed pyCons
  rw [List.foldl_reverse]
  induction xs with
  | nil => rfl
  | cons x t ih => simp [ih]

-- model: `[f(x) for x in xs]` calls `f` on each item in order and lists the results (Python
-- reference, "Displays for lists, sets and dictionaries": a comprehension runs its `for`
-- clause in order); a call of `f` is `pyCall`.
def pyCompMap (ap : Val → List Val → EvalM Val) (f : Val) (xs : List Val) : EvalM (List Val) :=
  xs.mapM fun x => pyCall ap f [x]

/- source: runtime/py/leanto_rt/__init__.py
def map_list[A, B](f: Callable[[A], B], xs: tuple[A, ...]) -> tuple[B, ...]:
    return tuple([f(x) for x in xs])
-/
/- source: runtime/py/leanto_rt/__init__.py
def cons_map[A, B](f: Callable[[A], B], xs: List[A]) -> List[B]:
    return _onto([f(x) for x in xs], NIL)
-/
/- source: runtime/py/leanto_rt/__init__.py
def list_map[A, B](f: Callable[[A], B], xs: Seq[A]) -> Seq[B]:
    t = _arr(xs)
    return map_list(f, t) if t is not None else cons_map(f, cast("List[A]", xs))
-/
/-- `rt.map_list(f, t)` on a tuple, `rt.cons_map(f, xs)` on a chain, and `rt.list_map`,
which picks one of them by the kind: the comprehension's results, as a tuple or a chain. -/
def rt_list_map (ap : Val → List Val → EvalM Val) (f : Val) : PySeq → EvalM PySeq
  | .tuple t => do return .tuple (Correctness.Runtime.PyCons.pyTuple (← pyCompMap ap f t))
  | .chain xs => do return .chain (rt_onto (← pyCompMap ap f (Correctness.Runtime.PyCons.iter xs)) pyNil)

/-! ## The conversions at a binding

Where a value is bound at a `List` or `Array` type (a `let`, a `var`, an argument, a field,
a `return`) the IR's evaluator converts a list to an array and back (`Eval.coerce`), and the
printer writes a conversion (`Python.bindE`): `rt.list_of(x)` or `tuple(x)` when it knows
`x` is of the other kind, else `rt.as_list(x)` or `rt.as_array(x)`. The Python semantics
evaluates such a node as `coerce` (Correctness/Target/Py/Sem.lean, `boundP`); `pyCoerceLink`
proves each spelling returns that value on *either* form, so nothing rests on the printer
knowing the kind. -/

/- source: runtime/py/leanto_rt/__init__.py
def as_list[A](xs: Seq[A]) -> List[A]:
    """A sequence bound where its type is a `List` (`Eval.coerce`)."""
    t = _arr(xs)
    return list_of(t) if t is not None else cast("List[A]", xs)
-/
/-- `rt.as_list(xs)`: a chain. -/
def rt_as_list : PySeq → List Val
  | .tuple t => rt_list_of t
  | .chain xs => xs

/- source: runtime/py/leanto_rt/__init__.py
def as_array[A](xs: Seq[A]) -> tuple[A, ...]:
    """A sequence bound where its type is an `Array` (`Eval.coerce`), or read by
    an array primitive (`arrayOf`)."""
    t = _arr(xs)
    return t if t is not None else tuple(cast("List[A]", xs))
-/
/-- `rt.as_array(xs)`: a tuple. -/
def rt_as_array : PySeq → List Val
  | .tuple t => t
  | .chain xs => Correctness.Runtime.PyCons.tupleOf xs

-- model: `list(it)` is the list of the items iterating `it` yields, in order (Python
-- reference, built-in `list`); a chain iterates as `Cons.__iter__` (Correctness/Runtime/PyCons.lean).
def pyListOfIter (it : List Val) : List Val := it

/- source: runtime/py/leanto_rt/__init__.py
def option_map[A, B](f: Callable[[A], B], o: Some[A] | None) -> Some[B] | None:
    return None if o is None else Some(f(o.value))
-/
/-- `rt.option_map(f, o)`: `f` called on the value, if there is one. -/
def rt_option_map (ap : Val → List Val → EvalM Val) (f : Val) (o : Option Val) : EvalM (Option Val) :=
  if pyIsNone o then pure pyNoneOpt else
  match o with
  | some x => do return pySomeOpt (← pyCall ap f [x])
  | none => pure pyNoneOpt

-- model: iterating a `str` yields its characters, each the `str` of one code point, in order
-- (Python reference, "Text Sequence Type"); `range(n)` yields `0, …, n - 1` (built-in `range`);
-- `"".join(it)` is the concatenation of the strs `it` yields (`str.join`).
def pyStrIter (s : String) : List Char := s.toList
def pyRange (n : Nat) : List Nat := List.range n
def pyJoin (cs : List Char) : String := String.ofList cs

/- source: runtime/py/leanto_rt/__init__.py
def list_range(n: int) -> List[int]:
    return list_of(range(n))
-/
/-- `rt.list_range(n)` and `rt.list_of(s)` of a `str` (the spelling of `string_to_list`):
`list_of` of what iterating `range(n)` or `s` yields (`list(xs)`, then a cell for each). -/
def rt_list_range (n : Nat) : List Val := rt_list_of (pyListOfIter ((pyRange n).map .nat))
def rt_string_to_list (s : String) : List Val := rt_list_of (pyListOfIter ((pyStrIter s).map .char))

/-- `rt.list_of(xs)` (quoted above) on either form: of a chain it walks `list(xs)`. -/
def rt_list_of_seq : PySeq → List Val
  | .tuple t => rt_list_of t
  | .chain xs => rt_list_of (pyListOfIter (Correctness.Runtime.PyCons.iter xs))

/-- `tuple(xs)` on either form: a tuple's items, or a chain's, iterated. -/
def py_tuple_seq : PySeq → List Val
  | .tuple t => Correctness.Runtime.PyCons.pyTuple t
  | .chain xs => Correctness.Runtime.PyCons.tupleOf xs

/-- **The conversions' spellings compute `Eval.coerce`** (`pyCoerceLink`), on a tuple (an IR array) and on a
chain (an IR list) alike: at a `List` type `rt.as_list` and `rt.list_of` give the chain of
the IR's list, at an `Array` type `rt.as_array` and `tuple` the tuple of the IR's array. -/
def PyCoerceSpelled : Prop :=
    (∀ (e : Ty) (s : PySeq), coerce (.list e) s.val = (PySeq.chain (rt_as_list s)).val ∧
      coerce (.list e) s.val = (PySeq.chain (rt_list_of_seq s)).val) ∧
    (∀ (e : Ty) (s : PySeq), coerce (.array e) s.val = (PySeq.tuple (rt_as_array s)).val ∧
      coerce (.array e) s.val = (PySeq.tuple (py_tuple_seq s)).val)

theorem pyCoerceLink : PyCoerceSpelled := by
  refine ⟨fun e s => ?_, fun e s => ?_⟩ <;> cases s <;>
    simp [PySeq.val, coerce, rt_as_list, rt_list_of_seq, rt_as_array, py_tuple_seq, rt_list_of_eq,
      pyListOfIter, Correctness.Runtime.PyCons.iter_eq, Correctness.Runtime.PyCons.tupleOf_eq,
      Correctness.Runtime.PyCons.pyTuple]

theorem arms_seq1 {op : Prim} {f : List Val → Bool → Val}
    (hbody : ∀ {ap : Val → List Val → EvalM Val} {a : Val}, evalPrimArms ap op [a] =
      (do let r ← seqOf a; pure (f r.1 r.2) : EvalM Val))
    {ap : Val → List Val → EvalM Val} {p : Program} {s s' : EvalState} {v a : Val}
    (h : runM (evalPrim ap op [a]) p s = .ok (v, s')) :
    (∀ xs, a = .list xs → v = f xs false) ∧ (∀ xs, a = .array xs → v = f xs.toList true) := by
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [hbody] at h
  obtain ⟨r, s1, hr, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  obtain ⟨rfl, -⟩ := runM_pure_ok' h2
  refine ⟨fun xs ha => ?_, fun xs ha => ?_⟩ <;> subst ha <;> simp only [seqOf] at hr <;>
    obtain ⟨rfl, -⟩ := runM_pure_ok' hr <;> rfl

/-! ## The link of each primitive -/

def NatBin (op : Prim) (rt : Int → Int → Int) : Prop :=
  ∀ (a b : Nat) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
    runM (evalPrim ap op [.nat a, .nat b]) p s = .ok (v, s') → ∃ n : Nat, v = .nat n ∧ (n : Int) = rt a b

def NatRel (op : Prim) (rt : Int → Int → Bool) : Prop :=
  ∀ (a b : Nat) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
    runM (evalPrim ap op [.nat a, .nat b]) p s = .ok (v, s') → v = .bool (rt a b)

/-- An integer argument may be an `Int` or a `Nat` (`intOf` reads both; `IntV`): both are
represented by the Python `int` of their value. -/
def IntBin (op : Prim) (rt : Int → Int → Int) : Prop :=
  ∀ (a b : Val) (x y : Int), IntV a x → IntV b y → ∀ (ap : Val → List Val → EvalM Val) (p : Program)
    (s s' : EvalState) (v : Val), runM (evalPrim ap op [a, b]) p s = .ok (v, s') → v = .int (rt x y)

def IntRel (op : Prim) (rt : Int → Int → Bool) : Prop :=
  ∀ (a b : Val) (x y : Int), IntV a x → IntV b y → ∀ (ap : Val → List Val → EvalM Val) (p : Program)
    (s s' : EvalState) (v : Val), runM (evalPrim ap op [a, b]) p s = .ok (v, s') → v = .bool (rt x y)

def BoolBin (op : Prim) (rt : Bool → Bool → Bool) : Prop :=
  ∀ (a b : Bool) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
    runM (evalPrim ap op [.bool a, .bool b]) p s = .ok (v, s') → v = .bool (rt a b)

/-- The link of each primitive (`False` for one not linked). -/
/- source: Leanto/Backend/Python.lean
  | .map_empty, [] => return A "{}"
-/
-- model: `{}` makes a new dict with no entries (Python reference, "Dictionary displays": an
-- empty pair of curly braces yields an empty dictionary); a dict stands for its entries, the
-- value `d.get(k)` gives for each key (`None` for a key it does not hold).
def pyDictEmpty : Key → Option Val := fun _ => none

def PyLink : Prim → Prop
  | .nat_add => NatBin .nat_add pyAdd
  | .nat_sub => NatBin .nat_sub rt_nat_sub
  | .nat_mul => NatBin .nat_mul pyMul
  | .nat_div => NatBin .nat_div rt_nat_div
  | .nat_mod => NatBin .nat_mod rt_nat_mod
  | .nat_max => NatBin .nat_max pyMax
  | .nat_min => NatBin .nat_min pyMin
  -- `a ** k` for a literal exponent, `rt.nat_pow(a, b)` otherwise
  | .nat_pow => NatBin .nat_pow (fun a b => pyPow a b.toNat) ∧ NatBin .nat_pow rt_nat_pow'
  | .nat_eq => NatRel .nat_eq pyEq
  | .nat_lt => NatRel .nat_lt pyLt
  | .nat_le => NatRel .nat_le pyLe
  | .int_add => IntBin .int_add pyAdd
  | .int_sub => IntBin .int_sub pySub
  | .int_mul => IntBin .int_mul pyMul
  | .int_div => IntBin .int_div rt_int_div
  | .int_mod => IntBin .int_mod rt_int_mod
  | .int_eq => IntRel .int_eq pyEq
  | .int_lt => IntRel .int_lt pyLt
  | .int_le => IntRel .int_le pyLe
  -- `-a`
  | .int_neg => (∀ (a : Val) (x : Int), IntV a x → ∀ (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .int_neg [a]) p s = .ok (v, s') → v = .int (pyNeg x)) ∧
      -- `-(-a)` is printed `a`
      ∀ x : Int, pyNeg (pyNeg x) = x
  -- the argument itself: a `Nat`'s `int` is the `Int`'s
  | .int_of_nat => ∀ (a : Nat) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
      runM (evalPrim ap .int_of_nat [.nat a]) p s = .ok (v, s') → v = .int a
  -- `max(a, 0)`
  | .int_to_nat => ∀ (a : Val) (x : Int), IntV a x → ∀ (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .int_to_nat [a]) p s = .ok (v, s') →
      ∃ n : Nat, v = .nat n ∧ (n : Int) = pyMax x 0
  -- `abs(a)`
  | .int_nat_abs => ∀ (a : Val) (x : Int), IntV a x → ∀ (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .int_nat_abs [a]) p s = .ok (v, s') →
      ∃ n : Nat, v = .nat n ∧ (n : Int) = HostPyAbs x
  | .bool_not => (∀ (a : Bool) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
      runM (evalPrim ap .bool_not [.bool a]) p s = .ok (v, s') → v = .bool (pyNot a)) ∧
      -- `a != b` for `not (a == b)` on ints, strs and chars
      (∀ a b : Int, pyNeInt a b = pyNot (pyEq a b)) ∧ (∀ a b : String, pyNeStr a b = pyNot (pyStrEq a b)) ∧
      (∀ a b : Char, pyNeStr a.toString b.toString = pyNot (pyCharEq a b)) ∧
      (∀ a b : Bool, pyNeBool a b = pyNot (pyBoolEq a b))
  | .bool_and => BoolBin .bool_and pyAnd
  | .bool_or => BoolBin .bool_or pyOr
  | .string_append => ∀ (a b : String) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState)
      (v : Val), runM (evalPrim ap .string_append [.str a, .str b]) p s = .ok (v, s') → v = .str (pyStrCat a b)
  | .string_eq => ∀ (a b : String) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState)
      (v : Val), runM (evalPrim ap .string_eq [.str a, .str b]) p s = .ok (v, s') → v = .bool (pyStrEq a b)
  | .char_eq => ∀ (a b : Char) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState)
      (v : Val), runM (evalPrim ap .char_eq [.char a, .char b]) p s = .ok (v, s') → v = .bool (pyCharEq a b)
  | .prod_mk => ∀ (a b : Val) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
      runM (evalPrim ap .prod_mk [a, b]) p s = .ok (v, s') → v = .prod (pyTuple a b).1 (pyTuple a b).2
  | .prod_fst => ∀ (a b : Val) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
      runM (evalPrim ap .prod_fst [.prod a b]) p s = .ok (v, s') → v = pyIdx0 (pyTuple a b)
  | .prod_snd => ∀ (a b : Val) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
      runM (evalPrim ap .prod_snd [.prod a b]) p s = .ok (v, s') → v = pyIdx1 (pyTuple a b)
  -- `rt.NIL`
  | .list_nil => ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
      runM (evalPrim ap .list_nil []) p s = .ok (v, s') → v = .list pyNil
  -- onto a list: `rt.Cons(h, t)` or `rt.list_cons(h, t)`; onto an array: `rt.list_cons(h, t)`;
  -- a literal of one item `rt.Cons(h, rt.NIL)`, of more `rt.list_of((e0, e1, …))`
  | .list_cons => (∀ (h : Val) (t : List Val) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState)
        (v : Val), runM (evalPrim ap .list_cons [h, .list t]) p s = .ok (v, s') →
        v = .list (pyCons h t) ∧ v = (rt_list_cons h (.chain t)).val) ∧
      (∀ (h : Val) (t : Array Val) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState)
        (v : Val), runM (evalPrim ap .list_cons [h, .array t]) p s = .ok (v, s') →
        v = (rt_list_cons h (.tuple t.toList)).val) ∧
      (∀ h, pyCons h pyNil = [h]) ∧ (∀ t, rt_list_of t = t)
  -- on a list: `rt.cons_length(x)` or `rt.list_length(x)`; on an array: `len(x)`
  | .list_length => ∀ (a : Val) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
      runM (evalPrim ap .list_length [a]) p s = .ok (v, s') →
      (∀ xs, a = .list xs → ∃ n : Nat, v = .nat n ∧ (n : Int) = rt_cons_length xs ∧
        (n : Int) = rt_list_length (.chain xs)) ∧
      (∀ t, a = .array t → ∃ n : Nat, v = .nat n ∧ (n : Int) = pyLen t.toList)
  -- on a list: `isinstance(x, rt.Nil)` or `rt.list_is_empty(x)`, under `not`
  -- `isinstance(x, rt.Cons)` or `not rt.list_is_empty(x)`; on an array: `len(x) == 0`, under
  -- `not` `len(x) != 0`
  | .list_is_empty => ∀ (a : Val) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
      runM (evalPrim ap .list_is_empty [a]) p s = .ok (v, s') →
      (∀ xs, a = .list xs → v = .bool (pyIsNil xs) ∧ v = .bool (rt_list_is_empty (.chain xs)) ∧
        pyNot (pyIsNil xs) = pyIsCons xs) ∧
      (∀ t, a = .array t → v = .bool (pyEq (pyLen t.toList) 0) ∧
        pyNot (pyEq (pyLen t.toList) 0) = pyNeInt (pyLen t.toList) 0)
  -- `None`, `rt.Some(a)`, `o is not None`, `o is None`, and `rt.option_get_d(o, d)` or
  -- `d if o is None else o.value`
  | .option_none => ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
      runM (evalPrim ap .option_none []) p s = .ok (v, s') → v = .opt pyNoneOpt
  -- `{}`: a well-formed map holding the dict's entries (none)
  | .map_empty => ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
      runM (evalPrim ap .map_empty []) p s = .ok (v, s') →
      ∃ m : Std.HashMap.Raw Key Val, v = .map m ∧ m.WF ∧ ∀ k, m[k]? = pyDictEmpty k
  | .option_some => ∀ (a : Val) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
      runM (evalPrim ap .option_some [a]) p s = .ok (v, s') → v = .opt (pySomeOpt a)
  | .option_is_some => ∀ (o : Option Val) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState)
      (v : Val), runM (evalPrim ap .option_is_some [.opt o]) p s = .ok (v, s') → v = .bool (pyIsNotNone o)
  | .option_is_none => ∀ (o : Option Val) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState)
      (v : Val), runM (evalPrim ap .option_is_none [.opt o]) p s = .ok (v, s') → v = .bool (pyIsNone o)
  | .option_get_d => ∀ (o : Option Val) (d : Val) (ap : Val → List Val → EvalM Val) (p : Program)
      (s s' : EvalState) (v : Val), runM (evalPrim ap .option_get_d [.opt o, d]) p s = .ok (v, s') →
      v = rt_option_get_d o d
  -- `rt.foldl(f, xs, init)`, the initial value under `typing.cast` when it is empty
  | .list_foldl => ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (f init : Val)
      (sq : PySeq) (v : Val), runM (evalPrim ap .list_foldl [f, init, sq.val]) p s = .ok (v, s') →
      runM (rt_foldl ap f (pyTypingCast init) (pySeqItems sq)) p s = .ok (v, s')
  -- `rt.map_list(f, xs)` (a tuple), `rt.cons_map(f, xs)` (a chain), `rt.list_map(f, xs)`
  | .list_map => ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (f : Val)
      (sq : PySeq) (v : Val), runM (evalPrim ap .list_map [f, sq.val]) p s = .ok (v, s') →
      ∃ r : PySeq, runM (rt_list_map ap f sq) p s = .ok (r, s') ∧ v = r.val
  -- `a == b` on bools; on chars `a < b`, `a <= b` and `ord(c)`
  | .bool_eq => BoolBin .bool_eq pyBoolEq
  | .char_lt => ∀ (a b : Char) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState)
      (v : Val), runM (evalPrim ap .char_lt [.char a, .char b]) p s = .ok (v, s') → v = .bool (pyCharLt a b)
  | .char_le => ∀ (a b : Char) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState)
      (v : Val), runM (evalPrim ap .char_le [.char a, .char b]) p s = .ok (v, s') → v = .bool (pyCharLe a b)
  | .char_to_nat => ∀ (a : Char) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState)
      (v : Val), runM (evalPrim ap .char_to_nat [.char a]) p s = .ok (v, s') →
      ∃ n : Nat, v = .nat n ∧ (n : Int) = pyOrd a
  -- `rt.option_map(f, o)`; `rt.list_range(n)`; `rt.list_of(s)`; `"".join(xs)`
  | .option_map => ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (f : Val)
      (o : Option Val) (v : Val), runM (evalPrim ap .option_map [f, .opt o]) p s = .ok (v, s') →
      ∃ r, runM (rt_option_map ap f o) p s = .ok (r, s') ∧ v = .opt r
  | .list_range => ∀ (n : Nat) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
      runM (evalPrim ap .list_range [.nat n]) p s = .ok (v, s') → v = (PySeq.chain (rt_list_range n)).val
  | .string_to_list => ∀ (a : String) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState)
      (v : Val), runM (evalPrim ap .string_to_list [.str a]) p s = .ok (v, s') →
      v = (PySeq.chain (rt_string_to_list a)).val
  | .string_of_list => ∀ (sq : PySeq) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState)
      (v : Val), runM (evalPrim ap .string_of_list [sq.val]) p s = .ok (v, s') →
      ∃ cs : List Char, (pySeqItems sq) = cs.map .char ∧ v = .str (pyJoin cs)
  | _ => False
where
  /-- `rt.nat_pow` on ints (the exponent of a `Nat` power is nonnegative). -/
  rt_nat_pow' (a b : Int) : Int := rt_nat_pow a b.toNat

/-! ## The proofs -/

theorem nat_bin {op : Prim} {rt : Int → Int → Int} {f : Nat → Nat → Nat}
    (harm : ∀ {ap : Val → List Val → EvalM Val} {p : Program} {s s' : EvalState} {v a b : Val},
      runM (evalPrimArms ap op [a, b]) p s = .ok (v, s') → ∃ x y, a = .nat x ∧ b = .nat y ∧ v = .nat (f x y) ∧ s' = s)
    (hspec : ∀ a b : Nat, rt a b = ((f a b : Nat) : Int)) : NatBin op rt := by
  intro a b ap p s s' v h
  obtain ⟨x, y, hx, hy, hv, -⟩ := harm (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; cases hy
  exact ⟨_, hv, (hspec a b).symm⟩

theorem nat_rel {op : Prim} {rt : Int → Int → Bool} {f : Nat → Nat → Bool}
    (harm : ∀ {ap : Val → List Val → EvalM Val} {p : Program} {s s' : EvalState} {v a b : Val},
      runM (evalPrimArms ap op [a, b]) p s = .ok (v, s') → ∃ x y, a = .nat x ∧ b = .nat y ∧ v = .bool (f x y) ∧ s' = s)
    (hspec : ∀ a b : Nat, rt a b = f a b) : NatRel op rt := by
  intro a b ap p s s' v h
  obtain ⟨x, y, hx, hy, hv, -⟩ := harm (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; cases hy
  rw [hv, hspec]

theorem intV_det {a : Val} {x y : Int} (hx : IntV a x) (hy : IntV a y) : x = y := by
  rcases hx with rfl | ⟨n, rfl, rfl⟩ <;> rcases hy with h | ⟨m, h, rfl⟩ <;> cases h <;> rfl

theorem int_bin {op : Prim} {rt : Int → Int → Int} {f : Int → Int → Int}
    (harm : ∀ {ap : Val → List Val → EvalM Val} {p : Program} {s s' : EvalState} {v a b : Val},
      runM (evalPrimArms ap op [a, b]) p s = .ok (v, s') → ∃ x y, IntV a x ∧ IntV b y ∧ v = .int (f x y) ∧ s' = s)
    (hspec : ∀ a b : Int, rt a b = f a b) : IntBin op rt := by
  intro a b x y ha hb ap p s s' v h
  obtain ⟨x', y', hx, hy, hv, -⟩ := harm (evalPrim_ok _ _ _ _ _ _ _ h)
  rw [hv, hspec, intV_det hx ha, intV_det hy hb]

theorem int_rel {op : Prim} {rt : Int → Int → Bool} {f : Int → Int → Bool}
    (harm : ∀ {ap : Val → List Val → EvalM Val} {p : Program} {s s' : EvalState} {v a b : Val},
      runM (evalPrimArms ap op [a, b]) p s = .ok (v, s') → ∃ x y, IntV a x ∧ IntV b y ∧ v = .bool (f x y) ∧ s' = s)
    (hspec : ∀ a b : Int, rt a b = f a b) : IntRel op rt := by
  intro a b x y ha hb ap p s s' v h
  obtain ⟨x', y', hx, hy, hv, -⟩ := harm (evalPrim_ok _ _ _ _ _ _ _ h)
  rw [hv, hspec, intV_det hx ha, intV_det hy hb]

/-- A two-`Nat` arm `return .nat (f (← natOf a) (← natOf b))`. -/
theorem arms_nat2 {op : Prim} {f : Nat → Nat → Nat}
    (hbody : ∀ {ap : Val → List Val → EvalM Val} {a b : Val}, evalPrimArms ap op [a, b] =
      (do let x ← natOf a; let y ← natOf b; pure (Val.nat (f x y)) : EvalM Val))
    {ap : Val → List Val → EvalM Val} {p : Program} {s s' : EvalState} {v a b : Val}
    (h : runM (evalPrimArms ap op [a, b]) p s = .ok (v, s')) :
    ∃ x y, a = .nat x ∧ b = .nat y ∧ v = .nat (f x y) ∧ s' = s := by
  rw [hbody] at h
  obtain ⟨x, y, s1, s2, hx, hy, rfl, rfl⟩ := bin_arm h
  obtain ⟨rfl, rfl⟩ := natOf_ok hx
  obtain ⟨rfl, rfl⟩ := natOf_ok hy
  exact ⟨x, y, rfl, rfl, rfl, rfl⟩

theorem link_nat_add : PyLink .nat_add := nat_bin arms_nat_add fun _ _ => by simp [pyAdd]
theorem link_nat_sub : PyLink .nat_sub := nat_bin arms_nat_sub rt_nat_sub_eq
theorem link_nat_mul : PyLink .nat_mul := nat_bin arms_nat_mul fun _ _ => by simp [pyMul]
theorem link_nat_div : PyLink .nat_div := nat_bin arms_nat_div rt_nat_div_eq
theorem link_nat_mod : PyLink .nat_mod := nat_bin arms_nat_mod rt_nat_mod_eq
theorem link_nat_max : PyLink .nat_max :=
  nat_bin (arms_nat2 (f := Nat.max) (fun {_ _ _} => by unfold evalPrimArms; rfl))
    fun a b => by simp [pyMax, Nat.max_def, Int.max_def]; split <;> omega
theorem link_nat_min : PyLink .nat_min :=
  nat_bin (arms_nat2 (f := Nat.min) (fun {_ _ _} => by unfold evalPrimArms; rfl))
    fun a b => by simp [pyMin, Nat.min_def, Int.min_def]; split <;> omega
theorem link_nat_pow : PyLink .nat_pow := by
  have harm := @arms_nat2 .nat_pow Nat.pow (fun {_ _ _} => by unfold evalPrimArms; rfl)
  refine ⟨nat_bin harm fun a b => ?_, nat_bin harm fun a b => ?_⟩
  · simp [pyPow]
  · simp only [PyLink.rt_nat_pow', Int.toNat_natCast]
    rw [rt_nat_pow_eq]; rfl
theorem link_nat_eq : PyLink .nat_eq := nat_rel arms_nat_eq fun _ _ => by simp [pyEq, Int.natCast_inj]
theorem link_nat_lt : PyLink .nat_lt := nat_rel arms_nat_lt fun _ _ => by simp [pyLt]
theorem link_nat_le : PyLink .nat_le := nat_rel arms_nat_le fun _ _ => by simp [pyLe]

theorem link_int_add : PyLink .int_add := int_bin arms_int_add fun _ _ => rfl
theorem link_int_sub : PyLink .int_sub := int_bin arms_int_sub fun _ _ => rfl
theorem link_int_mul : PyLink .int_mul := int_bin arms_int_mul fun _ _ => rfl
theorem link_int_div : PyLink .int_div := int_bin arms_int_div rt_int_div_eq
theorem link_int_mod : PyLink .int_mod := int_bin arms_int_mod rt_int_mod_eq
theorem link_int_eq : PyLink .int_eq := int_rel arms_int_eq fun _ _ => rfl
theorem link_int_lt : PyLink .int_lt := int_rel arms_int_lt fun _ _ => rfl
theorem link_int_le : PyLink .int_le := int_rel arms_int_le fun _ _ => rfl

theorem link_int_neg : PyLink .int_neg := by
  refine ⟨?_, fun x => by simp [pyNeg]⟩
  intro a x ha ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨y, s1, hy, hv, -⟩ := un_arm h
  obtain ⟨hya, -⟩ := intOf_ok hy
  rw [hv, intV_det hya ha]; rfl

theorem link_int_of_nat : PyLink .int_of_nat := by
  intro a ap p s s' v h
  obtain ⟨x, hx, hv, -⟩ := arms_int_of_nat (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; exact hv

theorem link_int_to_nat : PyLink .int_to_nat := by
  intro a x ha ap p s s' v h
  obtain ⟨y, hy, hv, -⟩ := arms_int_to_nat (evalPrim_ok _ _ _ _ _ _ _ h)
  rw [intV_det hy ha] at hv
  exact ⟨_, hv, by simp [pyMax]⟩

theorem link_int_nat_abs : PyLink .int_nat_abs := by
  intro a x ha ap p s s' v h
  obtain ⟨y, hy, hv, -⟩ := arms_int_nat_abs (evalPrim_ok _ _ _ _ _ _ _ h)
  rw [intV_det hy ha] at hv
  refine ⟨_, hv, ?_⟩
  unfold HostPyAbs
  split <;> omega

theorem link_bool_not : PyLink .bool_not := by
  refine ⟨?_, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  intro a ap p s s' v h
  obtain ⟨x, hx, hv, -⟩ := arms_bool_not (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; exact hv

theorem bool_bin {op : Prim} {f : Bool → Bool → Bool}
    (hbody : ∀ {ap : Val → List Val → EvalM Val} {a b : Val}, evalPrimArms ap op [a, b] =
      (do let x ← boolOf a; let y ← boolOf b; pure (Val.bool (f x y)) : EvalM Val)) : BoolBin op f := by
  intro a b ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [hbody] at h
  obtain ⟨x, y, s1, s2, hx, hy, rfl, -⟩ := bin_arm h
  obtain ⟨hx, -⟩ := boolOf_ok' hx
  obtain ⟨hy, -⟩ := boolOf_ok' hy
  cases hx; cases hy; rfl

theorem link_bool_and : PyLink .bool_and := bool_bin (fun {_ _ _} => by unfold evalPrimArms; rfl)
theorem link_bool_or : PyLink .bool_or := bool_bin (fun {_ _ _} => by unfold evalPrimArms; rfl)

theorem link_string_append : PyLink .string_append := by
  intro a b ap p s s' v h
  obtain ⟨x, y, hx, hy, hv, -⟩ := arms_string_append (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; cases hy; exact hv

theorem link_string_eq : PyLink .string_eq := by
  intro a b ap p s s' v h
  obtain ⟨x, y, hx, hy, hv, -⟩ := arms_string_eq (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; cases hy; exact hv

theorem link_char_eq : PyLink .char_eq := by
  intro a b ap p s s' v h
  obtain ⟨x, y, hx, hy, hv, -⟩ := arms_char_eq (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hx; cases hy
  rw [hv]
  unfold pyCharEq
  have : a.toString = b.toString ↔ a = b := by
    constructor
    · intro h
      have := congrArg String.toList h
      simpa using this
    · rintro rfl; rfl
  simp only [this]

theorem link_prod_mk : PyLink .prod_mk := by
  intro a b ap p s s' v h
  exact (arms_prod_mk (evalPrim_ok _ _ _ _ _ _ _ h)).1

theorem link_prod_fst : PyLink .prod_fst := by
  intro a b ap p s s' v h
  obtain ⟨x, y, hxy, hv, -⟩ := arms_prod_fst (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hxy; exact hv

theorem link_prod_snd : PyLink .prod_snd := by
  intro a b ap p s s' v h
  obtain ⟨x, y, hxy, hv, -⟩ := arms_prod_snd (evalPrim_ok _ _ _ _ _ _ _ h)
  cases hxy; exact hv

theorem link_list_nil : PyLink .list_nil := by
  intro ap p s s' v h
  exact (arms_list_nil (evalPrim_ok _ _ _ _ _ _ _ h)).1

theorem arms_list_cons {ap : Val → List Val → EvalM Val} {p : Program} {s s' : EvalState} {v a b : Val}
    (h : runM (evalPrim ap .list_cons [a, b]) p s = .ok (v, s')) :
    (∀ xs, b = .list xs → v = .list (a :: xs)) ∧ (∀ xs, b = .array xs → v = .array (a :: xs.toList).toArray) := by
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨r, s1, hr, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  obtain ⟨rfl, -⟩ := runM_pure_ok' h2
  refine ⟨fun xs hb => ?_, fun xs hb => ?_⟩ <;> subst hb <;> simp only [seqOf] at hr <;>
    obtain ⟨rfl, -⟩ := runM_pure_ok' hr <;> rfl

theorem link_list_cons : PyLink .list_cons := by
  refine ⟨fun h t ap p s s' v hr => ?_, fun h t ap p s s' v hr => ?_, fun _ => rfl, rt_list_of_eq⟩
  · have := (arms_list_cons hr).1 t rfl
    exact ⟨this, this⟩
  · exact (arms_list_cons hr).2 t rfl

theorem link_list_length : PyLink .list_length := by
  intro a ap p s s' v h
  have hs := arms_seq1 (op := .list_length) (f := fun xs _ => .nat xs.length)
    (fun {_ _} => by unfold evalPrimArms; rfl) h
  refine ⟨fun xs ha => ⟨_, hs.1 xs ha, ?_, ?_⟩, fun t ha => ⟨_, hs.2 t ha, ?_⟩⟩
  · rw [rt_cons_length_eq]
  · simp [rt_list_length, rt_cons_length_eq]
  · simp [pyLen]

theorem link_list_is_empty : PyLink .list_is_empty := by
  intro a ap p s s' v h
  have hs := arms_seq1 (op := .list_is_empty) (f := fun xs _ => .bool xs.isEmpty)
    (fun {_ _} => by unfold evalPrimArms; rfl) h
  refine ⟨fun xs ha => ?_, fun t ha => ?_⟩
  · rw [hs.1 xs ha]
    cases xs <;> exact ⟨rfl, rfl, rfl⟩
  · rw [hs.2 t ha]
    refine ⟨?_, rfl⟩
    unfold pyEq pyLen
    cases t.toList with
    | nil => rfl
    | cons x r =>
      simp only [List.isEmpty_cons, List.length_cons]
      have : ¬ ((r.length : Int) + 1 = 0) := by omega
      simp [this]

theorem link_map_empty : PyLink .map_empty := by
  intro ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  refine ⟨∅, (runM_pure_ok' h).1, Std.HashMap.Raw.WF.empty, fun k => ?_⟩
  simp [pyDictEmpty]

/-- **Link 4 for Python**: every primitive of the table has its link. -/
theorem link_option_none : PyLink .option_none := by
  intro ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  exact (runM_pure_ok' h).1

theorem link_option_some : PyLink .option_some := by
  intro a ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  exact (runM_pure_ok' h).1

theorem link_option_is_some : PyLink .option_is_some := by
  intro o ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨r, s1, hr, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  simp only [optOf] at hr
  obtain ⟨rfl, -⟩ := runM_pure_ok' hr
  obtain ⟨rfl, -⟩ := runM_pure_ok' h2
  cases r <;> rfl

theorem link_option_is_none : PyLink .option_is_none := by
  intro o ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨r, s1, hr, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  simp only [optOf] at hr
  obtain ⟨rfl, -⟩ := runM_pure_ok' hr
  obtain ⟨rfl, -⟩ := runM_pure_ok' h2
  rfl

theorem link_option_get_d : PyLink .option_get_d := by
  intro o d ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨r, s1, hr, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  simp only [optOf] at hr
  obtain ⟨rfl, -⟩ := runM_pure_ok' hr
  obtain ⟨rfl, -⟩ := runM_pure_ok' h2
  cases r <;> rfl

theorem link_list_foldl : PyLink .list_foldl := by
  intro ap p s s' f init sq v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h
  rw [rt_foldl_eq]
  cases sq <;> simpa [seqOf, PySeq.val, pySeqItems, pyTypingCast, Correctness.Runtime.PyCons.iter_eq] using h

theorem link_list_map : PyLink .list_map := by
  intro ap p s s' f sq v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h
  cases sq with
  | tuple t =>
    simp only [PySeq.val, seqOf, seqVal, pure_bind, ite_true] at h
    obtain ⟨ys, s1, hm, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    obtain ⟨rfl, rfl⟩ := runM_pure_ok' h2
    refine ⟨.tuple ys, ?_, rfl⟩
    have hm' : runM (pyCompMap ap f t) p s = .ok (ys, s') := by simpa [pyCompMap, pyCall] using hm
    simp only [rt_list_map]
    rw [Correctness.Eval.runM_bind_ok _ _ _ _ _ _ hm']
    rfl
  | chain xs =>
    simp only [PySeq.val, seqOf, seqVal, pure_bind, Bool.false_eq_true, ite_false] at h
    obtain ⟨ys, s1, hm, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    obtain ⟨rfl, rfl⟩ := runM_pure_ok' h2
    refine ⟨.chain ys, ?_, rfl⟩
    have hm' : runM (pyCompMap ap f (Correctness.Runtime.PyCons.iter xs)) p s = .ok (ys, s') := by
      simpa [pyCompMap, pyCall, Correctness.Runtime.PyCons.iter_eq] using hm
    simp only [rt_list_map]
    rw [Correctness.Eval.runM_bind_ok _ _ _ _ _ _ hm', rt_onto_eq, pyNil, List.append_nil]
    rfl

theorem link_bool_eq : PyLink .bool_eq := by
  intro a b ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, y, s1, s2, hx, hy, rfl, -⟩ := bin_arm h
  obtain ⟨hx, -⟩ := boolOf_ok' hx
  obtain ⟨hy, -⟩ := boolOf_ok' hy
  cases hx; cases hy
  cases a <;> cases b <;> rfl

theorem char_cmp {op : Prim} {f : Char → Char → Bool} {g : Char → Char → Bool}
    (hbody : ∀ {ap : Val → List Val → EvalM Val} {a b : Val}, evalPrimArms ap op [a, b] =
      (do let x ← charOf a; let y ← charOf b; pure (Val.bool (f x y)) : EvalM Val))
    (hfg : ∀ a b, f a b = g a b) :
    ∀ (a b : Char) (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (v : Val),
      runM (evalPrim ap op [.char a, .char b]) p s = .ok (v, s') → v = .bool (g a b) := by
  intro a b ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  rw [hbody] at h
  obtain ⟨x, y, s1, s2, hx, hy, rfl, -⟩ := bin_arm h
  obtain ⟨hx, -⟩ := charOf_ok hx
  obtain ⟨hy, -⟩ := charOf_ok hy
  cases hx; cases hy
  rw [hfg]

theorem link_char_lt : PyLink .char_lt :=
  char_cmp (f := fun x y => decide (x < y)) (fun {_ _ _} => by unfold evalPrimArms; rfl)
    (fun _ _ => rfl)

theorem link_char_le : PyLink .char_le :=
  char_cmp (f := fun x y => decide (x ≤ y)) (fun {_ _ _} => by unfold evalPrimArms; rfl)
    (fun _ _ => rfl)

theorem link_char_to_nat : PyLink .char_to_nat := by
  intro a ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, s1, hx, rfl, -⟩ := un_arm h
  obtain ⟨hx, -⟩ := charOf_ok hx
  cases hx
  exact ⟨_, rfl, rfl⟩

theorem mapM_charOf_ok {p : Program} :
    ∀ {xs : List Val} {cs : List Char} {s s' : EvalState},
      runM (xs.mapM charOf) p s = .ok (cs, s') → cs.map Val.char = xs
  | [], cs, s, s', h => by
    simp only [List.mapM_nil] at h
    obtain ⟨rfl, -⟩ := runM_pure_ok' h
    rfl
  | x :: xs, cs, s, s', h => by
    simp only [List.mapM_cons] at h
    obtain ⟨c, s1, hc, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    obtain ⟨rs, s2, hrs, h3⟩ := runM_bind_inv _ _ _ _ _ _ h2
    obtain ⟨rfl, -⟩ := runM_pure_ok' h3
    obtain ⟨rfl, -⟩ := charOf_ok hc
    simp [mapM_charOf_ok hrs]

theorem link_option_map : PyLink .option_map := by
  intro ap p s s' f o v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨r, s1, hr, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  simp only [optOf] at hr
  obtain ⟨rfl, rfl⟩ := runM_pure_ok' hr
  cases r with
  | none =>
    obtain ⟨rfl, rfl⟩ := runM_pure_ok' h2
    exact ⟨none, rfl, rfl⟩
  | some x =>
    obtain ⟨y, s2, hy, h3⟩ := runM_bind_inv _ _ _ _ _ _ h2
    obtain ⟨rfl, rfl⟩ := runM_pure_ok' h3
    refine ⟨some y, ?_, rfl⟩
    simp only [rt_option_map, pyIsNone, Option.isNone_some, Bool.false_eq_true, ite_false]
    show runM (pyCall ap f [x] >>= fun y => pure (pySomeOpt y)) p s1 = _
    rw [Correctness.Eval.runM_bind_ok _ _ _ _ _ _ (by simpa [pyCall] using hy)]
    rfl

theorem link_list_range : PyLink .list_range := by
  intro n ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, s1, hx, rfl, -⟩ := un_arm h
  simp only [natOf] at hx
  obtain ⟨rfl, -⟩ := runM_pure_ok' hx
  simp [PySeq.val, rt_list_range, rt_list_of_eq, pyListOfIter, pyRange]

theorem link_string_to_list : PyLink .string_to_list := by
  intro a ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, s1, hx, rfl, -⟩ := un_arm h
  simp only [strOf] at hx
  obtain ⟨rfl, -⟩ := runM_pure_ok' hx
  simp [PySeq.val, rt_string_to_list, rt_list_of_eq, pyListOfIter, pyStrIter]

theorem link_string_of_list : PyLink .string_of_list := by
  intro sq ap p s s' v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨xs, s1, hxs, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  obtain ⟨cs, s2, hcs, h3⟩ := runM_bind_inv _ _ _ _ _ _ h2
  obtain ⟨rfl, -⟩ := runM_pure_ok' h3
  have hxs' : xs = pySeqItems sq := by
    cases sq <;> simp only [PySeq.val, listOf] at hxs <;> obtain ⟨rfl, -⟩ := runM_pure_ok' hxs <;>
      simp [pySeqItems, Correctness.Runtime.PyCons.iter_eq]
  subst hxs'
  refine ⟨cs, ?_, rfl⟩
  exact (mapM_charOf_ok hcs).symm

theorem pyLink_of_linked {op : Prim} (h : pyLinked op = true) : PyLink op := by
  cases op
  case nat_add => exact link_nat_add
  case nat_sub => exact link_nat_sub
  case nat_mul => exact link_nat_mul
  case nat_div => exact link_nat_div
  case nat_mod => exact link_nat_mod
  case nat_max => exact link_nat_max
  case nat_min => exact link_nat_min
  case nat_pow => exact link_nat_pow
  case nat_eq => exact link_nat_eq
  case nat_lt => exact link_nat_lt
  case nat_le => exact link_nat_le
  case int_add => exact link_int_add
  case int_sub => exact link_int_sub
  case int_mul => exact link_int_mul
  case int_div => exact link_int_div
  case int_mod => exact link_int_mod
  case int_eq => exact link_int_eq
  case int_lt => exact link_int_lt
  case int_le => exact link_int_le
  case int_neg => exact link_int_neg
  case int_of_nat => exact link_int_of_nat
  case int_to_nat => exact link_int_to_nat
  case int_nat_abs => exact link_int_nat_abs
  case bool_not => exact link_bool_not
  case bool_and => exact link_bool_and
  case bool_or => exact link_bool_or
  case string_append => exact link_string_append
  case string_eq => exact link_string_eq
  case char_eq => exact link_char_eq
  case prod_mk => exact link_prod_mk
  case prod_fst => exact link_prod_fst
  case prod_snd => exact link_prod_snd
  case list_nil => exact link_list_nil
  case list_cons => exact link_list_cons
  case list_length => exact link_list_length
  case list_is_empty => exact link_list_is_empty
  case option_none => exact link_option_none
  case map_empty => exact link_map_empty
  case option_some => exact link_option_some
  case option_is_some => exact link_option_is_some
  case option_is_none => exact link_option_is_none
  case option_get_d => exact link_option_get_d
  case list_foldl => exact link_list_foldl
  case list_map => exact link_list_map
  case bool_eq => exact link_bool_eq
  case char_lt => exact link_char_lt
  case char_le => exact link_char_le
  case char_to_nat => exact link_char_to_nat
  case option_map => exact link_option_map
  case list_range => exact link_list_range
  case string_to_list => exact link_string_to_list
  case string_of_list => exact link_string_of_list
  all_goals simp [pyLinked, pyLinkedPrims] at h

end Correctness.EndToEnd.Py

/-- info: 'Correctness.EndToEnd.Py.pyCoerceLink' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.EndToEnd.Py.pyCoerceLink

/-- info: 'Correctness.EndToEnd.Py.pyLink_of_linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Correctness.EndToEnd.Py.pyLink_of_linked
