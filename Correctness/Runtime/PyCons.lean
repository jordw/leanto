/-!
# `runtime/py/leanto_rt/__init__.py`: the conversions at the boundary of generated Python

Inside generated code a Lean `List` is a chain of the runtime's cons cells and an `Option`
is `Some(v)` or `None` (runtime/py/leanto_rt/__init__.py, "Lists and options"); host code
passes and receives tuples and `T | None` (boxed in `Some` where `T` can be `None`). An
exported function converts its arguments in and its result out (`Python.convFn`, built from
the runtime's `list_of`, `tuple_of`, `list_of_map`, `tuple_of_map` and the option forms
below). This file transcribes them and proves that the conversions in and out are inverse
to each other, as Correctness/Runtime/TSCons.lean does for TypeScript.

Host models (the `-- model:` definitions, the Python reference):
* a chain of `Cons` cells ending in `NIL` is the Lean list of its heads, in order; a tuple
  is the list of its items;
* a host value of type `T | None` where no value of `T` is `None` is an `Option`: `None` is
  `none`; inside generated code `Some(v)` is `some v` and `None` is `none`;
* `reversed(t)` visits a tuple's items from the last; `tuple(it)` and `[f(x) for x in it]`
  collect what iterating `it` yields, in order.
-/

namespace Correctness.Runtime.PyCons

/-! ## Host model (the Python reference) -/

-- model: `for x in reversed(t)` over a tuple visits its items from the last to the first
-- (Python reference, built-in `reversed`).
def pyReversed (t : List α) : List α := t.reverse

-- model: `tuple(it)` is the tuple of the items iterating `it` yields, in order, and
-- `[f(x) for x in it]` the list of `f` of each (Python reference, built-in `tuple`, "List
-- displays": comprehensions).
def pyTuple (it : List α) : List α := it
def pyComp (it : List α) (f : α → β) : List β := it.map f

/-! ## The cells -/

/- source: runtime/py/leanto_rt/__init__.py
NIL: Final = Nil()
-/
/- source: runtime/py/leanto_rt/__init__.py
        def __init__(self, head, tail):
            self.head = head
            self.tail = tail
-/
-- model: `NIL` is the chain of no cells and `Cons(h, t)` the cell whose `head` is `h` and
-- whose `tail` is the chain `t` (the runtime's classes, quoted above; `__slots__`, and
-- nothing assigns a cell's fields after `__init__`): a chain is the list of its heads.
def nil : List α := []
def cons (h : α) (t : List α) : List α := h :: t

/- source: runtime/py/leanto_rt/__init__.py
    def __iter__(self) -> Iterator[A]:
        xs: List[A] = self
        while isinstance(xs, Cons):
            yield xs.head
            xs = xs.tail
-/
/- source: runtime/py/leanto_rt/__init__.py
    def __iter__(self) -> Iterator[Never]:
        return iter(())
-/
/-- Iterating a chain (`Cons.__iter__`, `Nil.__iter__`): the heads, cell by cell. -/
def iterLoop : List α → List α → List α
  | out, [] => out
  | out, h :: t => iterLoop (out ++ [h]) t
def iter (xs : List α) : List α := iterLoop [] xs

theorem iterLoop_eq : ∀ (out xs : List α), iterLoop out xs = out ++ xs
  | out, [] => by simp [iterLoop]
  | out, h :: t => by simp [iterLoop, iterLoop_eq _ t]

theorem iter_eq (xs : List α) : iter xs = xs := by simp [iter, iterLoop_eq]

/-! ## Lists -/

/- source: runtime/py/leanto_rt/__init__.py
def list_of[A](xs: Iterable[A]) -> List[A]:
    """The list of the elements of `xs`, in order (a tuple, a list, a map's keys)."""
    out: List[A] = NIL
    for x in reversed(xs if isinstance(xs, (tuple, list)) else list(xs)):
        out = Cons(x, out)
    return out
-/
/-- `list_of(t)` of a tuple: a cell for each item, from the last. -/
def listOf (t : List α) : List α := (pyReversed t).foldl (fun out x => cons x out) nil

/- source: runtime/py/leanto_rt/__init__.py
def tuple_of[A](xs: List[A]) -> tuple[A, ...]:
    """The elements of a list, as a tuple (host code's form)."""
    return tuple(xs)
-/
def tupleOf (xs : List α) : List α := pyTuple (iter xs)

/- source: runtime/py/leanto_rt/__init__.py
def list_of_map[A, B](xs: Iterable[A], f: Callable[[A], B]) -> List[B]:
    """The list of `f` of each element of `xs` (a boundary conversion)."""
    return list_of([f(x) for x in xs])
-/
def listOfMap (t : List α) (f : α → β) : List β := listOf (pyComp t f)

/- source: runtime/py/leanto_rt/__init__.py
def tuple_of_map[A, B](xs: Iterable[A], f: Callable[[A], B]) -> tuple[B, ...]:
    """`f` of each element of `xs`, as a tuple (a boundary conversion)."""
    return tuple([f(x) for x in xs])
-/
/-- `tuple_of_map(xs, f)`, of a chain (a `List` going out) or of a tuple (an `Array`'s
elements converted either way). -/
def tupleOfMapChain (xs : List α) (f : α → β) : List β := pyTuple (pyComp (iter xs) f)
def tupleOfMapTuple (t : List α) (f : α → β) : List β := pyTuple (pyComp t f)

theorem listOf_eq (t : List α) : listOf t = t := by
  unfold listOf pyReversed nil cons
  rw [List.foldl_reverse]
  induction t with
  | nil => rfl
  | cons x t ih => simp [ih]

theorem tupleOf_eq (xs : List α) : tupleOf xs = xs := by simp [tupleOf, pyTuple, iter_eq]

theorem listOfMap_eq (t : List α) (f : α → β) : listOfMap t f = t.map f := by
  simp [listOfMap, listOf_eq, pyComp]

theorem tupleOfMapChain_eq (xs : List α) (f : α → β) : tupleOfMapChain xs f = xs.map f := by
  simp [tupleOfMapChain, pyTuple, pyComp, iter_eq]

theorem tupleOfMapTuple_eq (t : List α) (f : α → β) : tupleOfMapTuple t f = t.map f := by
  simp [tupleOfMapTuple, pyTuple, pyComp]

/-- **A `List` in and out**: `tuple_of(list_of(t)) = t` and `list_of(tuple_of(xs)) = xs`;
and the elements' conversions, when they are inverse, give inverse list conversions. -/
theorem tupleOf_listOf (t : List α) : tupleOf (listOf t) = t := by rw [tupleOf_eq, listOf_eq]
theorem listOf_tupleOf (xs : List α) : listOf (tupleOf xs) = xs := by rw [listOf_eq, tupleOf_eq]

theorem tupleOfMap_listOfMap (t : List α) (f : α → β) (g : β → α) (hgf : ∀ a, g (f a) = a) :
    tupleOfMapChain (listOfMap t f) g = t := by
  rw [tupleOfMapChain_eq, listOfMap_eq, List.map_map]
  conv => rhs; rw [← List.map_id t]
  exact List.map_congr_left fun a _ => hgf a

theorem listOfMap_tupleOfMap (xs : List β) (f : β → α) (g : α → β) (hgf : ∀ a, g (f a) = a) :
    listOfMap (tupleOfMapChain xs f) g = xs := by
  rw [listOfMap_eq, tupleOfMapChain_eq, List.map_map]
  conv => rhs; rw [← List.map_id xs]
  exact List.map_congr_left fun a _ => hgf a

/-- **An `Array`** whose elements convert: `tuple_of_map` both ways. -/
theorem tupleOfMap_tupleOfMap (t : List α) (f : α → β) (g : β → α) (hgf : ∀ a, g (f a) = a) :
    tupleOfMapTuple (tupleOfMapTuple t f) g = t := by
  rw [tupleOfMapTuple_eq, tupleOfMapTuple_eq, List.map_map]
  conv => rhs; rw [← List.map_id t]
  exact List.map_congr_left fun a _ => hgf a

/-! ## Options

The forms `Python.convFn` writes for an `Option` (its `.option` arm): of a `T` that is never
`None`, in `return None if v is None else rt.Some(v)` (or `rt.Some(f(v))`) and out
`return None if v is None else v.value` (or `f(v.value)`); of a `T` that can be `None`
(host code boxes it in `Some` too), `return v` both ways or, converting the value,
`return None if v is None else rt.Some(f(v.value))`. -/

-- model: `None if v is None else e` is `None` when `v` is `None` and `e` otherwise; `Some(x)`
-- is `some x` and `o.value` of `Some(x)` is `x` (Python reference, "Conditional expressions",
-- "Identity comparisons"; the runtime's `Some`, a frozen dataclass whose one field is
-- `value`). A host `T | None` with no `None` in `T` is the `Option` it is a value of.
def optIn (f : α → β) : Option α → Option β
  | none => none
  | some x => some (f x)
def optOut (f : α → β) : Option α → Option β
  | none => none
  | some x => some (f x)
def boxed (f : α → β) : Option α → Option β
  | none => none
  | some x => some (f x)

theorem optOut_optIn (o : Option α) (f : α → β) (g : β → α) (hgf : ∀ a, g (f a) = a) :
    optOut g (optIn f o) = o := by
  cases o <;> simp [optIn, optOut, hgf]

theorem optIn_optOut (o : Option α) (f : α → β) (g : β → α) (hgf : ∀ a, g (f a) = a) :
    optIn g (optOut f o) = o := by
  cases o <;> simp [optIn, optOut, hgf]

theorem boxed_boxed (o : Option α) (f : α → β) (g : β → α) (hgf : ∀ a, g (f a) = a) :
    boxed g (boxed f o) = o := by
  cases o <;> simp [boxed, hgf]

end Correctness.Runtime.PyCons
