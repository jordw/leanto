"""What generated Python calls.

`pyop` (Leanto/Backend/Python/PyOps.lean) says what each function does, and is proved equal to
the operation of Leanto/Core/Core.lean.
"""
# The checks at the end look into values of any type.
# pyright: reportUnknownVariableType=false
# This is the text that was proved, which a linter's changes would not be.
# ruff: noqa
from __future__ import annotations

from collections.abc import Callable, Iterable
from dataclasses import dataclass, fields
from typing import Any, dataclass_transform, override

# A list: `None` is empty, `(head, tail)` is not.
type List[A] = tuple[A, List[A]] | None


@dataclass_transform(frozen_default=True)
def record[T](cls: type[T]) -> type[T]:
    """A class of values with fields.

    Type checkers refuse to change a field. Python itself does not: making a
    frozen object takes four times as long.
    """
    return dataclass(slots=True, unsafe_hash=True)(cls)


@record
class Some[A]:
    """An optional value that is there, when the value itself can be `None`."""

    val: A


class Checked:
    """A place for what `bad_map` remembers, which no constructor sets."""

    __slots__ = ("passed",)

    def __init__(self) -> None:
        self.passed = ""

    @override
    def __reduce__(self) -> Any:
        # a copy, and what is read from a file, is checked again
        return type(self), tuple(getattr(self, f.name) for f in fields(self))  # type: ignore[arg-type]


@record
class Node[K, V](Checked):
    """A map that is not empty, a balanced tree."""

    size: int
    key: K
    val: V
    left: Map[K, V]
    right: Map[K, V]


# A map: `None` is empty.
type Map[K, V] = Node[K, V] | None


@record
class Set[A]:
    """A set: a map's keys, in order."""

    tree: Map[A, bool]


def nat_sub(a: int, b: int) -> int:
    return a - b if a > b else 0


def nat_div(a: int, b: int) -> int:
    return 0 if b == 0 else a // b


def nat_mod(a: int, b: int) -> int:
    return a if b == 0 else a % b


def int_div(a: int, b: int) -> int:
    """The remainder is never negative. By zero: zero."""
    if b == 0:
        return 0
    q = a // b  # floors
    return q if a - b * q >= 0 else q + 1  # only when b < 0 is the floored remainder negative


def int_mod(a: int, b: int) -> int:
    """By zero: the dividend."""
    return a if b == 0 else a % abs(b)


def int_to_nat(a: int) -> int:
    return a if a > 0 else 0


def nat_repr(n: int) -> str:
    try:
        return str(n)
    except ValueError:  # Python refuses numbers of more than 4,300 digits: halve them
        half = n.bit_length() * 3 // 20
        a, b = divmod(n, 10**half)
        return nat_repr(a) + nat_repr(b).rjust(half, "0")


def chars(s: str) -> List[int]:
    """A string's characters, as numbers."""
    r: List[int] = None
    for c in reversed(s):
        r = (ord(c), r)
    return r


def string(l: List[int]) -> str:
    return "".join(map(chr, array(l)))


def char_of_nat(n: int) -> int:
    """Not a character: the character 0."""
    return n if n < 0xD800 or 0xDFFF < n <= 0x10FFFF else 0


def arr_set[A](xs: tuple[A, ...], i: int, x: A) -> tuple[A, ...]:
    r = list(xs)
    r[i] = x
    return tuple(r)


def push[A](xs: tuple[A, ...], x: A) -> tuple[A, ...]:
    return (*xs, x)


def array[A](l: List[A]) -> tuple[A, ...]:
    """A list as a tuple."""
    r: list[A] = []
    while l is not None:
        r.append(l[0])
        l = l[1]
    return tuple(r)


def list_of[A](xs: Iterable[A]) -> List[A]:
    """A tuple, or anything that has elements, as a list."""
    r: List[A] = None
    for x in reversed(tuple(xs)):
        r = (x, r)
    return r


def reverse[A](l: List[A]) -> List[A]:
    r: List[A] = None
    while l is not None:
        r = (l[0], r)
        l = l[1]
    return r


def reverse_onto[A](l: List[A], rest: List[A]) -> List[A]:
    """`l` backwards, then `rest`."""
    while l is not None:
        rest = (l[0], rest)
        l = l[1]
    return rest


# Checks of what other code passes in: whether `x` is not what it should be.


def untyped(x: object) -> Any:
    """`x`, for a check of what a type parameter stands for."""
    return x


def bad_str(x: object) -> bool:
    if type(x) is not str:
        return True
    if x.isascii():
        return False
    try:
        x.encode()
    except UnicodeEncodeError:  # half of a surrogate pair
        return True
    return False


def bad_char(x: object) -> bool:
    return type(x) is not int or x < 0 or char_of_nat(x) != x


def bad_nats(x: Any) -> bool:
    return bad_types(x, int) or (len(x) > 0 and min(x) < 0)


def bad_types(x: Any, *types: type) -> bool:
    """Not a tuple of values of these types."""
    if type(x) is not tuple:
        return True
    xs: tuple[Any, ...] = x
    return not set(map(type, xs)) <= set(types)


def bad_array(x: Any, bad: Callable[[Any], bool]) -> bool:
    if type(x) is not tuple:
        return True
    xs: tuple[Any, ...] = x
    return any(map(bad, xs))


def bad_list[A](x: List[A] | None, bad: Callable[[A], bool]) -> bool:
    while x is not None:
        if type(x) is not tuple:
            return True
        cell: tuple[Any, ...] = x
        if len(cell) != 2 or bad(cell[0]):
            return True
        x = cell[1]
    return False


def bad_map(x: Any, bad: Callable[[Any], bool], type_: str) -> bool:
    """Not a map, each node of which `bad` lets pass.

    A node that has passed as one of the type `type_`, with all below it, is not looked at again:
    a map that differs from another in an entry has most of its nodes.
    """
    todo: list[Any] = [x]
    new: list[Node[Any, Any]] = []
    while todo:
        v = todo.pop()
        if v is None:
            continue
        if type(v) is not Node:
            return True
        n: Node[Any, Any] = v
        if getattr(n, "passed", None) == type_:
            continue
        if bad(n):
            return True
        new.append(n)
        todo += (n.left, n.right)
    for n in new:  # only now: one below may have been bad
        n.passed = type_
    return False


def refused(place: str, want: str, x: object) -> Exception:
    error = ValueError if type(x) in (int, str) else TypeError
    return error(f"{place}: expected {want}, got {type(x).__name__}: {ascii(x)[:80]}")


def from_host[A](place: str, x: object, f: Callable[[], A]) -> A:
    """An argument in the host's form (tuples for lists, the host records),
    converted by `f`, or refused where it has another form."""
    try:
        return f()
    except (TypeError, AttributeError, KeyError, IndexError):
        raise refused(place, "a value of the argument's type", x) from None


def list_of_map[A, B](xs: Iterable[A], f: Callable[[A], B]) -> List[B]:
    """As `list_of`, with each element mapped by `f` (boundary conversions)."""
    r: List[B] = None
    for x in reversed(tuple(xs)):
        r = (f(x), r)
    return r


def tuple_of_list_map[A, B](xs: List[A], f: Callable[[A], B]) -> tuple[B, ...]:
    """A list's elements mapped by `f`, as a tuple (boundary conversions)."""
    r: list[B] = []
    while xs is not None:
        r.append(f(xs[0]))
        xs = xs[1]
    return tuple(r)


def host_result[A](v: A, bad: Callable[[Any], bool], want: str) -> A:
    """What a host function returned, refused where it is not of the type it should be."""
    if bad(v):
        raise refused("a callback's result", want, v)
    return v
