"""Type classes (Fixtures/Classes.lean; port of tests/ts/classes.test.ts):
dictionaries for user instances and generic functions, native code for
builtin instances."""

from gen.fixtures import classes as C
from gen.init.prelude import BEq


def test_derived_beq_on_a_structure() -> None:
    assert C.same_amount(C.Money(cents=5), C.Money(cents=5)) is True
    assert C.same_amount(C.Money(cents=5), C.Money(cents=6)) is False


def test_generic_function_with_a_beq_dictionary() -> None:
    ms = tuple(C.Money(cents=c) for c in (1, 2, 1))
    assert C.count_money(C.Money(cents=1), ms) == 2
    assert C.count_nat(3, (3, 3, 4)) == 2
    # callers from Python pass the dictionary themselves
    eq: BEq[str] = BEq(beq=lambda a, b: a == b)
    assert C.count_eq(eq, "x", ("x", "y", "x")) == 2


def test_builtin_instances_map_to_native_code() -> None:
    assert C.total((1, 2, 3)) == 6
    assert C.total(()) == 0
    assert C.totals((1, 2)) == (6, (0, 2, 4))
    assert C.has_sku(("a", "b"), "b") is True
    assert C.has_sku(("a", "b"), "c") is False
    assert C.larger(3, 7) == 7
    assert [C.order(1, 2), C.order(2, 2), C.order(3, 2)] == ["lt", "eq", "gt"]
