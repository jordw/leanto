"""Library coverage (Examples/Lib.lean; port of tests/ts/lib.test.ts): native
mappings and library functions translated from their Lean definitions."""

from gen.examples import lib as L
from gen.examples import spike as S

ORDERS = (
    L.Order(id="a", cents=100, paid=True),
    L.Order(id="b", cents=250, paid=False),
    L.Order(id="c", cents=40, paid=False),
)


def test_filter_fold_all_is_empty() -> None:
    assert L.unpaid_total(ORDERS) == 290
    assert L.all_paid(ORDERS) is False
    assert L.all_paid(()) is False
    assert L.all_paid((ORDERS[0],)) is True


def test_find_head_option_map_get_d() -> None:
    assert L.cents_of(ORDERS, "b") == 250
    assert L.cents_of(ORDERS, "zz") == 0
    assert L.first_id(ORDERS) == "a"
    assert L.first_id(()) == "none"


def test_get_last_option_bind_zip_with_partition_to_string() -> None:
    assert L.last_cents(ORDERS) is None
    assert L.last_cents((ORDERS[0],)) == 100
    assert L.last_cents(()) is None
    assert L.pair_sums((1, 2, 3), (10, 20)) == (11, 22)
    assert L.split(ORDERS) == ((ORDERS[0],), (ORDERS[1], ORDERS[2]))
    assert L.label(42) == "#42"


def test_cursor_offsets_a_tail_of_a_tail() -> None:
    assert S.pair_products((1, 2, 3, 4, 5), 0) == 14
    assert S.last_or(9, ()) == 9
    assert S.last_or(9, (1, 2, 3)) == 3
    assert S.last_or(0, tuple(range(1_000_000))) == 999_999


def test_partial_application_and_functions_returning_functions() -> None:
    assert L.doubled((1, 2)) == (2, 4)
    assert L.add_one_to((1, 2)) == (2, 3)
    assert L.three() == 3
