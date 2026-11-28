"""Edge cases (Examples/EdgeClosures.lean, generated into tests/py/edge_gen): closures
created in a loop, and the Lean semantics of plan.md §3.4 on extreme inputs.
Every expected value is Lean's own `#eval` of the same function."""

from edge_gen.examples import edge_closures as E


def test_closures_created_in_a_loop_keep_their_own_iteration_s_values() -> None:
    # #eval applyAll (addersOf [1, 2, 3] []) 10 = [13, 12, 11]
    assert E.apply_all(E.adders_of((1, 2, 3), ()), 10) == (13, 12, 11)
    # #eval applyAll (pickersOf [1, 5, 3] []) 4 = [10, 10, 6]
    assert E.apply_all(E.pickers_of((1, 5, 3), ()), 4) == (10, 10, 6)


def test_int_division_is_euclidean_and_zero_safe() -> None:
    pairs = [(-7, 2), (7, -2), (-7, -2), (-6, 3), (-1, 5), (1, -5), (-5, 0), (0, -3), (-10, 3), (10, -3)]
    assert [E.int_div_mod(a, b) for a, b in pairs] == \
        [(-4, 1), (-3, 1), (4, 1), (-2, 0), (-1, 4), (0, 1), (0, -5), (0, 0), (-4, 2), (-3, 1)]


def test_nat_subtraction_truncates_and_division_by_zero_is_zero() -> None:
    assert [E.nat_ops(3, 5), E.nat_ops(5, 0), E.nat_ops(0, 0), E.nat_ops(17, 5)] == \
        [(0, (0, 3)), (5, (0, 5)), (0, (0, 0)), (12, (3, 2))]


def test_uint_n_wraps_and_shifts_modulo_the_width() -> None:
    assert [E.shifts64(1, 63), E.shifts64(1, 64), E.shifts64(3, 65), E.shifts64(2**64 - 1, 130)] == \
        [(9223372036854775808, 0), (1, 1), (6, 1), (18446744073709551612, 4611686018427387903)]
    assert [E.ops8(1, 9), E.ops8(3, 5), E.ops8(200, 3), E.ops8(0, 0)] == \
        [(2, (248, (9, 254))), (96, (254, (15, 252))), (64, (197, (88, 55))), (0, (0, (0, 255)))]


def test_string_length_counts_code_points() -> None:
    assert [E.str_len(s) for s in ["", "é", "👍é", "🇫🇷", "é"]] == [0, 1, 2, 2, 2]
