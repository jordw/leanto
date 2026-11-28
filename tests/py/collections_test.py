"""Std.HashMap and Array library functions (Fixtures/Collections.lean; port of
tests/ts/collections.test.ts). Expected values are Lean's own (`#eval`)."""

from gen.fixtures import collections as C


def test_hash_map_insert_get_d_get_on_a_native_map() -> None:
    assert C.count_of(("a", "b", "a", "c", "a"), "a") == 3
    assert C.count_of(("a", "b"), "z") == 0
    assert C.lookup(C.of_pairs(((1, 10), (2, 20), (1, 11))), 1) == 11
    assert C.lookup(C.of_pairs(((1, 10),)), 3) is None
    assert C.lookup_or(C.of_pairs(((1, 10),)), 1) == 10
    assert C.lookup_or(C.of_pairs(((1, 10),)), 2) == 0
    # keys compare by value
    assert C.tally(("x",)).get("x") == 1
    assert C.of_pairs(((5, 1),)).get(int("5")) == 1


def test_hash_map_erase_insert_if_new_modify_alter_size_contains_is_empty() -> None:
    m = C.of_pairs(((1, 1), (2, 2), (3, 3), (4, 4), (5, 5)))
    assert C.edit(m) == (4, (False, 107))
    assert C.edit(C.of_pairs(())) == (2, (False, 90))
    # updates never modify their argument
    assert len(m) == 5
    assert m.get(1) == 1


def test_array_functions_with_start_stop_ranges() -> None:
    assert C.sum_range((1, 2, 3, 4, 5), 1, 3) == 5
    assert C.sum_range((1, 2, 3, 4, 5), 2, 99) == 12
    assert C.sum_range((1, 2, 3), 3, 1) == 0
    assert C.sum_all((1, 2, 3)) == 6
    assert [C.all_pos((0, 1, 2), 1, 3), C.all_pos((0, 1, 2), 0, 3)] == [True, False]
    assert [C.any_big((10, 1, 2), 1, 9), C.any_big((1, 10), 0, 1), C.any_big((1, 10), 0, 2)] == \
        [False, False, True]
    assert C.evens((1, 2, 3, 4, 6), 1, 4) == (2, 4)
    assert C.slice_((1, 2, 3, 4), 1, 3) == (2, 3)
    assert C.slice_((1, 2, 3), 2, 1) == ()
    assert C.slice_((1, 2, 3), 1, 10) == (2, 3)


def test_array_modify_erase_idx_bang_back_get_d() -> None:
    assert C.bump((1, 2), 1) == (1, 3)
    assert C.bump((1, 2), 5) == (1, 2)
    assert C.drop_at((1, 2, 3), 1) == (1, 3)
    # out of range Lean panics and returns `default`
    assert C.drop_at((1, 2, 3), 7) == ()
    assert C.last_of((1, 2, 3)) == 3
    assert C.last_of(()) is None
    assert [C.get_or((1,), 0), C.get_or((1,), 4)] == [1, 99]


def test_list_merge_sort_stable_and_leans_algorithm_for_orders_that_are_not_total() -> None:
    assert C.sort_desc((3, 1, 4, 1, 5, 9, 2, 6)) == (9, 6, 5, 4, 3, 2, 1, 1)
    assert C.sort_by_key(((2, "a"), (1, "b"), (2, "c"), (1, "d"))) == ((1, "b"), (1, "d"), (2, "a"), (2, "c"))
    assert C.sort_strict(((2, "a"), (1, "b"), (2, "c"), (1, "d"), (2, "e"))) == \
        ((1, "d"), (1, "b"), (2, "e"), (2, "c"), (2, "a"))
