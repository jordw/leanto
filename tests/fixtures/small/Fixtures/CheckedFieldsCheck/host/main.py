from collections.abc import Callable
from typing import Any

from genpy.tests.fixtures.small.fixtures.checked_fields import (
    Action, ActionLog, ActionPay, ActionStop, Board, Box, CrateEmpty, CrateFull, CrateLists, Event, EventAdd, EventGrid, EventNone, EventRows, Grid, Order, Rope, RopeLeaf, RopeNode, Tray,
    count, flip, letters, next, paid, score, size, step, steps, sum, total, turn, weigh, weigh_all,
    weigh_crate, weight)


def refused(what: str, f: Callable[[], object]) -> None:
    try:
        f()
    except (TypeError, ValueError):
        return
    raise SystemExit(f"not refused: {what}")


def main() -> None:
    print(f"{total(Order((1000, 500), ('a',)))} {total(Order((), ()))}")
    actions: tuple[Action, ...] = (ActionPay((1, 2)), ActionStop(), ActionLog((5,)))
    print(f"{size(ActionPay((1, 2)))} {size(ActionLog((3, 4)))} {size(ActionStop())} {paid(actions)}")
    grid = Grid((1, 2, 3), 4)
    print(f"{step(grid).at} {steps(grid, 1000).at} {sum(grid)} {sum(steps(grid, 10))}")
    add: Event = EventAdd((1, 2), (7,))
    print(f"{weigh(add)} {weigh(next(add))} {weigh(next(EventRows(((5, 6), ()))))} {weigh(next(EventGrid(grid)))}")
    print(weigh_all((EventNone(), EventGrid(grid), EventRows(((), (1,))), EventAdd((9,), ()))))
    print(f"{score(Board((grid, step(grid)), (1, 1), (3, (8,)), grid))} {score(Board((), None, (0, ()), None))}")
    print(f"{count(Box(1, (2, 3)))} {letters(Box('abc', ('d',)))}")
    print(f"{weigh_crate(CrateFull((1, 2), 'abc'))} {weigh_crate(CrateLists((4, 5)))} {weigh_crate(CrateEmpty())} {turn(Tray((7, 8), 1)).turn}")
    rope: Rope = RopeNode(RopeLeaf((1, 2)), RopeLeaf(()))
    print(weight(flip(rope)))

    bads: tuple[Any, ...] = (-1, 1.0, None, "1", True)
    for bad in bads:
        at = f"with {bad!r}"
        xs: Any = (1, bad, 2)
        refused(f"Order.items {at}", lambda: Order(xs, ()))
        refused(f"Action.Pay {at}", lambda: ActionPay(xs))
        refused(f"Action.Log {at}", lambda: ActionLog(xs))
        refused(f"Grid {at}: step", lambda: step(Grid(xs, 0)))
        refused(f"Grid {at}: sum", lambda: sum(Grid(xs, 0)))
        refused(f"Event.Add.codes {at}", lambda: weigh(EventAdd(xs, ())))
        refused(f"Event.Add.more {at}", lambda: next(EventAdd((), xs)))
        refused(f"Event.Rows {at}", lambda: weigh(EventRows(((), xs))))
        refused(f"Event.Grid {at}", lambda: weigh(EventGrid(Grid(xs, 0))))
        refused(f"an array of Event {at}", lambda: weigh_all((EventNone(), EventAdd(xs, ()))))
        refused(f"Board.grids {at}", lambda: score(Board((Grid(xs, 0),), None, (0, ()), None)))
        refused(f"Board.best {at}", lambda: score(Board((), xs, (0, ()), None)))
        refused(f"Board.pair {at}", lambda: score(Board((), None, (0, xs), None)))
        refused(f"Board.last {at}", lambda: score(Board((), None, (0, ()), Grid(xs, 0))))
        refused(f"Box.many {at}", lambda: count(Box(1, xs)))
        refused(f"Box.value {at}", lambda: count(Box(bad, ())))
        refused(f"Crate.full {at}", lambda: weigh_crate(CrateFull(xs, "")))
        refused(f"Crate.lists {at}", lambda: weigh_crate(CrateLists(xs)))
        refused(f"Tray {at}", lambda: turn(Tray(xs, 0)))
        refused(f"Rope {at}", lambda: weight(RopeLeaf(xs)))
    ones: Any = (1,)
    refused("Order.notes", lambda: Order((), ones))
    refused("Box of strings", lambda: letters(Box("a", ones)))


if __name__ == "__main__":
    main()
