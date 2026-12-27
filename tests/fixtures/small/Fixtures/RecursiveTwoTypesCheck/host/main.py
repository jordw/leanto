import timeit
from typing import Any, Callable

from .tests.fixtures.small.fixtures import recursive_two_types as two

Leaf, Node, Wood, Rose = two.TreeLeaf, two.TreeNode, two.Wood, two.Rose
Here, Step, HereCore, StepCore = two.PathHere, two.PathStep, two.PathCoreHere, two.PathCoreStep
leaf: Any = Leaf()
here: Any = HereCore()


def refused(what: str, f: Callable[[], object]) -> None:
    try:
        f()
    except (TypeError, ValueError) as e:
        assert "expected" in str(e), f"{what}: not leanto's own error: {e}"
        return
    raise AssertionError(f"not refused: {what}")


print(two.sum_tree(Node(Node(leaf, 7, leaf), 3, leaf)))
print(two.join_tree(Node(Node(leaf, "a", leaf), "b", leaf)))
print(two.sum_all((Node(leaf, 4, leaf), leaf, Node(leaf, 5, leaf))))
print(two.sum_wood(Wood("oak", Node(leaf, 6, leaf), (1,))))
print(two.join_wood(Wood("oak", Node(leaf, "s", leaf), (1,))))
print(two.ring(Wood("oak", leaf, (8, 9)), 1))
last: Any = two.PageLast()
print(two.more_number(two.PageSheet(last, 1, (5, 6), (7, 8)), 1), two.more_text(two.PageSheet(last, "k", ("a", "b"), ()), 1))
print(two.root_ring(Node(leaf, Wood("oak", leaf, (8, 9)), leaf), 1))
lit: Any = two.ExprLit("a")
print(two.expr_number(two.ExprLit(4)), two.expr_text(two.ExprAdd(lit, lit)), two.bin_number(two.BinTip((3, 4)), 1), two.bin_text(two.BinOne("x", two.BinTip(()))))
print(two.shelf_size(two.Shelf((None, leaf), 2)))
print(two.root_number(Rose(1, (Rose(2, ()),))), two.root_text(Rose("r", (Rose("s", ()),))))
print(two.first_number(StepCore(3, here)), two.first_text(StepCore("t", here)), two.first_length(Step((1, 2), Here())))

for bad in ("x", None, -1, 1.5, True):
    tree: Any = Node(leaf, bad, leaf)
    refused(f"sum_tree {bad!r}", lambda tree=tree: two.sum_tree(tree))
    refused(f"root_number {bad!r}", lambda bad=bad: two.root_number(Rose(bad, ())))
    refused(f"first_number {bad!r}", lambda bad=bad: two.first_number(StepCore(bad, here)))
    refused(f"more_number {bad!r}", lambda bad=bad: two.more_number(two.PageSheet(last, bad, (), ()), 0))
    refused(f"sum_wood {bad!r}", lambda tree=tree: two.sum_wood(Wood("oak", tree, ())))
for bad in (3, None, "\ud800"):
    tree = Node(leaf, bad, leaf)
    refused(f"join_tree {bad!r}", lambda tree=tree: two.join_tree(tree))
    refused(f"root_text {bad!r}", lambda bad=bad: two.root_text(Rose(bad, ())))
    refused(f"first_text {bad!r}", lambda bad=bad: two.first_text(StepCore(bad, here)))
    refused(f"join_wood {bad!r}", lambda tree=tree: two.join_wood(Wood("oak", tree, ())))

# what a value is made of is looked at where it is made, whichever type it is for
class Fake:
    l, key, r = leaf, 40, leaf


for child in ("junk", None, Fake(), Rose(1, ())):
    c: Any = child
    refused(f"Node {child!r}", lambda c=c: Node(c, 1, leaf))
    refused(f"Node, right {child!r}", lambda c=c: Node(leaf, "x", c))
    refused(f"Wood {child!r}", lambda c=c: Wood("oak", c, ()))
    refused(f"Rose {child!r}", lambda c=c: Rose(1, (c,)) if not isinstance(c, Rose) else Rose(1, [c]))  # type: ignore[arg-type]
    refused(f"Step {child!r}", lambda c=c: StepCore(1, c))
refused("Wood, rings", lambda: Wood("oak", leaf, (1, -1)))

# and an array inside of one isn't gone through again by each function
many = tuple(range(1_000_000))
big: Any = Wood("oak", leaf, many)
two_tip: Any = two.BinTip(many)
page: Any = two.PageSheet(last, 1, many, many)
tree = Node(leaf, big, leaf)
calls: list[Callable[[], object]] = [lambda: two.ring(big, 5), lambda: two.bin_number(two_tip, 5), lambda: two.more_number(page, 5), lambda: two.root_ring(tree, 5)]
for i, call in enumerate(calls):
    assert min(timeit.repeat(call, number=20, repeat=5)) < 0.005, f"call {i} goes through the array"
