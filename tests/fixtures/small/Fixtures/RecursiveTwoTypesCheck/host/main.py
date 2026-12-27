from typing import Any, Callable

from .tests.fixtures.small.fixtures import recursive_two_types as two

Leaf, Node, Wood = two.TreeLeaf, two.TreeNode, two.Wood
leaf: Any = Leaf()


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
print(two.sum_wood(Wood("oak", Node(leaf, 6, leaf))))
print(two.join_wood(Wood("oak", Node(leaf, "s", leaf))))

for bad in ("x", None, -1, 1.5, True):
    tree: Any = Node(leaf, bad, leaf)
    refused(f"sum_tree {bad!r}", lambda tree=tree: two.sum_tree(tree))
    refused(f"sum_all {bad!r}", lambda tree=tree: two.sum_all((leaf, tree)))
    refused(f"sum_wood {bad!r}", lambda tree=tree: two.sum_wood(Wood("oak", tree)))
for bad in (3, None, "\ud800"):
    tree = Node(leaf, bad, leaf)
    refused(f"join_tree {bad!r}", lambda tree=tree: two.join_tree(tree))
    refused(f"join_wood {bad!r}", lambda tree=tree: two.join_wood(Wood("oak", tree)))
