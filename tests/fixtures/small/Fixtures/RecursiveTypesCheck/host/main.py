from genpy.tests.fixtures.small.fixtures.recursive_types import (
    Named, PathDone, PathStep, Query, QueryBoth, QueryTags, Rule, RuleAbove, RuleAnd, RuleNot, RuleOr, RuleRole, Tree, TreeLeaf, Who,
    allows, depth, first, insert, last, names, same, simplify, sum, swap, text)


def keys(t: Tree[int]) -> list[int]:
    return [] if isinstance(t, TreeLeaf) else [*keys(t.left), t.key, *keys(t.right)]


def show(b: bool) -> str:
    return "true" if b else "false"


def main() -> None:
    rule: Rule = RuleAnd(RuleNot(RuleNot(RuleRole("admin"))), RuleOr(RuleAbove(100), RuleNot(RuleRole("guest"))))
    query: Query = QueryBoth(QueryTags(("a", "b")), QueryBoth(QueryTags(()), QueryTags(("c",))))
    print(text(rule))
    print(text(simplify(rule)))
    print(f"{depth(rule)} {depth(simplify(rule))}")
    print(f"{show(same(rule, simplify(rule)))} {show(same(simplify(rule), simplify(simplify(rule))))}")
    for w in (Who("admin", 5), Who("guest", 500), Who("admin", 500)):
        print(show(allows(w, rule)))
    for cents in (500, 0):
        r = first(Who("guest", cents), (Named("x", rule), Named("y", RuleAbove(1))))
        print("none" if r is None else text(r))
    print(f"{','.join(names(query))} {','.join(names(swap(query)))}")
    t: Tree[int] = TreeLeaf()
    for k in (4, 2, 9, 2, 7):
        t = insert(k, t)
    print(f"{sum(t)} {','.join(map(str, keys(t)))}")
    print(last("-", PathStep("a", PathStep("b", PathDone()))))
    print(last("-", PathDone()))
    deep = rule
    for _ in range(200):
        deep = RuleAnd(deep, RuleRole("x"))
    print(depth(deep))


if __name__ == "__main__":
    main()
