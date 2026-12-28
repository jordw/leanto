from genpy.tests.fixtures.small.fixtures.callbacks_order import and_order, arg_order, cond_order, filter_count, fold_firsts, fold_twice, foldr_order, if_order, let_order, map_sum, match_order, nested, or_order, rec_list, spec, sum_order, via_branch


log: list[str] = []


def f(x: int) -> int:
    log.append(f"f {x}")
    return 3 * x + 1


def h(a: int, b: int) -> int:
    log.append(f"h {a} {b}")
    return 10 * a + b


def p(x: int) -> bool:
    log.append(f"p {x}")
    return x % 2 == 0


def report(what: str, value: str) -> None:
    print(f"{what} {value} | {'; '.join(log)}")
    log.clear()


def main() -> None:
    report("argOrder", str(arg_order(f, h, 1, 2)))
    report("sumOrder", str(sum_order(f, 1, 2)))
    report("andOrder 0 1", str(and_order(p, 0, 1)).lower())
    report("andOrder 1 0", str(and_order(p, 1, 0)).lower())
    report("orOrder 0 1", str(or_order(p, 0, 1)).lower())
    report("orOrder 1 0", str(or_order(p, 1, 0)).lower())
    report("ifOrder 2", str(if_order(p, f, 2)))
    report("ifOrder 3", str(if_order(p, f, 3)))
    report("condOrder 2 4", str(cond_order(p, f, 2, 4)))
    report("condOrder 2 3", str(cond_order(p, f, 2, 3)))
    report("condOrder 1 4", str(cond_order(p, f, 1, 4)))
    report("matchOrder succ", str(match_order(f, 5)))
    report("matchOrder zero", str(match_order(f, 0)))
    report("letOrder", str(let_order(f, 1, 2)))
    report("nested", str(nested(f, h, 1, 2)))
    report("mapSum", str(map_sum(f, (1, 2, 3))))
    report("foldrOrder", str(foldr_order(h, (1, 2, 3))))
    report("foldTwice", str(fold_twice(h, (1, 2, 3))))
    report("foldFirsts", str(fold_firsts(f, (1, 2, 3))))
    report("filterCount", str(filter_count(p, (1, 2, 3, 4))))
    report("recList", str(rec_list(f, (1, 2, 3))))
    report("spec", str(spec(f, 1)))
    report("viaBranch even", str(via_branch(p, f, 2)))
    report("viaBranch odd", str(via_branch(p, f, 3)))


if __name__ == "__main__":
    main()
