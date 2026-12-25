from genpy.tests.fixtures.small.fixtures.nested_types import (
    Comment, ExprBlock, ExprLit, Folder, Json, JsonArr, JsonBool, JsonNull, JsonNum, JsonObj, JsonStr, Rose, StmtAdd, StmtDone,
    above, count, first, get, index_of, nodes, parent_name, path, reply, run, same, sub, sum, total, wrap)


def show(b: bool) -> str:
    return "true" if b else "false"


def main() -> None:
    comment = Comment("a", 3, (Comment("b", 1, (Comment("c", 5, ()),)), Comment("d", 4, ())))
    json: Json = JsonObj((("a", JsonArr((JsonNum(-1), JsonNull(), JsonBool(True)))), ("b", JsonStr("x")), ("c", JsonObj(()))))
    for c in (comment, above(2, comment), reply(comment, "new")):
        print(count(c), total(c))
    bin = sub(sub(Folder("", None, ("x",)), "usr"), "bin")
    print(path(bin), parent_name(bin), len(bin.files))
    for k in ("a", "b", "zz"):
        j = get(json, k)
        print("none" if j is None else nodes(j))
    print(nodes(json))
    print(run(wrap(5)), run(ExprBlock(StmtAdd(ExprLit(2), StmtAdd(ExprBlock(StmtAdd(ExprLit(3), StmtDone())), StmtDone())))))
    print(sum(Rose(1, (Rose(2, (Rose(3, ()),)), Rose(4, ())))), first(Rose("x", (Rose("y", ()), Rose("z", ())))), first(Rose("x", ())))
    print(show(same(index_of((3, 1, 2, 1)), index_of((3, 1, 1, 2)))), show(same(index_of((3, 1)), index_of((1, 3)))))
    deep = comment
    for _ in range(200):
        deep = Comment("up", 0, (deep,))
    print(count(deep))


if __name__ == "__main__":
    main()
