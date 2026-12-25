import java.math.BigInteger;
import java.util.List;
import leanto.Rt;
import tests.fixtures.small.fixtures.NestedTypes;
import tests.fixtures.small.fixtures.NestedTypes.*;

public class Main {
  static BigInteger n(long k) { return BigInteger.valueOf(k); }
  static List<BigInteger> ns(long... ks) { return java.util.Arrays.stream(ks).mapToObj(BigInteger::valueOf).toList(); }
  static Comment mk(String text, long score, Comment... replies) { return new Comment(text, n(score), Rt.Array.copyOf(List.of(replies))); }
  @SafeVarargs static <A> Rose<A> node(A value, Rose<A>... kids) { return new Rose<>(value, Rt.Array.copyOf(List.of(kids))); }

  public static void main(String[] args) {
    Comment comment = mk("a", 3, mk("b", 1, mk("c", 5)), mk("d", 4));
    Json list = new Json.Arr(Rt.Array.copyOf(List.<Json>of(new Json.Num(n(-1)), new Json.Null(), new Json.Bool(true))));
    Json json = new Json.Obj(Rt.Array.copyOf(List.of(new Rt.Pair<String, Json>("a", list), new Rt.Pair<String, Json>("b", new Json.Str("x")),
        new Rt.Pair<String, Json>("c", new Json.Obj(Rt.Array.copyOf(List.of()))))));
    for (Comment c : List.of(comment, NestedTypes.above(n(2), comment), NestedTypes.reply(comment, "new")))
      System.out.println(NestedTypes.count(c) + " " + NestedTypes.total(c));
    Folder bin = NestedTypes.sub(NestedTypes.sub(new Folder("", null, Rt.Array.copyOf(List.of("x"))), "usr"), "bin");
    System.out.println(NestedTypes.path(bin) + " " + NestedTypes.parentName(bin) + " " + bin.files().size());
    for (String k : List.of("a", "b", "zz")) {
      Json j = NestedTypes.get(json, k);
      System.out.println(j == null ? "none" : NestedTypes.nodes(j));
    }
    System.out.println(NestedTypes.nodes(json));
    Expr inner = new Expr.Block(new Stmt.Add(new Expr.Lit(n(3)), new Stmt.Done()));
    System.out.println(NestedTypes.run(NestedTypes.wrap(n(5))) + " "
        + NestedTypes.run(new Expr.Block(new Stmt.Add(new Expr.Lit(n(2)), new Stmt.Add(inner, new Stmt.Done())))));
    System.out.println(NestedTypes.sum(node(n(1), node(n(2), node(n(3))), node(n(4)))) + " "
        + NestedTypes.first(node("x", node("y"), node("z"))) + " " + NestedTypes.first(node("x")));
    System.out.println(NestedTypes.same(NestedTypes.indexOf(ns(3, 1, 2, 1)), NestedTypes.indexOf(ns(3, 1, 1, 2))) + " "
        + NestedTypes.same(NestedTypes.indexOf(ns(3, 1)), NestedTypes.indexOf(ns(1, 3))));
    Comment deep = comment;
    for (int i = 0; i < 200; i++) deep = mk("up", 0, deep);
    System.out.println(NestedTypes.count(deep));
  }
}
