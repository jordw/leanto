import java.math.BigInteger;
import java.util.ArrayList;
import java.util.List;
import leanto.Rt;
import tests.fixtures.small.fixtures.RecursiveTypes;
import tests.fixtures.small.fixtures.RecursiveTypes.*;

public class Main {
  static BigInteger n(long k) { return BigInteger.valueOf(k); }

  static List<String> keys(Tree<BigInteger> t) {
    var out = new ArrayList<String>();
    if (t instanceof Tree.Node<BigInteger> node) {
      out.addAll(keys(node.left()));
      out.add(node.key().toString());
      out.addAll(keys(node.right()));
    }
    return out;
  }

  public static void main(String[] args) {
    Rule rule = new Rule.And(new Rule.Not(new Rule.Not(new Rule.Role("admin"))),
        new Rule.Or(new Rule.Above(n(100)), new Rule.Not(new Rule.Role("guest"))));
    Query query = new Query.Both(new Query.Tags(Rt.Array.copyOf(List.of("a", "b"))),
        new Query.Both(new Query.Tags(Rt.Array.copyOf(List.of())), new Query.Tags(Rt.Array.copyOf(List.of("c")))));
    Rule simple = RecursiveTypes.simplify(rule);
    System.out.println(RecursiveTypes.text(rule));
    System.out.println(RecursiveTypes.text(simple));
    System.out.println(RecursiveTypes.depth(rule) + " " + RecursiveTypes.depth(simple));
    System.out.println(RecursiveTypes.same(rule, simple) + " " + RecursiveTypes.same(simple, RecursiveTypes.simplify(simple)));
    for (Who w : List.of(new Who("admin", n(5)), new Who("guest", n(500)), new Who("admin", n(500)))) System.out.println(RecursiveTypes.allows(w, rule));
    for (long cents : new long[] {500, 0}) {
      Rule found = RecursiveTypes.first(new Who("guest", n(cents)), List.of(new Named("x", rule), new Named("y", new Rule.Above(n(1)))));
      System.out.println(found == null ? "none" : RecursiveTypes.text(found));
    }
    System.out.println(String.join(",", RecursiveTypes.names(query)) + " " + String.join(",", RecursiveTypes.names(RecursiveTypes.swap(query))));
    Tree<BigInteger> t = new Tree.Leaf<>();
    for (long k : new long[] {4, 2, 9, 2, 7}) t = RecursiveTypes.insert(n(k), t);
    System.out.println(RecursiveTypes.sum(t) + " " + String.join(",", keys(t)));
    System.out.println(RecursiveTypes.last("-", new Path.Step("a", new Path.Step("b", new Path.Done()))));
    System.out.println(RecursiveTypes.last("-", new Path.Done()));
    Rule deep = rule;
    for (int i = 0; i < 200; i++) deep = new Rule.And(deep, new Rule.Role("x"));
    System.out.println(RecursiveTypes.depth(deep));
  }
}
