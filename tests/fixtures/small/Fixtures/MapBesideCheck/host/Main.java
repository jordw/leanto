import java.math.BigInteger;
import java.util.Arrays;
import java.util.List;
import leanto.Rt;
import tests.fixtures.small.fixtures.MapBeside;

public class Main {
  static MapBeside.Tagged tagged(long... ns) {
    return new MapBeside.Tagged(Rt.Array.copyOf(Arrays.stream(ns).mapToObj(BigInteger::valueOf).toList()));
  }

  public static void main(String[] args) {
    var m = MapBeside.count(MapBeside.count(MapBeside.noCounts(), "a", tagged(1, 2)), "b", tagged());
    System.out.println(String.join(",", MapBeside.entries(m)));
    System.out.println(String.join(",", MapBeside.entries(MapBeside.count(m, "a", tagged(3)))));
    System.out.println(MapBeside.pagesIn(MapBeside.book(List.of("x", "yy", "x"))));
  }
}
