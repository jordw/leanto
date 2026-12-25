import java.math.BigInteger;
import java.util.Arrays;
import java.util.List;
import tests.fixtures.small.fixtures.OptionLists;

public class Main {
  public static void main(String[] args) {
    OptionLists.T t = OptionLists.gather(Arrays.asList(OptionLists.leaf(BigInteger.TWO), null, OptionLists.leaf(BigInteger.valueOf(3))));
    for (OptionLists.T x : List.of(t, OptionLists.wrap(t), OptionLists.wrap(OptionLists.wrap(OptionLists.leaf(BigInteger.valueOf(7))))))
      System.out.println(OptionLists.shown(x));
  }
}
