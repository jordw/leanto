import java.math.BigInteger;
import java.util.List;
import java.util.Optional;
import probe.Panics;

public class ProbePanics {
  static BigInteger n(long x) {
    return BigInteger.valueOf(x);
  }

  public static void main(String[] a) {
    Show.p(Panics.getPt(List.of(), n(3)).x());
    Show.p(Panics.getArr(List.of(), n(3)).y());
    Show.p(Panics.headOf(List.of()));
    Show.p(Panics.optGet(Optional.empty()));
    Show.p(Panics.boom(n(5)).x());
    Show.p(Panics.setBang(List.of(n(1), n(2)), n(5)));
    Show.p(Panics.exceptChain(n(5), n(0)));
    Show.p(Panics.exceptChain(n(5), n(2)));
    Show.p(Panics.exceptCatch(n(0)));
    Show.p(List.of(Panics.nested(Optional.empty()), Panics.nested(Optional.of(Optional.empty())),
        Panics.nested(Optional.of(Optional.of(Optional.empty()))), Panics.nested(Optional.of(Optional.of(Optional.of(n(4)))))));
  }
}
