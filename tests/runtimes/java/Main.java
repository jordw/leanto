// A host program using two separately generated trees (gen/cart:
// Examples.Cart, gen/semver: Examples.Semver; both `leanto gen --to java
// --runtime package`) compiled against one runtime jar, built from the
// repository's tag as JitPack builds it. Reads Lean's results (Cases.lean)
// on stdin and prints them recomputed.
import examples.Cart;
import examples.Semver;
import java.io.BufferedReader;
import java.io.IOException;
import java.io.InputStreamReader;
import java.nio.charset.StandardCharsets;
import java.util.List;
import leanto.rt.Codec;
import leanto.rt.Codecs;

public final class Main {
  private Main() {}

  public static void main(String[] args) throws IOException {
    Codec<List<Cart.LineItem>> codec = Codecs.list(Cart.LineItem.CODEC);
    List<Cart.LineItem> items = List.of();
    var in = new BufferedReader(new InputStreamReader(System.in, StandardCharsets.UTF_8));
    var out = new StringBuilder();
    for (String line = in.readLine(); line != null; line = in.readLine()) {
      String[] f = line.split("\t");
      switch (f[0]) {
        case "items" -> {
          items = codec.decode(f[1]);
          out.append("items\t").append(codec.encode(items)).append('\n');
        }
        case "subtotal" -> out.append("subtotal\t").append(Cart.subtotal(items)).append('\n');
        case "version" -> out.append("version\t").append(f[1]).append('\t')
            .append(Semver.Version_toString(Semver.Version_parse(f[1]).orElseThrow())).append('\n');
        case "satisfies" -> out.append("satisfies\t").append(f[1]).append('\t').append(f[2]).append('\t')
            .append(Semver.satisfies(f[1], Semver.Version_parse(f[2]).orElseThrow())).append('\n');
        default -> throw new IllegalArgumentException("unknown line: " + line);
      }
    }
    System.out.write(out.toString().getBytes(StandardCharsets.UTF_8));
    System.out.flush();
  }
}
