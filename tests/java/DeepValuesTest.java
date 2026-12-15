// Deep values (audit/java D1): records of recursive types compare, hash and
// print with loops (no StackOverflowError at any depth), and the JSON codecs
// encode and decode values nested up to 100,000 arrays and objects, whatever
// the calling thread's stack. Expected JSON is Lean's (tests/vectors/
// deepcodecs.json, javadeep.json: Leanto.EncodeJson's text, or its UTF-8
// length and FNV-1a hash). Each check runs on a thread with a 512 KB stack,
// a common setting for thread pools, where 1,000 levels used to overflow.
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertNotEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

import fixtures.Trees;
import java.io.IOException;
import java.math.BigInteger;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Set;
import leanto.rt.Codec;
import org.junit.jupiter.api.Test;

class DeepValuesTest {
  /** {@code body} on a thread with a 512 KB stack; its failure rethrown here. */
  private static void smallStack(Runnable body) {
    Throwable[] err = new Throwable[1];
    Thread t = new Thread(null, () -> {
      try {
        body.run();
      } catch (Throwable e) {
        err[0] = e;
      }
    }, "small-stack", 512 * 1024);
    t.start();
    try {
      t.join();
    } catch (InterruptedException e) {
      throw new IllegalStateException(e);
    }
    if (err[0] instanceof RuntimeException e) throw e;
    if (err[0] instanceof Error e) throw e;
  }

  private static long fnv1a(String s) {
    int h = (int) 2166136261L;
    for (byte b : s.getBytes(StandardCharsets.UTF_8)) h = (h ^ (b & 0xff)) * 16777619;
    return Integer.toUnsignedLong(h);
  }

  // Lean's `Tree.path n` and `Chain.down n` (Fixtures/Trees.lean), built by a
  // loop: the generated functions recurse once per level, past the thread's
  // stack at 100,000 (docs/limitations.md, "Recursion depth"). The records'
  // methods and the codecs are what is tested; Lean's JSON checks the value.
  private static Trees.Tree treePath(BigInteger n) {
    Trees.Tree t = new Trees.Tree.Node("end", List.of());
    for (int i = 0; i < n.intValueExact(); i++) t = new Trees.Tree.Node(String.valueOf(i), List.of(t));
    return t;
  }

  private static Trees.Chain chainDown(BigInteger n) {
    Trees.Chain c = new Trees.Chain.Link(BigInteger.ZERO, Optional.empty());
    for (int i = 1; i <= n.intValueExact(); i++) c = new Trees.Chain.Link(BigInteger.valueOf(i), Optional.of(c));
    return c;
  }

  private static Object value(String kind, BigInteger n) {
    return switch (kind) {
      case "trees.chain" -> chainDown(n);
      case "trees.path" -> treePath(n);
      default -> throw new IllegalArgumentException(kind);
    };
  }

  private static String encode(Object v) {
    return switch (v) {
      case Trees.Chain c -> c.toJson();
      case Trees.Tree t -> t.toJson();
      default -> throw new IllegalArgumentException();
    };
  }

  private static Codec<?> codec(String kind) {
    return kind.equals("trees.chain") ? Trees.Chain.CODEC : Trees.Tree.CODEC;
  }

  @SuppressWarnings("unchecked")
  private static List<Map<String, Object>> vectors(String file) throws IOException {
    return (List<Map<String, Object>>) Json.parse(Files.readString(Path.of("tests/vectors/" + file)));
  }

  @Test
  void deepValuesEncodeToLeansJsonAndDecodeBack() throws IOException {
    List<Map<String, Object>> cases = new java.util.ArrayList<>(vectors("deepcodecs.json"));
    cases.addAll(vectors("javadeep.json"));
    for (Map<String, Object> c : cases) {
      String kind = (String) c.get("kind");
      BigInteger n = new BigInteger((String) ((List<?>) c.get("args")).get(0));
      Object v = value(kind, n);
      smallStack(() -> {
        if (c.containsKey("json")) {
          String json = (String) c.get("json");
          assertEquals(json, encode(v), kind + " " + n);
          assertEquals(v, codec(kind).decode(json));
          return;
        }
        long bytes = Long.parseLong((String) c.get("bytes"));
        long fnv = Long.parseLong((String) c.get("fnv1a"));
        // Lean's 100,000-deep values nest deeper than the decoders accept:
        // refused, so that encode never writes what decode refuses
        if (n.intValueExact() >= 100_000) {
          String msg = assertThrows(IllegalArgumentException.class, () -> encode(v)).getMessage();
          assertTrue(msg.contains("would nest more than 100000 arrays and objects"), msg);
          return;
        }
        String text = encode(v);
        assertEquals(bytes, text.getBytes(StandardCharsets.UTF_8).length, kind + " " + n);
        assertEquals(fnv, fnv1a(text), kind + " " + n);
        assertEquals(v, codec(kind).decode(text));
      });
    }
  }

  @Test
  void recordMethodsOfDeepValuesDoNotOverflow() {
    BigInteger n = BigInteger.valueOf(100_000);
    Trees.Chain a = chainDown(n);
    Trees.Chain b = chainDown(n);
    Trees.Chain c = chainDown(n.subtract(BigInteger.ONE));
    Trees.Tree t = treePath(n);
    smallStack(() -> {
      assertEquals(a, b);
      assertEquals(a.hashCode(), b.hashCode());
      assertNotEquals(a, c);
      Set<Trees.Chain> set = new HashSet<>(List.of(a, c));
      assertTrue(set.contains(b));
      assertEquals(t, treePath(n));
      assertEquals(t.hashCode(), treePath(n).hashCode());
      String s = a.toString();
      assertTrue(s.startsWith("Link[n=100000, next=Optional[Link[n=99999, next=Optional[Link[n=99998,"), s.substring(0, 80));
      assertTrue(t.toString().startsWith("Node[label=99999, children=[Node[label=99998, children=["));
    });
    // the same text, hash and equality as the methods the JVM generates, on a small value
    Trees.Chain small = new Trees.Chain.Link(BigInteger.TWO, Optional.of(new Trees.Chain.Link(BigInteger.ONE, Optional.empty())));
    assertEquals("Link[n=2, next=Optional[Link[n=1, next=Optional.empty]]]", small.toString());
  }
}
