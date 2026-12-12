// The API JSON codecs (docs/proposals/api-json.md, `--json api`) against Lean's own vectors: every
// case of tests/vectors/apicodecs.json (from tests/vectors/ApiCodecs.lean, written by
// Leanto.EncodeApiJson and DecodeApiJson) is replayed through the generated tests/java/apigen tree
// (--package apigen, so its runtime is apigen.leanto.rt), as tests/go/apicodec_test.go does.
//
//   encode: the value the kind and args name encodes to the JSON text exactly, and that text
//     decodes back to a value that encodes to the same text;
//   decode: the JSON text is accepted, and the decoded value encodes to Lean's text;
//   reject: the JSON text is rejected with a DecodeError whose message is Lean's, word for word.
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertThrows;
import static org.junit.jupiter.api.Assertions.assertTrue;

import apigen.fixtures.ApiJson;
import apigen.leanto.rt.Codec;
import apigen.leanto.rt.Codecs;
import apigen.leanto.rt.DecodeError;
import apigen.leanto.rt.Pair;
import apigen.leanto.rt.Result;
import apigen.leanto.rt.TreeMap;
import apigen.leanto.rt.Unit;
import java.math.BigInteger;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.TreeSet;
import org.junit.jupiter.api.Test;

class ApiCodecTest {
  private static final String VECTORS = "tests/vectors/apicodecs.json";

  // The values of tests/vectors/ApiCodecs.lean's samples: a "0" argument is the full sample, any
  // other is the empty one (as the Go and Ruby tests build them).

  private static ApiJson.Stock stockOf(String arg) {
    if (!arg.equals("0")) {
      return new ApiJson.Stock("", 0, 0, 0, BigInteger.ZERO, Map.of(), Map.of(),
          TreeMap.of("string", List.of()), Optional.empty(), ApiJson.Level.low);
    }
    Map<String, BigInteger> tags = new HashMap<>();
    tags.put("zeta", BigInteger.ONE);
    tags.put("alpha", BigInteger.TWO);
    tags.put("Éclair", BigInteger.valueOf(3));
    Map<BigInteger, Long> byId = new HashMap<>();
    byId.put(BigInteger.TEN, 65535L);
    byId.put(BigInteger.TWO, 0L);
    return new ApiJson.Stock("a-1", 7, 250, 4294967295L,
        new BigInteger("1180591620717411303424"), tags, byId,
        TreeMap.of("string", List.of(new Pair<>("b", 255L), new Pair<>("a", 0L))),
        Optional.of("x\"y\n"), ApiJson.Level.high);
  }

  private static ApiJson.Event eventOf(String arg) {
    return switch (arg) {
      case "added" -> new ApiJson.Event.Added(stockOf("0"));
      case "bumped" -> new ApiJson.Event.Bumped(255);
      default -> new ApiJson.Event.Gone();
    };
  }

  private static ApiJson.Mixed mixedOf(String arg) {
    if (arg.equals("0")) {
      return new ApiJson.Mixed(new Pair<>(255L, 9007199254740991L), new Result.Ok<String, Long>(65535L),
          Optional.of(3L), Optional.of(Unit.UNIT), List.of(0L, 4294967295L));
    }
    return new ApiJson.Mixed(new Pair<>(0L, 0L), new Result.Err<String, Long>("bad"),
        Optional.empty(), Optional.empty(), List.of());
  }

  private static ApiJson.Bytes bytesOf(String arg) {
    return arg.equals("max") ? new ApiJson.Bytes(255, 65535, 4294967295L) : new ApiJson.Bytes(0, 0, 0);
  }

  private static ApiJson.Counts countsOf(String arg) {
    return arg.equals("max")
        ? new ApiJson.Counts(9007199254740991L, -9007199254740991L)
        : new ApiJson.Counts(0, 0);
  }

  private static ApiJson.Dict dictOf() {
    return dictOf("0");
  }

  private static ApiJson.Dict dictOf(String arg) {
    Map<String, Long> m = new HashMap<>();
    if (arg.equals("keys")) {
      m.put("9", 1L);
      m.put("10", 2L);
      m.put("b", 3L);
      m.put("007", 4L);
      m.put("-1", 5L);
      m.put("2147483648", 6L);
    } else {
      m.put("b", 1L);
      m.put("a", 255L);
      m.put("é", 7L);
    }
    return new ApiJson.Dict(m);
  }

  /** The value encodes to {@code json}, and {@code json} decodes to a value that encodes to it again. */
  private static <T> void roundTrip(Codec<T> c, T value, String json, String label) {
    assertEquals(json, c.encode(value), label + ": encode");
    assertEquals(json, c.encode(Codecs.apiDecode(c, json)), label + ": encode(decode(Lean's JSON))");
  }

  private static void encodeCase(String kind, String arg, String json, String label) {
    switch (kind) {
      case "stock" -> roundTrip(ApiJson.Stock.API_CODEC, stockOf(arg), json, label);
      case "event" -> roundTrip(ApiJson.Event.API_CODEC, eventOf(arg), json, label);
      case "mixed" -> roundTrip(ApiJson.Mixed.API_CODEC, mixedOf(arg), json, label);
      case "bytes" -> roundTrip(ApiJson.Bytes.API_CODEC, bytesOf(arg), json, label);
      case "counts" -> roundTrip(ApiJson.Counts.API_CODEC, countsOf(arg), json, label);
      case "dict" -> roundTrip(ApiJson.Dict.API_CODEC, dictOf(arg), json, label);
      default -> throw new AssertionError(label + ": no Java builder for " + kind);
    }
  }

  private static <T> String reencode(Codec<T> c, String json) {
    return c.encode(Codecs.apiDecode(c, json));
  }

  /** The API decoder of the Lean type {@code type}, re-encoded. */
  private static String decodeAs(String type, String json) {
    return switch (type) {
      case "bytes" -> reencode(ApiJson.Bytes.API_CODEC, json);
      case "counts" -> reencode(ApiJson.Counts.API_CODEC, json);
      case "dict" -> reencode(ApiJson.Dict.API_CODEC, json);
      case "event" -> reencode(ApiJson.Event.API_CODEC, json);
      case "stock" -> reencode(ApiJson.Stock.API_CODEC, json);
      case "mixed" -> reencode(ApiJson.Mixed.API_CODEC, json);
      case "labels" -> reencode(ApiJson.Labels.API_CODEC, json);
      default -> throw new AssertionError("no Java codec for " + type);
    };
  }

  @Test
  @SuppressWarnings("unchecked")
  void apiCodecsAgreeWithLeanOnEveryVector() throws Exception {
    List<Map<String, Object>> vs =
        (List<Map<String, Object>>) Json.parse(Files.readString(Path.of(VECTORS)));
    assertTrue(!vs.isEmpty(), "no vectors");
    TreeSet<String> kinds = new TreeSet<>();
    for (Map<String, Object> v : vs) {
      String op = (String) v.get("op");
      String json = (String) v.get("json");
      switch (op) {
        case "encode" -> {
          String kind = (String) v.get("kind");
          List<String> args = (List<String>) v.get("args");
          kinds.add(kind);
          encodeCase(kind, args.get(0), json, "encode " + kind + " " + args);
        }
        case "decode" -> {
          String type = (String) v.get("type");
          kinds.add(type);
          String want = (String) v.get("value");
          assertEquals(want, decodeAs(type, json), "decode " + type + " " + json);
        }
        case "reject" -> {
          String type = (String) v.get("type");
          String want = (String) v.get("error");
          DecodeError e = assertThrows(DecodeError.class, () -> decodeAs(type, json),
              "reject " + type + " " + json + ": accepted");
          assertEquals(want, e.getMessage(), "reject " + type + " " + json);
        }
        default -> throw new AssertionError("unknown op " + op);
      }
    }
    for (String k : List.of("stock", "event", "mixed", "bytes", "counts", "dict")) {
      assertTrue(kinds.contains(k), "no vector of kind " + k);
    }
  }

  // Lean's parser turns a lone surrogate into U+FFFD, escaped or raw.
  @Test
  void apiCodecsReadARawLoneSurrogateInAMapKeyAsUfffd() {
    String text = "{\"m\":{\"" + '\ud800' + "\":1}}";
    assertEquals("{\"m\":{\"�\":1}}", decodeAs("dict", text));
  }
}
