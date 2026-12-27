import examples.Consent;
import java.lang.reflect.ParameterizedType;
import java.lang.reflect.Type;
import java.math.BigInteger;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import leanto.Rt;

/*
 * The generated Java against Lean's own runs (vectors/consent.json, computed by
 * vectors/Vectors.lean). Fed Lean's responses, the generated workflow takes
 * Lean's steps: each step equals the one that Lean's JSON says. Run by
 * apps/consent/run.sh from apps/consent, which writes gen/java.
 */
public final class Conformance {
  public static void main(String[] args) throws Exception {
    var vectors = list(new Json(Files.readString(Path.of("vectors/consent.json"))).all());
    if (vectors.size() < 8) throw new AssertionError(vectors.size() + " vectors, expected 8 or more");
    for (int i = 0; i < vectors.size(); i++) checkSteps("vector " + i, object(vectors.get(i)));
    System.out.println("conformance: the steps of " + vectors.size() + " runs are Lean's");
  }

  static void checkSteps(String where, Map<String, Object> vector) throws ReflectiveOperationException {
    var step = Consent.start(value(vector.get("input"), Consent.ConsentRequest.class));
    var steps = list(vector.get("steps"));
    if (steps.isEmpty()) throw new AssertionError(where + " has no steps");
    for (int k = 0; k < steps.size(); k++) {
      var e = object(steps.get(k));
      if (!e.keySet().equals(java.util.Set.of("step", "response"))) throw new AssertionError(where + ", step " + k + ": " + e.keySet());
      var want = step(object(e.get("step")));
      if (!want.equals(step)) throw new AssertionError(where + ", step " + k + ":\n lean: " + want + "\n java: " + step);
      Object response = e.get("response");
      if (response == null) {
        if (k != steps.size() - 1) throw new AssertionError(where + ": no response to step " + k);
        break;
      }
      if (!(step instanceof Consent.Step.Await<Consent.State, Consent.Request, Consent.Outcome> await))
        throw new AssertionError(where + ": step " + k + " is done, but Lean has a response to it");
      step = Consent.resume(await.state(), value(response, Consent.Response.class));
    }
  }

  static Consent.Step<Consent.State, Consent.Request, Consent.Outcome> step(Map<String, Object> o) throws ReflectiveOperationException {
    if ("await".equals(o.get("tag")) && o.size() == 3)
      return new Consent.Step.Await<>(value(o.get("state"), Consent.State.class), value(o.get("request"), Consent.Request.class));
    if ("done".equals(o.get("tag")) && o.size() == 2) return new Consent.Step.Done<>(value(o.get("result"), Consent.Outcome.class));
    throw new AssertionError("step " + o);
  }

  static <T> T value(Object json, Class<T> type) throws ReflectiveOperationException {
    return type.cast(read(json, type));
  }

  /**
   * The value of {@code type} that Lean's JSON says: a number is a string of digits, a record its fields, and a
   * constructor its name as the "tag" beside them. A field too many or too few is an error.
   */
  static Object read(Object json, Type type) throws ReflectiveOperationException {
    if (type == String.class) return (String) json;
    if (type == BigInteger.class) return new BigInteger((String) json);
    if (type == boolean.class) return (Boolean) json;
    if (type instanceof ParameterizedType p && p.getRawType() == Rt.Array.class) {
      var xs = new ArrayList<Object>();
      for (Object x : list(json)) xs.add(read(x, p.getActualTypeArguments()[0]));
      return Rt.Array.of(xs.toArray());
    }
    var fields = new LinkedHashMap<>(object(json));
    Class<?> c = (Class<?>) type;
    if (c.isSealed()) {
      String tag = (String) fields.remove("tag");
      Class<?> found = null;
      for (Class<?> k : c.getPermittedSubclasses())
        if (k.getSimpleName().equals(tag.substring(0, 1).toUpperCase() + tag.substring(1))) found = k;
      if (found == null) throw new AssertionError(c + " has no " + tag);
      c = found;
    }
    var parts = c.getRecordComponents();
    var types = new Class<?>[parts.length];
    var args = new Object[parts.length];
    for (int i = 0; i < parts.length; i++) {
      if (!fields.containsKey(parts[i].getName())) throw new AssertionError("no " + parts[i].getName() + " in " + json);
      types[i] = parts[i].getType();
      args[i] = read(fields.remove(parts[i].getName()), parts[i].getGenericType());
    }
    if (!fields.isEmpty()) throw new AssertionError(c + " has no " + fields.keySet());
    var make = c.getDeclaredConstructor(types);
    return make.newInstance(args);
  }

  static Map<String, Object> object(Object json) {
    var out = new LinkedHashMap<String, Object>();
    for (var e : ((Map<?, ?>) json).entrySet()) out.put((String) e.getKey(), e.getValue());
    return out;
  }

  static List<Object> list(Object json) {
    return new ArrayList<>((List<?>) json);
  }

  /** The JSON that Lean writes: no number is outside of a string. */
  static final class Json {
    private final String s;
    private int i = 0;

    Json(String s) {
      this.s = s;
    }

    Object all() {
      Object v = value();
      if (peek() != 0) throw bad();
      return v;
    }

    private AssertionError bad() {
      return new AssertionError("JSON at " + i);
    }

    /** The next character that is no space, 0 at the end. */
    private char peek() {
      while (i < s.length() && Character.isWhitespace(s.charAt(i))) i++;
      return i < s.length() ? s.charAt(i) : 0;
    }

    private boolean take(char c) {
      if (peek() != c) return false;
      i++;
      return true;
    }

    private Object value() {
      if (take('{')) {
        var out = new LinkedHashMap<String, Object>();
        if (take('}')) return out;
        do {
          String key = string();
          if (!take(':') || out.containsKey(key)) throw bad();
          out.put(key, value());
        } while (take(','));
        if (!take('}')) throw bad();
        return out;
      }
      if (take('[')) {
        var out = new ArrayList<Object>();
        if (take(']')) return out;
        do out.add(value()); while (take(','));
        if (!take(']')) throw bad();
        return out;
      }
      if (peek() == '"') return string();
      if (word("null")) return null;
      if (word("true")) return true;
      if (word("false")) return false;
      throw bad();
    }

    private boolean word(String w) {
      if (!s.startsWith(w, i)) return false;
      i += w.length();
      return true;
    }

    private String string() {
      if (!take('"')) throw bad();
      var out = new StringBuilder();
      while (s.charAt(i) != '"') {
        if (s.charAt(i) == '\\') {
          int c = "\"\\n".indexOf(s.charAt(++i));
          if (c < 0) throw bad(); // no other escape is in the vectors
          out.append("\"\\\n".charAt(c));
          i++;
        } else out.append(s.charAt(i++));
      }
      i++;
      return out.toString();
    }
  }
}
