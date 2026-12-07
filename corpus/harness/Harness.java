// Corpus harness for generated Java:
//   java -cp <classes> Harness <generated .java file> <job.json>
// Same protocol as ts.mjs: prints a JSON array, per case {"got": …} or
// {"error": …}. The function is found by its `Lean: `name`` doc comment and
// called by reflection; arguments are built from the IR types in the job.
import java.lang.reflect.InvocationTargetException;
import java.lang.reflect.Method;
import java.math.BigInteger;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

public final class Harness {
  private Harness() {}

  public static void main(String[] argv) throws Exception {
    Path file = Path.of(argv[0]);
    @SuppressWarnings("unchecked")
    Map<String, Object> job = (Map<String, Object>) new Parser(Files.readString(Path.of(argv[1]))).value();
    String src = Files.readString(file);
    String fn = (String) job.get("fn");
    Matcher m = Pattern.compile("/\\*\\* Lean: `" + Pattern.quote(fn) + "`[^\\n]*\\*/\\n\\s*public static [^(]*?(\\w+)\\(").matcher(src);
    if (!m.find()) {
      System.out.println("{\"fatal\":" + str("no generated function for " + fn) + "}");
      return;
    }
    Matcher pkg = Pattern.compile("^package ([\\w.]+);", Pattern.MULTILINE).matcher(src);
    String cls = file.getFileName().toString().replace(".java", "");
    if (pkg.find()) cls = pkg.group(1) + "." + cls;
    @SuppressWarnings("unchecked")
    List<Object> params = (List<Object>) job.get("params");
    Method method = null;
    for (Method x : Class.forName(cls).getMethods())
      if (x.getName().equals(m.group(1)) && x.getParameterCount() == params.size()) method = x;
    if (method == null) {
      System.out.println("{\"fatal\":" + str("no method " + m.group(1) + " in " + cls) + "}");
      return;
    }
    StringBuilder out = new StringBuilder("[");
    @SuppressWarnings("unchecked")
    List<Object> cases = (List<Object>) job.get("cases");
    for (int c = 0; c < cases.size(); c++) {
      if (c > 0) out.append(',');
      @SuppressWarnings("unchecked")
      List<Object> args = (List<Object>) ((Map<String, Object>) cases.get(c)).get("args");
      try {
        Object[] vs = new Object[args.size()];
        for (int i = 0; i < vs.length; i++) vs[i] = dec(params.get(i), args.get(i));
        Object r = method.invoke(null, vs);
        out.append("{\"got\":").append(print(enc(job.get("ret"), r))).append('}');
      } catch (InvocationTargetException e) {
        out.append("{\"error\":").append(str(describe(e.getCause()))).append('}');
      } catch (RuntimeException | StackOverflowError e) {
        out.append("{\"error\":").append(str(describe(e))).append('}');
      }
    }
    System.out.println(out.append(']'));
  }

  static String describe(Throwable t) {
    StringBuilder b = new StringBuilder(String.valueOf(t));
    StackTraceElement[] st = t.getStackTrace();
    for (int i = 0; i < Math.min(2, st.length); i++) b.append(" | ").append(st[i]);
    String s = b.toString();
    return s.length() > 400 ? s.substring(0, 400) : s;
  }

  static double decFloat(Object j) {
    String s = (String) j;
    if (!s.startsWith("0x") || s.length() != 18) throw new RuntimeException("bad float " + s);
    long bits = 0;
    for (int i = 2; i < 18; i++) {
      int d = Character.digit(s.charAt(i), 16);
      if (d < 0) throw new RuntimeException("bad float " + s);
      bits = (bits << 4) | d;
    }
    // a NaN is Lean's one canonical NaN, whatever payload the bits carried
    // (Lean's decoder canonicalises)
    double x = Double.longBitsToDouble(bits);
    return Double.isNaN(x) ? Double.longBitsToDouble(0x7ff8000000000000L) : x;
  }

  static Object encFloat(double x) {
    return String.format("0x%016x", Double.doubleToRawLongBits(x));
  }

  static String kind(Object t) {
    return t instanceof String s ? s : (String) ((Map<?, ?>) t).get("k");
  }

  static Object field(Object t, String f) {
    return ((Map<?, ?>) t).get(f);
  }

  static Object dec(Object t, Object j) {
    switch (kind(t)) {
      case "nat", "int": return new BigInteger((String) j);
      case "uint": return new BigInteger((String) j).longValue();
      case "bool", "string": return j;
      case "char": return ((String) j).codePointAt(0);
      case "float": return decFloat(j);
      case "unit": return leanto.rt.Unit.UNIT;
      case "list", "array": {
        List<Object> xs = new ArrayList<>();
        for (Object x : (List<?>) j) xs.add(dec(field(t, "of"), x));
        return List.copyOf(xs);
      }
      case "option": return j == null ? Optional.empty() : Optional.of(dec(field(t, "of"), j));
      case "prod": {
        List<?> p = (List<?>) j;
        return new leanto.rt.Pair<>(dec(field(t, "fst"), p.get(0)), dec(field(t, "snd"), p.get(1)));
      }
      default: throw new IllegalArgumentException("cannot decode " + t);
    }
  }

  static Object enc(Object t, Object v) {
    switch (kind(t)) {
      case "nat", "int": return ((BigInteger) v).toString();
      case "uint": {
        long x = ((Number) v).longValue();
        return Long.toUnsignedString(x);
      }
      case "bool": return (Boolean) v;
      case "string": return (String) v;
      case "char": return Character.toString((Integer) v);
      case "float": return encFloat((Double) v);
      case "unit": return null;
      case "list", "array": {
        List<Object> xs = new ArrayList<>();
        for (Object x : (List<?>) v) xs.add(enc(field(t, "of"), x));
        return xs;
      }
      case "option": {
        Optional<?> o = (Optional<?>) v;
        return o.isEmpty() ? null : enc(field(t, "of"), o.get());
      }
      case "prod": {
        leanto.rt.Pair<?, ?> p = (leanto.rt.Pair<?, ?>) v;
        return List.of(enc(field(t, "fst"), p.fst()), enc(field(t, "snd"), p.snd()));
      }
      default: throw new IllegalArgumentException("cannot encode " + t);
    }
  }

  static String str(String s) {
    StringBuilder b = new StringBuilder("\"");
    s.codePoints().forEach(c -> {
      if (c == '"' || c == '\\') b.append('\\').appendCodePoint(c);
      else if (c < 0x20) b.append(String.format("\\u%04x", c));
      else b.appendCodePoint(c);
    });
    return b.append('"').toString();
  }

  static String print(Object v) {
    if (v == null) return "null";
    if (v instanceof String s) return str(s);
    if (v instanceof Boolean x) return x.toString();
    if (v instanceof List<?> xs) {
      StringBuilder b = new StringBuilder("[");
      for (int i = 0; i < xs.size(); i++) b.append(i > 0 ? "," : "").append(print(xs.get(i)));
      return b.append(']').toString();
    }
    throw new IllegalArgumentException("cannot print " + v);
  }

  /** A minimal JSON reader (numbers kept as their text). */
  static final class Parser {
    final String s;
    int i;

    Parser(String s) {
      this.s = s;
    }

    void ws() {
      while (i < s.length() && Character.isWhitespace(s.charAt(i))) i++;
    }

    Object value() {
      ws();
      char c = s.charAt(i);
      if (c == '{') {
        i++;
        Map<String, Object> m = new LinkedHashMap<>();
        ws();
        if (s.charAt(i) == '}') { i++; return m; }
        while (true) {
          ws();
          String k = string();
          ws();
          i++; // ':'
          m.put(k, value());
          ws();
          if (s.charAt(i++) == '}') return m;
        }
      }
      if (c == '[') {
        i++;
        List<Object> xs = new ArrayList<>();
        ws();
        if (s.charAt(i) == ']') { i++; return xs; }
        while (true) {
          xs.add(value());
          ws();
          if (s.charAt(i++) == ']') return xs;
        }
      }
      if (c == '"') return string();
      if (s.startsWith("true", i)) { i += 4; return true; }
      if (s.startsWith("false", i)) { i += 5; return false; }
      if (s.startsWith("null", i)) { i += 4; return null; }
      int st = i;
      while (i < s.length() && "+-.eE0123456789".indexOf(s.charAt(i)) >= 0) i++;
      return s.substring(st, i);
    }

    String string() {
      StringBuilder b = new StringBuilder();
      i++;
      while (true) {
        char c = s.charAt(i++);
        if (c == '"') return b.toString();
        if (c != '\\') { b.append(c); continue; }
        char e = s.charAt(i++);
        switch (e) {
          case 'n' -> b.append('\n');
          case 't' -> b.append('\t');
          case 'r' -> b.append('\r');
          case 'b' -> b.append('\b');
          case 'f' -> b.append('\f');
          case 'u' -> { b.append((char) Integer.parseInt(s.substring(i, i + 4), 16)); i += 4; }
          default -> b.append(e);
        }
      }
    }
  }
}
