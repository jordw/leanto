// Prints Java values of generated code the way Lean's #eval prints the Lean
// values (Repr), so that audit/java/compare.sh can diff the two outputs line
// by line. BigInteger is Nat/Int, Long a UIntN (unsigned), Integer a Char.
import java.math.BigInteger;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import leanto.rt.Pair;
import leanto.rt.Result;
import leanto.rt.Unit;

public final class Show {
  private Show() {}

  public static String show(Object v) {
    return show(v, false);
  }

  static String str(String s) {
    StringBuilder b = new StringBuilder("\"");
    s.codePoints().forEach(c -> {
      switch (c) {
        case '"' -> b.append("\\\"");
        case '\\' -> b.append("\\\\");
        case '\n' -> b.append("\\n");
        case '\t' -> b.append("\\t");
        case '\r' -> b.append("\\r");
        default -> {
          if (c < 0x20 || c == 0x7f) b.append(String.format("\\x%02x", c));
          else b.appendCodePoint(c);
        }
      }
    });
    return b.append('"').toString();
  }

  static String show(Object v, boolean arg) {
    String s;
    boolean atomic = true;
    if (v instanceof BigInteger n) {
      s = n.toString();
      atomic = n.signum() >= 0;
    } else if (v instanceof Long l) {
      s = Long.toUnsignedString(l);
    } else if (v instanceof Integer c) {
      s = "'" + new String(Character.toChars(c)) + "'";
    } else if (v instanceof String t) {
      s = str(t);
    } else if (v instanceof Boolean b) {
      s = b.toString();
    } else if (v instanceof Unit) {
      s = "()";
    } else if (v instanceof Optional<?> o) {
      if (o.isEmpty()) s = "none";
      else {
        s = "some " + show(o.get(), true);
        atomic = false;
      }
    } else if (v instanceof Result.Ok<?, ?> ok) {
      s = "Except.ok " + show(ok.value(), true);
      atomic = false;
    } else if (v instanceof Result.Err<?, ?> err) {
      s = "Except.error " + show(err.error(), true);
      atomic = false;
    } else if (v instanceof Pair<?, ?> p) {
      StringBuilder b = new StringBuilder("(").append(show(p.fst(), false));
      Object rest = p.snd();
      while (rest instanceof Pair<?, ?> q) {
        b.append(", ").append(show(q.fst(), false));
        rest = q.snd();
      }
      s = b.append(", ").append(show(rest, false)).append(")").toString();
    } else if (v instanceof List<?> xs) {
      StringBuilder b = new StringBuilder("[");
      for (int i = 0; i < xs.size(); i++) b.append(i > 0 ? ", " : "").append(show(xs.get(i), false));
      s = b.append("]").toString();
    } else if (v instanceof Map<?, ?> m) {
      s = "<map of " + m.size() + ">";
    } else {
      s = String.valueOf(v);
      atomic = false;
    }
    return arg && !atomic ? "(" + s + ")" : s;
  }

  public static void p(Object v) {
    System.out.println(show(v));
  }
}
