import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.math.BigInteger;
import refund.Workflow;

/*
 * The generated Java against Lean's own runs (vectors/refund.json, computed by
 * vectors/Vectors.lean). Fed Lean's responses, the generated workflow takes
 * Lean's steps: each step, written as Lean writes it, is Lean's text. Run by
 * apps/refund/run.sh from apps/refund, which writes gen/java.
 */
public final class Conformance {
  public static void main(String[] args) throws Exception {
    List<String> traces = vectorTraces(Path.of("vectors/refund.json"));
    if (traces.size() <= 40) throw new AssertionError(traces.size() + " vectors, expected more than 40");
    for (String w : List.of("Refund.workflow", "Refund.reconciliation"))
      if (traces.stream().noneMatch(t -> text(t, "workflow").equals(w))) throw new AssertionError("no run of " + w);
    for (int i = 0; i < traces.size(); i++) checkSteps("vector " + i, traces.get(i));
    System.out.println("conformance: the steps of " + traces.size() + " runs are Lean's");
  }

  static void checkSteps(String where, String line) throws ReflectiveOperationException {
    String input = field(line, "input");
    var request = new Workflow.RefundRequest(text(input, "refundId"), text(input, "paymentId"), nat(input, "amountCents"), text(input, "reason"));
    var step = switch (text(line, "workflow")) {
      case "Refund.workflow" -> Workflow.start(request);
      case "Refund.reconciliation" -> Workflow.reconcile(request);
      default -> throw new AssertionError(where + ": workflow " + text(line, "workflow"));
    };
    var steps = elements(field(line, "steps"));
    for (int k = 0; k < steps.size(); k++) {
      String want = field(steps.get(k), "step");
      String got = json(step, Workflow.Step.class);
      if (!got.equals(want)) throw new AssertionError(where + ", step " + k + ":\n lean: " + want + "\n java: " + got);
      String response = field(steps.get(k), "response");
      if (response.equals("null")) {
        if (k != steps.size() - 1) throw new AssertionError(where + ": no response to step " + k);
        break;
      }
      if (!(step instanceof Workflow.Step.Await<Workflow.State, Workflow.Request, Workflow.Outcome> await))
        throw new AssertionError(where + ": step " + k + " is done, but Lean has a response to it");
      step = Workflow.resume(await.state(), response(response));
    }
  }

  /** {@code v} as Lean writes it: a number as a string of digits, a constructor's name as the "tag" before its fields. */
  static String json(Object v, Class<?> type) throws ReflectiveOperationException {
    if (v instanceof BigInteger || v instanceof String) return quoted(v.toString());
    var members = new ArrayList<String>();
    if (type.isInterface()) {
      String name = v.getClass().getSimpleName();
      if (name.equals("RecordValue")) name = "Record"; // the constructor `record`, a word of Java's
      members.add("\"tag\":" + quoted(name.substring(0, 1).toLowerCase() + name.substring(1)));
    }
    for (var c : v.getClass().getRecordComponents()) {
      Object x = c.getAccessor().invoke(v);
      members.add(quoted(c.getName()) + ":" + json(x, declared(x)));
    }
    return "{" + String.join(",", members) + "}";
  }

  /** The union that {@code x} is a constructor of, else its own class. */
  static Class<?> declared(Object x) {
    for (Class<?> i : x.getClass().getInterfaces()) if (i.isSealed()) return i;
    return x.getClass();
  }

  static String quoted(String s) {
    if (s.chars().anyMatch(c -> c < ' ' || c == '"' || c == '\\')) throw new AssertionError("text that JSON escapes: " + s);
    return '"' + s + '"';
  }

  static String text(String object, String key) {
    String raw = field(object, key);
    String s = raw.substring(1, raw.length() - 1);
    if (!quoted(s).equals(raw)) throw new AssertionError("not a string: " + raw);
    return s;
  }

  static BigInteger nat(String object, String key) {
    return new BigInteger(text(object, key));
  }

  static Workflow.Response response(String r) {
    return switch (text(r, "tag")) {
      case "payment" -> {
        String p = field(r, "payment");
        yield new Workflow.Response.Payment(p.equals("null") ? null
            : new Workflow.Payment(text(p, "id"), text(p, "customer"), nat(p, "amountCents"), nat(p, "refundedCents")));
      }
      case "provider" -> new Workflow.Response.Provider(result(field(r, "result")));
      case "timerFired" -> new Workflow.Response.TimerFired();
      case "recorded" -> new Workflow.Response.Recorded();
      case "lookup" -> new Workflow.Response.Lookup(lookup(field(r, "result")));
      case "notified" -> new Workflow.Response.Notified();
      default -> throw new AssertionError("response " + r);
    };
  }

  static Workflow.ProviderResult result(String r) {
    return switch (text(r, "tag")) {
      case "accepted" -> new Workflow.ProviderResult.Accepted(text(r, "ref"));
      case "declined" -> new Workflow.ProviderResult.Declined(text(r, "reason"));
      case "unavailable" -> new Workflow.ProviderResult.Unavailable();
      default -> throw new AssertionError("result " + r);
    };
  }

  static Workflow.Lookup lookup(String r) {
    return switch (text(r, "tag")) {
      case "found" -> new Workflow.Lookup.Found(text(r, "ref"));
      case "absent" -> new Workflow.Lookup.Absent();
      case "unavailable" -> new Workflow.Lookup.Unavailable();
      default -> throw new AssertionError("lookup " + r);
    };
  }

  /** The traces of vectors/refund.json: Lean writes one per line, between the array's brackets. */
  static List<String> vectorTraces(Path file) throws Exception {
    var out = new ArrayList<String>();
    for (String line : Files.readAllLines(file)) {
      if (line.endsWith(",")) line = line.substring(0, line.length() - 1);
      if (!line.startsWith("{")) continue;
      if (!line.endsWith("}")) throw new AssertionError("a vector that is not one trace on one line: " + line);
      out.add(line);
    }
    return out;
  }

  /** The raw text of member {@code key} of the JSON object {@code object}. */
  static String field(String object, String key) {
    for (String[] m : members(object)) if (m[0].equals(key)) return m[1];
    throw new AssertionError("no field " + key + " in " + object);
  }

  /** The raw text of each element of the JSON array {@code array}. */
  static List<String> elements(String array) {
    var out = new ArrayList<String>();
    for (String[] m : members(array)) out.add(m[1]);
    return out;
  }

  /**
   * The members of a JSON object or array as {key, raw value} pairs, in order
   * (the key is empty for an array element): the bytes of each value, as they
   * are in the text, with no parsing.
   */
  static List<String[]> members(String text) {
    var out = new ArrayList<String[]>();
    boolean object = text.charAt(0) == '{';
    int i = 1;
    int end = text.length() - 1;
    while (true) {
      i = skipWs(text, i);
      if (i >= end) break;
      String key = "";
      if (object) {
        int ke = stringEnd(text, i);
        key = text.substring(i + 1, ke - 1);
        i = skipWs(text, ke);
        if (text.charAt(i) != ':') throw new AssertionError("expected ':' in " + text);
        i = skipWs(text, i + 1);
      }
      int ve = valueEnd(text, i);
      out.add(new String[] {key, text.substring(i, ve)});
      i = skipWs(text, ve);
      if (i < end && text.charAt(i) == ',') i++;
    }
    return out;
  }

  private static int skipWs(String s, int i) {
    while (i < s.length() && Character.isWhitespace(s.charAt(i))) i++;
    return i;
  }

  /** The index just after the string that starts at {@code i} (a quote). */
  private static int stringEnd(String s, int i) {
    int j = i + 1;
    while (s.charAt(j) != '"') j += s.charAt(j) == '\\' ? 2 : 1;
    return j + 1;
  }

  /** The index just after the JSON value that starts at {@code i}. */
  private static int valueEnd(String s, int i) {
    if (s.charAt(i) == '"') return stringEnd(s, i);
    if (s.charAt(i) != '{' && s.charAt(i) != '[') {
      int j = i;
      while (j < s.length() && ",}] \t\r\n".indexOf(s.charAt(j)) < 0) j++;
      return j;
    }
    int depth = 0;
    int j = i;
    while (true) {
      char c = s.charAt(j);
      if (c == '"') j = stringEnd(s, j);
      else {
        if (c == '{' || c == '[') depth++;
        if (c == '}' || c == ']') depth--;
        j++;
        if (depth == 0) return j;
      }
    }
  }
}
