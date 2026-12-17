import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.math.BigInteger;
import refund.Workflow;

/*
 * The generated Java against Lean's own runs (vectors/refund.json, computed by
 * vectors/Vectors.lean). Fed Lean's responses, the generated workflow takes
 * Lean's steps, and the generated workflowTrace of the run is Lean's trace
 * text, byte for byte. Run by apps/refund/run.sh from apps/refund, which writes gen/java.
 */
public final class Conformance {
  public static void main(String[] args) throws Exception {
    List<String> traces = vectorTraces(Path.of("vectors/refund.json"));
    if (traces.size() <= 40) throw new AssertionError(traces.size() + " vectors, expected more than 40");
    for (int i = 0; i < traces.size(); i++) {
      String line = traces.get(i);
      String got = recordTrace(line);
      if (!got.equals(line))
        throw new AssertionError("vector " + i + " differs from Lean's trace text:\n lean: " + line + "\n java: " + got);
    }
    checkResponseToADoneRun();
    System.out.println("conformance: " + traces.size() + " traces, byte for byte Lean's");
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

  static <A> A ok(Workflow.Except<String, A> r) {
    if (r instanceof Workflow.Except.Ok<String, A> ok) return ok.a();
    throw new AssertionError(((Workflow.Except.Error<String, A>) r).a());
  }

  /** Runs the generated workflow (workflowStart, workflowNext) on a vector's input and responses; returns its trace. */
  static String recordTrace(String line) {
    var run = Workflow.workflowStart(ok(Workflow.decodeRefundRequest(field(line, "input"))));
    var steps = elements(field(line, "steps"));
    for (int k = 0; k < steps.size(); k++) {
      String response = field(steps.get(k), "response");
      if (response.equals("null")) break;
      if (!(run.step() instanceof Workflow.Step.Await<Workflow.State, Workflow.Request, Workflow.Outcome>))
        throw new AssertionError("step " + k + " is done, but Lean recorded a response after it");
      run = Workflow.workflowNext(run, ok(Workflow.decodeResponse(response)));
    }
    return Workflow.workflowTrace(run);
  }

  /**
   * Was "resume before start is an error": a run only comes from workflowStart
   * now. What is left to check is a run that is done: a response changes nothing.
   */
  static void checkResponseToADoneRun() {
    var run = Workflow.workflowStart(new Workflow.RefundRequest("re_1", "pay_1", BigInteger.ZERO, "x"));
    if (!(run.step() instanceof Workflow.Step.Done<Workflow.State, Workflow.Request, Workflow.Outcome>))
      throw new AssertionError("an amount of 0 is rejected at once");
    if (!Workflow.workflowTrace(Workflow.workflowNext(run, new Workflow.Response.Notified())).equals(Workflow.workflowTrace(run)))
      throw new AssertionError("a response to a done run changed its trace");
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
