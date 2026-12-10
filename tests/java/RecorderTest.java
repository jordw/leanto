// Fixtures.Recorder (Fixtures/Recorder.lean): the generated trace recorders
// against Lean's own traces (tests/vectors/recorder.json, from
// tests/vectors/Recorder.lean): fed Lean's input and responses, each recorder
// must write Lean's raw line, byte for byte -- escapes (quote, backslash,
// newline, tab, U+0001, non-BMP), Int/Float values, and the boxed Option/Unit
// responses included. The expected text is the raw line Lean wrote, never a
// re-encoding of the parsed value.
import static org.junit.jupiter.api.Assertions.assertEquals;

import fixtures.Recorder;
import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import lean.Lean;
import leanto.rt.Codecs;
import org.junit.jupiter.api.Test;

class RecorderTest {
  @Test
  void recorderTracesAreLeans() throws IOException {
    List<String> traces = new ArrayList<>();
    for (String line : Files.readAllLines(Path.of("tests/vectors/recorder.json"))) {
      if (line.endsWith(",")) line = line.substring(0, line.length() - 1);
      if (!line.startsWith("{")) continue;
      if (!line.endsWith("}")) throw new AssertionError("a trace that is not one trace on one line: " + line);
      traces.add(line);
    }
    assertEquals(6, traces.size());
    var opt = Codecs.option(Codecs.STRING);
    for (int i = 0; i < traces.size(); i++) {
      String line = traces.get(i);
      String workflow = field(line, "workflow");
      workflow = workflow.substring(1, workflow.length() - 1);
      var steps = elements(field(line, "steps"));
      if (workflow.equals("Fixtures.Recorder.echoWorkflow")) {
        var run = Recorder.echoWorkflowRecorder();
        var step = run.start(Recorder.EchoInput.CODEC.decode(field(line, "input")));
        for (int k = 0; k < steps.size(); k++) {
          String raw = field(steps.get(k), "response");
          if (raw.equals("null")) break;
          if (!(step instanceof Lean.Leanto_Step.Await<Recorder.EchoState, Recorder.EchoRequest,
                  Recorder.EchoOutcome> aw))
            throw new AssertionError("trace " + i + " step " + k + " is done, but Lean recorded a response after it");
          step = run.resume(aw.state(), opt.decode(unboxed(raw)));
        }
        assertEquals(line, run.text(), "trace " + i);
      } else {
        assertEquals("Fixtures.Recorder.tickWorkflow", workflow);
        var run = Recorder.tickWorkflowRecorder();
        var step = run.start(Recorder.TickInput.CODEC.decode(field(line, "input")));
        for (int k = 0; k < steps.size(); k++) {
          String raw = field(steps.get(k), "response");
          if (raw.equals("null")) break;
          if (!(step instanceof Lean.Leanto_Step.Await<Recorder.TickState, Recorder.TickRequest, String> aw))
            throw new AssertionError("trace " + i + " step " + k + " is done, but Lean recorded a response after it");
          step = run.resume(aw.state(), Codecs.UNIT.decode(unboxed(raw)));
        }
        assertEquals(line, run.text(), "trace " + i);
      }
    }
  }

  /** The response inside Lean's boxing ({@code {"some": ...}} for a nullable response). */
  static String unboxed(String raw) {
    return raw.startsWith("{") ? field(raw, "some") : raw;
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
    while (i < s.length() && (s.charAt(i) == ' ' || s.charAt(i) == '\t' || s.charAt(i) == '\r' || s.charAt(i) == '\n')) i++;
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
