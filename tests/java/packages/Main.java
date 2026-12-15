// Two libraries generated separately with different `--package` prefixes
// (a.one: Fixtures.Cases, b.two: Examples.Semver; tests/java/packages/run.sh),
// on one classpath: each keeps its own Lean library helpers (`<prefix>.lean`)
// and, with --runtime file, its own runtime. Every result must be Lean's
// (tests/vectors/cases.json, semver.json), or for a recursion past the
// stack the runtime's RecursionTooDeepException (docs/limitations.md).
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.Map;

public final class Main {
  private Main() {}

  @SuppressWarnings("unchecked")
  public static void main(String[] args) throws Exception {
    int n = 0;
    int deep = 0;
    List<Map<String, Object>> cases =
        (List<Map<String, Object>>) Json.parse(Files.readString(Path.of(args[0], "cases.json")));
    for (Map<String, Object> c : cases) {
      String which = (String) c.get("which"), arg = (String) c.get("arg");
      String got;
      try {
        got = a.one.fixtures.Cases.run(which, arg);
      } catch (RuntimeException e) {
        // a recursion past this thread's stack (CasesTest checks which):
        // the runtime's error, under either runtime's package
        if (!e.getClass().getSimpleName().equals("RecursionTooDeepException")) throw e;
        deep++;
        continue;
      }
      if (!got.equals(c.get("result"))) throw new AssertionError(which + "(" + arg + ") = " + got + ", Lean: " + c.get("result"));
      n++;
    }
    Map<String, Object> semver = (Map<String, Object>) Json.parse(Files.readString(Path.of(args[0], "semver.json")));
    for (Map<String, Object> c : (List<Map<String, Object>>) semver.get("satisfies")) {
      var v = b.two.examples.Semver.versionParse((String) c.get("version")).orElseThrow();
      boolean got = b.two.examples.Semver.satisfies((String) c.get("range"), v);
      if (got != (Boolean) c.get("result")) throw new AssertionError(c + ": " + got);
      n++;
    }
    System.out.println(n + " results as Lean's, " + deep + " recursions too deep for the stack");
  }
}
