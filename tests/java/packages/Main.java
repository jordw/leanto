// Two libraries generated separately with different `--package` prefixes
// (a.one: Fixtures.Cases, b.two: Examples.Semver; tests/java/packages/run.sh),
// on one classpath: each keeps its own Lean library helpers (`<prefix>.lean`)
// and, with --runtime file, its own runtime. Every result must be Lean's
// (tests/vectors/cases.json, semver.json).
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.Map;

public final class Main {
  private Main() {}

  @SuppressWarnings("unchecked")
  public static void main(String[] args) throws Exception {
    int n = 0;
    List<Map<String, Object>> cases =
        (List<Map<String, Object>>) Json.parse(Files.readString(Path.of(args[0], "cases.json")));
    for (Map<String, Object> c : cases) {
      String which = (String) c.get("which"), arg = (String) c.get("arg");
      String got = a.one.fixtures.Cases.run(which, arg);
      if (!got.equals(c.get("result"))) throw new AssertionError(which + "(" + arg + ") = " + got + ", Lean: " + c.get("result"));
      n++;
    }
    Map<String, Object> semver = (Map<String, Object>) Json.parse(Files.readString(Path.of(args[0], "semver.json")));
    for (Map<String, Object> c : (List<Map<String, Object>>) semver.get("satisfies")) {
      var v = b.two.examples.Semver.Version_parse((String) c.get("version")).orElseThrow();
      boolean got = b.two.examples.Semver.satisfies((String) c.get("range"), v);
      if (got != (Boolean) c.get("result")) throw new AssertionError(c + ": " + got);
      n++;
    }
    System.out.println(n + " results as Lean's");
  }
}
