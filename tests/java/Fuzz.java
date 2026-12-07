// The differential fuzzer's Java driver (port of tests/ts/fuzz.ts; see
// tests/fuzz/README.md): reads cases (one JSON object per line: id, probe,
// input) from the file named by its argument and prints one result per line:
// the probe's output encoded by the generated codec, `reject` when the input
// does not decode (a DecodeError), or `crash` for anything else (a
// StackOverflowError included). bin/fuzz compares the results with Lean's.
// Not a test class.

import fixtures.Fuzz.AliasIn;
import fixtures.Fuzz.CharIn;
import fixtures.Fuzz.CharOut;
import fixtures.Fuzz.FloatIn;
import fixtures.Fuzz.FloatOut;
import fixtures.Fuzz.FuzzCase;
import fixtures.Fuzz.FuzzResult;
import fixtures.Fuzz.IntIn;
import fixtures.Fuzz.IntOut;
import fixtures.Fuzz.ListIn;
import fixtures.Fuzz.ListOut;
import fixtures.Fuzz.Mach;
import fixtures.Fuzz.MapIn;
import fixtures.Fuzz.MapOut;
import fixtures.Fuzz.NatIn;
import fixtures.Fuzz.NatOut;
import fixtures.Fuzz.OpIn;
import fixtures.Fuzz.OptIn;
import fixtures.Fuzz.OptOut;
import fixtures.Fuzz.Rec;
import fixtures.Fuzz.SIn;
import fixtures.Fuzz.S8Out;
import fixtures.Fuzz.S16Out;
import fixtures.Fuzz.S32Out;
import fixtures.Fuzz.S64Out;
import fixtures.Fuzz.SOut;
import fixtures.Fuzz.StrIn;
import fixtures.Fuzz.StrOut;
import fixtures.Fuzz.Text;
import fixtures.Fuzz.TreeIn;
import fixtures.Fuzz.TreeStats;
import fixtures.Fuzz.UIn;
import fixtures.Fuzz.UOut;
import java.io.IOException;
import java.io.PrintStream;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.HashMap;
import java.util.Map;
import java.util.function.Function;
import java.util.function.Supplier;
import leanto.rt.Codec;
import leanto.rt.DecodeError;

final class Fuzz {
  private Fuzz() {}

  /** A probe: decodes its input, and returns how to run it and encode the output. */
  private interface Probe {
    Supplier<String> decode(String text);
  }

  private static <I, O> Probe probe(Codec<I> in, Function<I, O> f, Codec<O> out) {
    return text -> {
      I x = in.decode(text);
      return () -> out.encode(f.apply(x));
    };
  }

  private static final Map<String, Probe> PROBES = new HashMap<>();

  static {
    PROBES.put("natProbe", probe(NatIn.CODEC, fixtures.Fuzz::natProbe, NatOut.CODEC));
    PROBES.put("intProbe", probe(IntIn.CODEC, fixtures.Fuzz::intProbe, IntOut.CODEC));
    PROBES.put("uintProbe", probe(UIn.CODEC, fixtures.Fuzz::uintProbe, UOut.CODEC));
    PROBES.put("sintProbe", probe(SIn.CODEC, fixtures.Fuzz::sintProbe, SOut.CODEC));
    PROBES.put("optProbe", probe(OptIn.CODEC, fixtures.Fuzz::optProbe, OptOut.CODEC));
    PROBES.put("charProbe", probe(CharIn.CODEC, fixtures.Fuzz::charProbe, CharOut.CODEC));
    PROBES.put("strProbe", probe(StrIn.CODEC, fixtures.Fuzz::strProbe, StrOut.CODEC));
    PROBES.put("strsProbe", probe(OpIn.CODEC, fixtures.Fuzz::strsProbe, Text.CODEC));
    PROBES.put("posProbe", probe(OpIn.CODEC, fixtures.Fuzz::posProbe, Text.CODEC));
    PROBES.put("casesProbe", probe(OpIn.CODEC, fixtures.Fuzz::casesProbe, Text.CODEC));
    PROBES.put("listProbe", probe(ListIn.CODEC, fixtures.Fuzz::listProbe, ListOut.CODEC));
    PROBES.put("mapProbe", probe(MapIn.CODEC, fixtures.Fuzz::mapProbe, MapOut.CODEC));
    PROBES.put("aliasProbe", probe(AliasIn.CODEC, fixtures.Fuzz::aliasProbe, Mach.CODEC));
    PROBES.put("echoRec", probe(Rec.CODEC, fixtures.Fuzz::echoRec, Rec.CODEC));
    PROBES.put("echoTree", probe(TreeIn.CODEC, fixtures.Fuzz::echoTree, TreeIn.CODEC));
    PROBES.put("treeSummary", probe(TreeIn.CODEC, fixtures.Fuzz::treeSummary, TreeStats.CODEC));
    PROBES.put("floatProbe", probe(FloatIn.CODEC, fixtures.Fuzz::floatProbe, FloatOut.CODEC));
  }

  private static String errText(Throwable e) {
    String s = e.getClass().getSimpleName() + ": " + e.getMessage();
    return s.length() > 2000 ? s.substring(0, 2000) : s;
  }

  // Throwable: a StackOverflowError is a crash to report
  private static FuzzResult run(FuzzCase c) {
    Probe p = PROBES.get(c.probe());
    if (p == null) {
      return new FuzzResult(c.id(), "crash", "no probe " + c.probe());
    }
    Supplier<String> run;
    try {
      run = p.decode(c.input());
    } catch (DecodeError e) {
      return new FuzzResult(c.id(), "reject", errText(e));
    } catch (Throwable e) {
      return new FuzzResult(c.id(), "crash", "decoding: " + errText(e));
    }
    try {
      return new FuzzResult(c.id(), "ok", run.get());
    } catch (Throwable e) {
      return new FuzzResult(c.id(), "crash", errText(e));
    }
  }

  public static void main(String[] args) throws IOException {
    PrintStream out = new PrintStream(System.out, true, StandardCharsets.UTF_8);
    for (String line : Files.readString(Path.of(args[0]), StandardCharsets.UTF_8).split("\n", -1)) {
      if (line.isEmpty()) {
        continue;
      }
      out.println(FuzzResult.CODEC.encode(run(FuzzCase.CODEC.decode(line))));
    }
  }
}
