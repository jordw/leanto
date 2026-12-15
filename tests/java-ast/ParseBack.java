// Parse-back check for the Java AST printer (Leanto/Backend/JavaAst.lean).
//
// usage: java tests/java-ast/ParseBack.java <log>
//
// <log> is what LEANTO_JAVA_AST_LOG collected while leanto generated Java: one
// line per function body, tab separated: name, the body as printed, the body
// with every hole of every template in parentheses (both escaped: \\, \n, \t).
// javac's own parser (the JDK's com.sun.source API) reads each text inside a
// method, the parentheses are dropped, and the two syntax trees must be the
// same. The fully parenthesised text fixes the tree the printer meant (one
// node per tree node, its grouping explicit), so a mismatch means the printed
// text, read by Java, groups differently from the tree it was printed from.
import com.sun.source.tree.*;
import com.sun.source.util.JavacTask;
import com.sun.source.util.TreeScanner;
import java.io.IOException;
import java.net.URI;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import javax.tools.DiagnosticCollector;
import javax.tools.JavaCompiler;
import javax.tools.JavaFileObject;
import javax.tools.SimpleJavaFileObject;
import javax.tools.ToolProvider;

public final class ParseBack {
  private ParseBack() {}

  static String unescape(String s) {
    StringBuilder b = new StringBuilder();
    for (int i = 0; i < s.length(); i++) {
      char c = s.charAt(i);
      if (c == '\\' && i + 1 < s.length()) {
        char d = s.charAt(++i);
        b.append(d == 'n' ? '\n' : d == 't' ? '\t' : d);
      } else b.append(c);
    }
    return b.toString();
  }

  /** The tree's structure, parentheses dropped: kind, the name or value a leaf carries, children. */
  static final class Dump extends TreeScanner<Void, StringBuilder> {
    @Override
    public Void scan(Tree t, StringBuilder sb) {
      if (t == null) {
        sb.append('_');
        return null;
      }
      if (t instanceof ParenthesizedTree p) return scan(p.getExpression(), sb);
      sb.append(t.getKind());
      String leaf = switch (t) {
        case IdentifierTree i -> i.getName().toString();
        case MemberSelectTree m -> m.getIdentifier().toString();
        case MemberReferenceTree m -> m.getName().toString();
        case LiteralTree l -> String.valueOf(l.getValue());
        case VariableTree v -> v.getName().toString();
        case PrimitiveTypeTree p -> p.getPrimitiveTypeKind().toString();
        case ModifiersTree m -> m.getFlags().toString();
        case BreakTree br -> String.valueOf(br.getLabel());
        case ContinueTree co -> String.valueOf(co.getLabel());
        case CaseTree ca -> ca.getCaseKind().toString();
        default -> null;
      };
      if (leaf != null) sb.append('[').append(leaf).append(']');
      sb.append('(');
      t.accept(this, sb);
      sb.append(')');
      return null;
    }
  }

  static final class Src extends SimpleJavaFileObject {
    final String text;

    Src(String name, String text) {
      super(URI.create("string:///" + name + ".java"), JavaFileObject.Kind.SOURCE);
      this.text = text;
    }

    @Override
    public CharSequence getCharContent(boolean ignore) {
      return text;
    }
  }

  public static void main(String[] args) throws IOException {
    List<String> lines = Files.readAllLines(Path.of(args[0]), StandardCharsets.UTF_8);
    List<String[]> cases = new ArrayList<>();
    for (String l : lines) {
      String[] p = l.split("\t", -1);
      if (p.length != 3) {
        System.err.println("java-ast: a log line without three fields: " + l);
        System.exit(1);
      }
      cases.add(p);
    }
    // all bodies in one compilation unit per form: one parse each
    StringBuilder printed = new StringBuilder("class W {\n");
    StringBuilder canon = new StringBuilder("class W {\n");
    for (int i = 0; i < cases.size(); i++) {
      printed.append("void m").append(i).append("() {\n").append(unescape(cases.get(i)[1])).append("}\n");
      canon.append("void m").append(i).append("() {\n").append(unescape(cases.get(i)[2])).append("}\n");
    }
    printed.append("}\n");
    canon.append("}\n");
    List<String> a = bodies("Printed", printed.toString());
    List<String> b = bodies("Canon", canon.toString());
    if (a.size() != cases.size() || b.size() != cases.size()) {
      System.err.println("java-ast: parsed " + a.size() + " and " + b.size() + " bodies of " + cases.size());
      System.exit(1);
    }
    int bad = 0;
    for (int i = 0; i < cases.size(); i++) {
      if (!a.get(i).equals(b.get(i))) {
        if (bad < 10) {
          System.err.println("java-ast: " + cases.get(i)[0] + ": the printed body parses to another tree than its tree");
          System.err.println("  printed:   " + a.get(i));
          System.err.println("  its tree:  " + b.get(i));
        }
        bad++;
      }
    }
    if (bad > 0) {
      System.err.println("java-ast: " + bad + " of " + cases.size() + " bodies differ");
      System.exit(1);
    }
    System.out.println("java-ast: " + cases.size() + " printed bodies parse (javac) to the trees they were printed from");
  }

  static List<String> bodies(String name, String text) throws IOException {
    JavaCompiler jc = ToolProvider.getSystemJavaCompiler();
    DiagnosticCollector<JavaFileObject> diags = new DiagnosticCollector<>();
    JavacTask task = (JavacTask) jc.getTask(null, null, diags, List.of("--release", "21"), null,
        List.of(new Src(name, text)));
    List<String> out = new ArrayList<>();
    for (CompilationUnitTree cu : task.parse()) {
      for (Tree t : cu.getTypeDecls()) {
        for (Tree m : ((ClassTree) t).getMembers()) {
          if (m instanceof MethodTree mt) {
            StringBuilder sb = new StringBuilder();
            new Dump().scan(mt.getBody(), sb);
            out.add(sb.toString());
          }
        }
      }
    }
    if (!diags.getDiagnostics().isEmpty()) {
      diags.getDiagnostics().stream().limit(10).forEach(d -> System.err.println("java-ast (" + name + "): " + d));
      System.exit(1);
    }
    return out;
  }
}
