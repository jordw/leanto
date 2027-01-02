// What Java's printer writes, against javac's own parser (com.sun.source), and run.
//
//	java -cp <classes> Check <part> < <lines>        each tree is what javac finds in its text
//	java -cp <classes> Check -show < <lines>         what javac finds in each text
//
// A line is {"id", "text", "tree"}: text is a method's body, and tree the list of its statements; or, with "kind": "file", text is a whole
// file. A last line {"end": n} says how many lines there were before it. With "value", the body is also compiled and run, and what it returns
// has to be that: ["str", [character, ...]] or ["num", digits]. Lines with "fault" hold what a printer with that fault writes: a line before
// them names all faults, and each has to have a text that is not read as its tree. Numbers are strings of digits everywhere.
//
//	["id", x]  ["bool", "true" | "false"]  ["null"]  ["int", digits]  ["long", digits, with a sign]  ["chr", code]  ["str", s]
//	["un", op, e]  ["bin", op, a, b]  ["cond", q, a, b]  ["call", f, [e, ...]]  ["mem", e, f]  ["idx", e, i]  ["new", c, diamond, [e, ...]]
//	["newarray", type of an element, n]  ["class", type]  ["is", e, type, name | null]  ["cast", type, e]  ["lambda", x, e]
//
//	["decl", type, x, e | null]  ["set", l, e]  ["ret", e]  ["throw", e]  ["run", e]  ["continue"]  ["block", body]  ["if", q, then, else]
//	["while", q, body]  ["for", type, x, e, body]  ["switch", e, [[label, body], ...], default | null]
//	label: ["consts", [name, ...]] or ["type", type, name]
//
// A file is ["file", [comment line, ...], package, [import, ...], class]. A member of a class is
//
//	["field", doc, mods, type, x, e | null]  ["ctor", notes, mods, params | null, body]
//	["method", doc, notes, mods, [type parameter, ...], type, name, [[type, name], ...], body]  ["enum", doc, mods, name, [constant, ...]]
//	["record", doc, mods, name, [type parameter, ...], [[type, name], ...], [type, ...], [member, ...]]
//	["union", doc, mods, name, [type parameter, ...], [member, ...]]
//	["cls", doc, mods, name, [type parameter, ...], type | null, [type, ...], [member, ...]]
//
// where a doc is the words of a comment, mods are sorted, and notes are the annotations as they are written.
// Anything else is ["other", what], which no tree is.

import com.sun.source.tree.*;
import com.sun.source.util.DocTrees;
import com.sun.source.util.JavacTask;
import com.sun.source.util.SourcePositions;
import com.sun.source.util.TreePath;
import java.io.BufferedReader;
import java.io.ByteArrayOutputStream;
import java.io.IOException;
import java.io.InputStreamReader;
import java.io.OutputStream;
import java.net.URI;
import java.nio.charset.StandardCharsets;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.TreeSet;
import javax.tools.Diagnostic;
import javax.tools.DiagnosticCollector;
import javax.tools.FileObject;
import javax.tools.ForwardingJavaFileManager;
import javax.tools.JavaFileManager;
import javax.tools.JavaFileObject;
import javax.tools.SimpleJavaFileObject;
import javax.tools.ToolProvider;

public class Check {
  static List<Object> node(Object... xs) { return Arrays.asList(xs); }
  static <A> List<Object> each(List<? extends A> l, java.util.function.Function<A, Object> f) {
    var out = new ArrayList<Object>();
    for (A a : l) out.add(f.apply(a));
    return out;
  }
  static Object other(Object o) { return node("other", o.getClass().getSimpleName()); }

  static final class Source extends SimpleJavaFileObject {
    final String text;
    Source(String name, String text) {
      super(URI.create("string:///" + name + ".java"), Kind.SOURCE);
      this.text = text;
    }
    @Override public CharSequence getCharContent(boolean ignore) { return text; }
  }

  /** One file's tree as JSON. */
  static final class Reading {
    final CompilationUnitTree unit;
    final SourcePositions at;
    final DocTrees docs;
    final String text;
    Reading(CompilationUnitTree unit, DocTrees docs, String text) {
      this.unit = unit;
      this.docs = docs;
      this.at = docs.getSourcePositions();
      this.text = text;
    }

    String source(Tree t) {
      int a = (int) at.getStartPosition(unit, t), b = (int) at.getEndPosition(unit, t);
      return a < 0 || b < a ? "" : text.substring(a, b);
    }

    String type(Tree t) {
      return switch (t) {
        case null -> "?none";
        case IdentifierTree i -> i.getName().toString();
        case MemberSelectTree m -> type(m.getExpression()) + "." + m.getIdentifier();
        case PrimitiveTypeTree p -> p.getPrimitiveTypeKind().name().toLowerCase();
        case ParameterizedTypeTree p -> type(p.getType()) + "<" + String.join(",", p.getTypeArguments().stream().map(this::type).toList()) + ">";
        case ArrayTypeTree a -> type(a.getType()) + (source(a).endsWith("...") ? "..." : "[]");
        case WildcardTree w when w.getKind() == Tree.Kind.UNBOUNDED_WILDCARD -> "?";
        case WildcardTree w when w.getKind() == Tree.Kind.EXTENDS_WILDCARD -> "? extends " + type(w.getBound());
        default -> "?" + t.getKind();
      };
    }

    static final Map<Tree.Kind, String> UNARY = Map.of(Tree.Kind.LOGICAL_COMPLEMENT, "!", Tree.Kind.BITWISE_COMPLEMENT, "~", Tree.Kind.UNARY_MINUS, "-");
    static final Map<Tree.Kind, String> BINARY = Map.ofEntries(
        Map.entry(Tree.Kind.CONDITIONAL_OR, "||"), Map.entry(Tree.Kind.CONDITIONAL_AND, "&&"), Map.entry(Tree.Kind.OR, "|"), Map.entry(Tree.Kind.XOR, "^"),
        Map.entry(Tree.Kind.AND, "&"), Map.entry(Tree.Kind.EQUAL_TO, "=="), Map.entry(Tree.Kind.NOT_EQUAL_TO, "!="), Map.entry(Tree.Kind.LESS_THAN, "<"),
        Map.entry(Tree.Kind.LESS_THAN_EQUAL, "<="), Map.entry(Tree.Kind.GREATER_THAN, ">"), Map.entry(Tree.Kind.GREATER_THAN_EQUAL, ">="),
        Map.entry(Tree.Kind.LEFT_SHIFT, "<<"), Map.entry(Tree.Kind.RIGHT_SHIFT, ">>"), Map.entry(Tree.Kind.UNSIGNED_RIGHT_SHIFT, ">>>"),
        Map.entry(Tree.Kind.PLUS, "+"), Map.entry(Tree.Kind.MINUS, "-"), Map.entry(Tree.Kind.MULTIPLY, "*"), Map.entry(Tree.Kind.DIVIDE, "/"),
        Map.entry(Tree.Kind.REMAINDER, "%"));

    Object maybe(ExpressionTree e) { return e == null ? null : expr(e); }

    Object literal(LiteralTree l) {
      return switch (l.getValue()) {
        case null -> node("null");
        // (javac makes one number of `-` and the digits after it)
        case Integer n when source(l).startsWith("-") -> node("un", "-", node("int", Long.toString(-(long) n)));
        case Long n when source(l).startsWith("-") -> node("un", "-", node("long", Long.toString(-n)));
        case Integer n -> node("int", Integer.toString(n));
        case Long n -> node("long", Long.toString(n));
        case Character c -> node("chr", Integer.toString(c));
        case Boolean b -> node("bool", b.toString());
        case String s -> node("str", s);
        default -> other(l);
      };
    }

    Object expr(ExpressionTree e) {
      return switch (e) {
        case ParenthesizedTree p -> expr(p.getExpression());
        case IdentifierTree i -> node("id", i.getName().toString());
        case LiteralTree l -> literal(l);
        case UnaryTree u when UNARY.containsKey(u.getKind()) -> node("un", UNARY.get(u.getKind()), expr(u.getExpression()));
        case BinaryTree b when BINARY.containsKey(b.getKind()) -> node("bin", BINARY.get(b.getKind()), expr(b.getLeftOperand()), expr(b.getRightOperand()));
        case ConditionalExpressionTree c -> node("cond", expr(c.getCondition()), expr(c.getTrueExpression()), expr(c.getFalseExpression()));
        case MethodInvocationTree m when m.getTypeArguments().isEmpty() -> node("call", expr(m.getMethodSelect()), each(m.getArguments(), this::expr));
        case MemberSelectTree m when m.getIdentifier().contentEquals("class") -> node("class", type(m.getExpression()));
        case MemberSelectTree m -> node("mem", expr(m.getExpression()), m.getIdentifier().toString());
        case ArrayAccessTree a -> node("idx", expr(a.getExpression()), expr(a.getIndex()));
        case NewClassTree n when n.getClassBody() == null && n.getEnclosingExpression() == null && n.getTypeArguments().isEmpty() -> {
          var id = n.getIdentifier();
          boolean diamond = id instanceof ParameterizedTypeTree p && p.getTypeArguments().isEmpty();
          yield node("new", type(diamond ? ((ParameterizedTypeTree) id).getType() : id), diamond, each(n.getArguments(), this::expr));
        }
        case NewArrayTree n when n.getInitializers() == null && n.getDimensions().size() == 1 && n.getAnnotations().isEmpty() ->
            node("newarray", type(n.getType()), expr(n.getDimensions().getFirst()));
        case TypeCastTree c -> node("cast", type(c.getType()), expr(c.getExpression()));
        case InstanceOfTree i when i.getPattern() == null -> node("is", expr(i.getExpression()), type(i.getType()), null);
        case InstanceOfTree i when i.getPattern() instanceof BindingPatternTree b && plain(b.getVariable().getModifiers()) ->
            node("is", expr(i.getExpression()), type(b.getVariable().getType()), b.getVariable().getName().toString());
        case LambdaExpressionTree l when l.getParameters().size() == 1 && l.getBody() instanceof ExpressionTree b && source(l).startsWith(l.getParameters().getFirst().getName().toString()) ->
            node("lambda", l.getParameters().getFirst().getName().toString(), expr(b));
        default -> other(e);
      };
    }

    static boolean plain(ModifiersTree m) { return m.getFlags().isEmpty() && m.getAnnotations().isEmpty(); }

    List<Object> block(List<? extends StatementTree> ss) { return each(ss, this::stmt); }
    Object braced(StatementTree s) { return s instanceof BlockTree b && !b.isStatic() ? block(b.getStatements()) : other(s); }

    Object stmt(StatementTree s) {
      return switch (s) {
        case VariableTree v when plain(v.getModifiers()) && v.getType() != null -> node("decl", type(v.getType()), v.getName().toString(), maybe(v.getInitializer()));
        case ExpressionStatementTree e when e.getExpression() instanceof AssignmentTree a -> node("set", expr(a.getVariable()), expr(a.getExpression()));
        case ExpressionStatementTree e -> node("run", expr(e.getExpression()));
        case ReturnTree r when r.getExpression() != null -> node("ret", expr(r.getExpression()));
        case ThrowTree t -> node("throw", expr(t.getExpression()));
        case ContinueTree c when c.getLabel() == null -> node("continue");
        case BlockTree b -> node("block", braced(b));
        case IfTree i -> {
          var no = i.getElseStatement();
          yield node("if", expr(i.getCondition()), braced(i.getThenStatement()), no == null ? List.of() : no instanceof IfTree ? List.of(stmt(no)) : braced(no));
        }
        case WhileLoopTree w -> node("while", expr(w.getCondition()), braced(w.getStatement()));
        case EnhancedForLoopTree f when plain(f.getVariable().getModifiers()) && f.getVariable().getType() != null ->
            node("for", type(f.getVariable().getType()), f.getVariable().getName().toString(), expr(f.getExpression()), braced(f.getStatement()));
        case SwitchTree w -> {
          var cs = new ArrayList<Object>();
          Object last = null;
          for (var c : w.getCases()) {
            if (c.getCaseKind() != CaseTree.CaseKind.RULE || c.getGuard() != null || last != null || !(c.getBody() instanceof BlockTree body)) {
              cs.add(other(c));
              continue;
            }
            var ls = c.getLabels();
            if (ls.size() == 1 && ls.getFirst() instanceof DefaultCaseLabelTree) last = braced(body);
            else if (ls.size() == 1 && ls.getFirst() instanceof PatternCaseLabelTree p && p.getPattern() instanceof BindingPatternTree b && plain(b.getVariable().getModifiers()))
              cs.add(node(node("type", type(b.getVariable().getType()), b.getVariable().getName().toString()), braced(body)));
            else
              cs.add(node(node("consts", each(ls, (CaseLabelTree l) -> l instanceof ConstantCaseLabelTree k && k.getConstantExpression() instanceof IdentifierTree i ? i.getName().toString() : other(l))), braced(body)));
          }
          // (the switch's `(e)` is a pair of parentheses of the tree's)
          yield node("switch", expr(w.getExpression()), cs, last);
        }
        default -> other(s);
      };
    }

    /** The words of a declaration's comment, without the `*` before a line. */
    List<Object> doc(Tree t) {
      String c = docs.getDocComment(TreePath.getPath(unit, t));
      var out = new ArrayList<Object>();
      if (c != null)
        for (var line : c.split("\n"))
          for (var w : line.replaceAll("^[\\s*]+", "").split("\\s+"))
            if (!w.isEmpty()) out.add(w.replace("&#92;", "\\").replace("&#47;", "/"));
      return out;
    }
    List<Object> notes(ModifiersTree m) { return each(m.getAnnotations(), this::source); }
    List<Object> mods(ModifiersTree m) {
      var out = new TreeSet<String>();
      for (var f : m.getFlags()) out.add(f.toString());
      return new ArrayList<>(out);
    }
    List<Object> typeParams(List<? extends TypeParameterTree> ps) {
      return each(ps, (TypeParameterTree p) -> p.getBounds().isEmpty() && p.getAnnotations().isEmpty() ? p.getName().toString() : other(p));
    }
    Object param(VariableTree p) { return plain(p.getModifiers()) ? node(type(p.getType()), p.getName().toString()) : other(p); }

    Object member(Tree t, ClassTree of) {
      return switch (t) {
        case VariableTree v -> node("field", doc(v), mods(v.getModifiers()), type(v.getType()), v.getName().toString(), maybe(v.getInitializer()));
        case MethodTree m when m.getName().contentEquals("<init>") && m.getThrows().isEmpty() -> {
          // (a record's short constructor has parameters that its text doesn't say)
          var mods = m.getModifiers();
          long from = mods.getFlags().isEmpty() && mods.getAnnotations().isEmpty() ? at.getStartPosition(unit, m) : at.getEndPosition(unit, mods);
          boolean listed = text.substring((int) from, (int) at.getStartPosition(unit, m.getBody())).contains("(");
          yield node("ctor", notes(mods), mods(mods), listed ? each(m.getParameters(), this::param) : null, braced(m.getBody()));
        }
        case MethodTree m when m.getReturnType() != null && m.getBody() != null && m.getThrows().isEmpty() && m.getReceiverParameter() == null ->
            node("method", doc(m), notes(m.getModifiers()), mods(m.getModifiers()), typeParams(m.getTypeParameters()), type(m.getReturnType()), m.getName().toString(),
                each(m.getParameters(), this::param), braced(m.getBody()));
        case ClassTree c -> klass(c);
        default -> other(t);
      };
    }

    Object klass(ClassTree c) {
      var mods = c.getModifiers();
      var name = c.getSimpleName().toString();
      if (!mods.getAnnotations().isEmpty() || !c.getPermitsClause().isEmpty()) return other(c);
      List<Object> has = new ArrayList<>(), components = new ArrayList<>(), constants = new ArrayList<>();
      for (var m : c.getMembers()) {
        if (c.getKind() == Tree.Kind.RECORD && m instanceof VariableTree v && !v.getModifiers().getFlags().contains(javax.lang.model.element.Modifier.STATIC))
          components.add(node(type(v.getType()), v.getName().toString()));
        else if (c.getKind() == Tree.Kind.ENUM && m instanceof VariableTree v && v.getInitializer() instanceof NewClassTree n && n.getClassBody() == null && n.getArguments().isEmpty())
          constants.add(v.getName().toString());
        else has.add(member(m, c));
      }
      var ext = c.getExtendsClause() == null ? null : type(c.getExtendsClause());
      var of = each(c.getImplementsClause(), this::type);
      return switch (c.getKind()) {
        case ENUM -> has.isEmpty() && of.isEmpty() && c.getTypeParameters().isEmpty() ? node("enum", doc(c), mods(mods), name, constants) : other(c);
        case RECORD -> node("record", doc(c), mods(mods), name, typeParams(c.getTypeParameters()), components, of, has);
        case INTERFACE -> ext == null && of.isEmpty() ? node("union", doc(c), mods(mods), name, typeParams(c.getTypeParameters()), has) : other(c);
        case CLASS -> node("cls", doc(c), mods(mods), name, typeParams(c.getTypeParameters()), ext, of, has);
        default -> other(c);
      };
    }

    Object file() {
      var note = new ArrayList<Object>();
      for (var l : text.split("\n")) {
        if (!l.startsWith("//")) break;
        note.add(l.substring(2).strip());
      }
      if (unit.getPackage() == null || unit.getTypeDecls().size() != 1 || !(unit.getTypeDecls().getFirst() instanceof ClassTree c)) return other(unit);
      return node("file", note, expression(unit.getPackage().getPackageName()), each(unit.getImports(), (ImportTree i) -> i.isStatic() ? other(i) : expression(i.getQualifiedIdentifier())), klass(c));
    }
    String expression(Tree t) { return type(t); }

    Object body() {
      if (unit.getTypeDecls().size() != 1 || !(unit.getTypeDecls().getFirst() instanceof ClassTree c) || c.getMembers().size() != 1
          || !(c.getMembers().getFirst() instanceof MethodTree m)) return other(unit);
      return braced(m.getBody());
    }
  }

  // (the release that the generated code is compiled for)
  static final List<String> OPTIONS = List.of("-proc:none", "-XDallowStringFolding=false", "-Xmaxerrs", "1000000", "--release", "21");

  /** What javac finds in each text: its tree, or why it is no Java. */
  static List<Object> parse(List<Map<?, ?>> lines) throws IOException {
    var out = new ArrayList<>();
    var compiler = ToolProvider.getSystemJavaCompiler();
    for (int from = 0; from < lines.size(); from += 1000) {
      var batch = lines.subList(from, Math.min(from + 1000, lines.size()));
      var sources = new ArrayList<Source>();
      for (int i = 0; i < batch.size(); i++) {
        var text = (String) batch.get(i).get("text");
        sources.add(new Source("P" + i, "file".equals(batch.get(i).get("kind")) ? text : "class P { void f() {\n" + text + "\n} }\n"));
      }
      var errors = new DiagnosticCollector<JavaFileObject>();
      var task = (JavacTask) compiler.getTask(null, null, errors, OPTIONS, null, sources);
      var docs = DocTrees.instance(task);
      var units = new HashMap<URI, CompilationUnitTree>();
      for (var u : task.parse()) units.put(u.getSourceFile().toUri(), u);
      var why = new HashMap<URI, String>();
      for (var d : errors.getDiagnostics())
        if (d.getKind() == Diagnostic.Kind.ERROR && d.getSource() != null) why.putIfAbsent(d.getSource().toUri(), d.getMessage(null));
      for (int i = 0; i < batch.size(); i++) {
        var s = sources.get(i);
        var uri = s.toUri();
        if (why.containsKey(uri)) {
          out.add(node("no Java", why.get(uri)));
          continue;
        }
        try {
          var r = new Reading(units.get(uri), docs, s.text);
          out.add("file".equals(batch.get(i).get("kind")) ? r.file() : r.body());
        } catch (RuntimeException e) {
          out.add(node("the reading failed", e.toString()));
        }
      }
    }
    return out;
  }

  static String show(Object o) {
    if (o instanceof List<?> l) return "[" + String.join(",", l.stream().map(Check::show).toList()) + "]";
    return o instanceof String s ? "\"" + s + "\"" : String.valueOf(o);
  }

  static int failed = 0;
  static void fail(String what) {
    if (++failed <= 12) System.err.println(what.substring(0, Math.min(what.length(), 1500)));
  }

  /** Each body in a method of its own, compiled and run. */
  static void run(List<Map<?, ?>> lines) throws Exception {
    if (lines.isEmpty()) return;
    var text = new StringBuilder("public class Run {\n");
    for (int i = 0; i < lines.size(); i++) text.append("public static Object r").append(i).append("() {\n").append(lines.get(i).get("text")).append("\n}\n");
    text.append("}\n");
    var compiler = ToolProvider.getSystemJavaCompiler();
    var classes = new HashMap<String, ByteArrayOutputStream>();
    var errors = new DiagnosticCollector<JavaFileObject>();
    var files = new ForwardingJavaFileManager<JavaFileManager>(compiler.getStandardFileManager(errors, null, StandardCharsets.UTF_8)) {
      @Override public JavaFileObject getJavaFileForOutput(Location l, String name, JavaFileObject.Kind kind, FileObject sibling) {
        var bytes = new ByteArrayOutputStream();
        classes.put(name, bytes);
        return new SimpleJavaFileObject(URI.create("bytes:///" + name + ".class"), kind) {
          @Override public OutputStream openOutputStream() { return bytes; }
        };
      }
    };
    if (!compiler.getTask(null, files, errors, List.of("-proc:none", "--release", "21"), null, List.of(new Source("Run", text.toString()))).call()) {
      for (var d : errors.getDiagnostics()) fail("running them: " + d);
      return;
    }
    var loader = new ClassLoader() {
      @Override protected Class<?> findClass(String name) throws ClassNotFoundException {
        var b = classes.get(name);
        if (b == null) throw new ClassNotFoundException(name);
        return defineClass(name, b.toByteArray(), 0, b.size());
      }
    };
    var run = loader.loadClass("Run");
    for (int i = 0; i < lines.size(); i++) {
      var v = run.getMethod("r" + i).invoke(null);
      var got = switch (v) {
        case String s -> node("str", s.codePoints().mapToObj(c -> (Object) Integer.toString(c)).toList());
        case Character c -> node("num", Integer.toString(c));
        case Integer n -> node("num", n.toString());
        case Long n -> node("num", n.toString());
        default -> other(v);
      };
      if (!Objects.equals(got, lines.get(i).get("value")))
        fail(lines.get(i).get("id") + ": running it gives " + show(got) + ", not " + show(lines.get(i).get("value")) + "\n" + lines.get(i).get("text"));
    }
  }

  public static void main(String[] args) throws Exception {
    var part = args.length > 0 ? args[0] : "";
    var in = new BufferedReader(new InputStreamReader(System.in, StandardCharsets.UTF_8));
    var lines = new ArrayList<Map<?, ?>>();
    List<?> faults = null;
    Map<?, ?> harmless = Map.of();
    String end = null;
    for (String l; (l = in.readLine()) != null; ) {
      var j = (Map<?, ?>) Json.parse(l);
      if (j.containsKey("end")) end = (String) j.get("end");
      else if (j.containsKey("faults")) {
        faults = (List<?>) j.get("faults");
        harmless = (Map<?, ?>) j.get("harmless");
      } else lines.add(j);
    }
    var read = parse(lines);
    if (part.equals("-show")) {
      for (int i = 0; i < lines.size(); i++) System.out.println(lines.get(i).get("text") + "\n  " + show(read.get(i)));
      return;
    }
    var found = new TreeSet<String>();
    var values = new ArrayList<Map<?, ?>>();
    int faulty = 0;
    for (int i = 0; i < lines.size(); i++) {
      var l = lines.get(i);
      var same = Objects.equals(read.get(i), l.get("tree"));
      if (l.get("fault") != null) {
        faulty++;
        if (!same) found.add((String) l.get("fault"));
      } else if (!same) fail(l.get("id") + ": another tree\n" + l.get("text") + "\nthe tree " + show(l.get("tree")) + "\njavac reads " + show(read.get(i)));
      else if (l.containsKey("value")) values.add(l);
    }
    run(values);
    if (end == null || Integer.parseInt(end) != lines.size()) fail("the trees broke off: " + lines.size() + " lines, and the last says " + end);
    if (lines.isEmpty()) fail("no trees");
    if (faults != null) {
      var missed = new ArrayList<Object>();
      var known = new ArrayList<String>();
      for (var f : faults) {
        boolean ok = harmless.containsKey(f);
        if (found.contains(f) && ok) fail("the fault \"" + f + "\" is listed as harmless, and was found");
        else if (!found.contains(f) && ok) known.add((String) f);
        else if (!found.contains(f)) missed.add(f);
      }
      if (!missed.isEmpty()) fail("faults that were not found: " + show(missed));
      System.out.println("printer java faults: " + (faults.size() - missed.size() - known.size()) + " of " + faults.size() + " faults found; not found, and harmless: "
          + String.join(", ", known) + "; " + faulty + " faulty texts; " + failed + " failures");
    } else System.out.println("printer java " + part + ": " + lines.size() + " trees, " + values.size() + " run; " + failed + " failures");
    if (failed > 0) System.exit(1);
  }
}
