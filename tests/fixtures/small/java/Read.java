import com.sun.source.tree.*;
import com.sun.source.util.JavacTask;
import java.net.URI;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Set;
import java.util.stream.Collectors;
import javax.lang.model.element.Modifier;
import javax.tools.DiagnosticCollector;
import javax.tools.JavaFileObject;
import javax.tools.SimpleJavaFileObject;
import javax.tools.ToolProvider;

/**
 * Reads the texts that ReadJava.lean writes with javac's parser: what leanto read has to be the same tree, unless javac takes the
 * text for no Java. java Read.java &lt;lines&gt; &lt;how many have to be compared&gt;
 */
public class Read {
  static String plain(String s) {
    var out = new StringBuilder();
    for (int i = 0; i < s.length(); i++) {
      if (s.charAt(i) != '%') { out.append(s.charAt(i)); continue; }
      int end = s.indexOf(';', i);
      out.appendCodePoint(Integer.parseInt(s.substring(i + 1, end), 16));
      i = end;
    }
    return out.toString();
  }

  static String node(String f, List<String> es) { return f + "(" + String.join(",", es) + ")"; }
  static String node(String f, String... es) { return node(f, List.of(es)); }
  static String list(List<String> es) { return "[" + String.join(",", es) + "]"; }
  static <A> List<String> each(List<? extends A> l, java.util.function.Function<A, String> f) { return l.stream().map(a -> f.apply(a)).collect(Collectors.toCollection(ArrayList::new)); }
  /** What leanto knows nothing of: nothing that it read is this. */
  static String other(Object o) { return "OTHER " + o; }

  static String type(Tree t) { return t == null ? other("var") : t instanceof AnnotatedTypeTree || t instanceof ArrayTypeTree ? other(t) : t.toString().replaceAll("\\s", ""); }
  static boolean none(ModifiersTree m) { return m.getFlags().isEmpty() && m.getAnnotations().isEmpty(); }
  static boolean only(ModifiersTree m, Modifier... of) { return m.getFlags().equals(Set.of(of)) && m.getAnnotations().isEmpty(); }

  static final java.util.Map<Tree.Kind, String> OPS = java.util.Map.ofEntries(java.util.Map.entry(Tree.Kind.CONDITIONAL_OR, "||"), java.util.Map.entry(Tree.Kind.CONDITIONAL_AND, "&&"), java.util.Map.entry(Tree.Kind.XOR, "^"),
      java.util.Map.entry(Tree.Kind.AND, "&"), java.util.Map.entry(Tree.Kind.EQUAL_TO, "=="), java.util.Map.entry(Tree.Kind.NOT_EQUAL_TO, "!="), java.util.Map.entry(Tree.Kind.LESS_THAN, "<"), java.util.Map.entry(Tree.Kind.LESS_THAN_EQUAL, "<="),
      java.util.Map.entry(Tree.Kind.GREATER_THAN, ">"), java.util.Map.entry(Tree.Kind.GREATER_THAN_EQUAL, ">="), java.util.Map.entry(Tree.Kind.UNSIGNED_RIGHT_SHIFT, ">>>"), java.util.Map.entry(Tree.Kind.PLUS, "+"),
      java.util.Map.entry(Tree.Kind.MINUS, "-"), java.util.Map.entry(Tree.Kind.MULTIPLY, "*"), java.util.Map.entry(Tree.Kind.DIVIDE, "/"), java.util.Map.entry(Tree.Kind.REMAINDER, "%"));

  static String expr(ExpressionTree e) {
    return switch (e) {
      case ParenthesizedTree p -> expr(p.getExpression());
      case IdentifierTree i -> i.getName().toString();
      case LiteralTree l -> switch (l.getValue()) {
        case null -> "null";
        case Integer n -> Integer.toUnsignedString(n);
        case Long n -> Long.toUnsignedString(n) + "L";
        case Character c -> "'" + (int) c;
        case Boolean b -> b.toString();
        case String s -> node("str", s.codePoints().mapToObj(Integer::toString).toList());
        default -> other(l);
      };
      case UnaryTree u when u.getKind() == Tree.Kind.LOGICAL_COMPLEMENT -> node("!", expr(u.getExpression()));
      case UnaryTree u when u.getKind() == Tree.Kind.BITWISE_COMPLEMENT -> node("~", expr(u.getExpression()));
      case BinaryTree b when OPS.containsKey(b.getKind()) -> node(OPS.get(b.getKind()), expr(b.getLeftOperand()), expr(b.getRightOperand()));
      case ConditionalExpressionTree c -> node("?", expr(c.getCondition()), expr(c.getTrueExpression()), expr(c.getFalseExpression()));
      case MethodInvocationTree m when m.getTypeArguments().isEmpty() -> { var es = each(m.getArguments(), Read::expr); es.addFirst(expr(m.getMethodSelect())); yield node("call", es); }
      case NewClassTree n when n.getClassBody() == null && n.getEnclosingExpression() == null && n.getTypeArguments().isEmpty() -> { var es = each(n.getArguments(), Read::expr); es.addFirst(type(n.getIdentifier())); yield node("new", es); }
      case MemberSelectTree m -> node(".", expr(m.getExpression()), m.getIdentifier().toString());
      case TypeCastTree c -> node("cast", type(c.getType()), expr(c.getExpression()));
      case InstanceOfTree i when i.getPattern() == null -> node("is", expr(i.getExpression()), list(List.of(type(i.getType()))), "");
      case InstanceOfTree i when i.getPattern() instanceof BindingPatternTree b && none(b.getVariable().getModifiers()) -> node("is", expr(i.getExpression()), list(List.of(type(b.getVariable().getType()))), b.getVariable().getName().toString());
      case LambdaExpressionTree l when l.getParameters().size() == 1 && l.getParameters().getFirst().getType() == null && l.getBody() instanceof ExpressionTree b -> node("lambda", l.getParameters().getFirst().getName().toString(), expr(b));
      default -> other(e);
    };
  }

  static String block(StatementTree s) { return s instanceof BlockTree b && !b.isStatic() ? list(each(b.getStatements(), Read::stmt)) : other(s); }

  static String stmt(StatementTree s) {
    return switch (s) {
      case VariableTree v when none(v.getModifiers()) -> node("decl", type(v.getType()), v.getName().toString(), v.getInitializer() == null ? "" : expr(v.getInitializer()));
      case ExpressionStatementTree e when e.getExpression() instanceof AssignmentTree a && a.getVariable() instanceof IdentifierTree i -> node("set", i.getName().toString(), expr(a.getExpression()));
      case ReturnTree r when r.getExpression() != null -> node("ret", expr(r.getExpression()));
      case ContinueTree c when c.getLabel() == null -> "cont";
      case BlockTree b -> node("block", block(b));
      case ThrowTree t -> node("run", node("call", "throw", expr(t.getExpression())));
      case IfTree i -> {
        var then = i.getThenStatement(); var last = i.getElseStatement();
        yield node("if", expr(i.getCondition()), then instanceof ThrowTree ? list(List.of(stmt(then))) : block(then), last == null ? "[]" : last instanceof IfTree ? list(List.of(stmt(last))) : block(last));
      }
      case WhileLoopTree w when expr(w.getCondition()).equals("true") -> node("loop", block(w.getStatement()));
      case SwitchTree w -> {
        var cs = new ArrayList<String>(); var last = "";
        for (var c : w.getCases()) {
          if (c.getCaseKind() != CaseTree.CaseKind.RULE || c.getGuard() != null || !last.isEmpty() || !(c.getBody() instanceof StatementTree body)) { cs.add(other(c)); continue; }
          if (c.getLabels().size() == 1 && c.getLabels().getFirst() instanceof DefaultCaseLabelTree) { last = block(body); continue; }
          var y = "";
          var ls = new ArrayList<String>();
          for (var l : c.getLabels()) {
            if (l instanceof ConstantCaseLabelTree k) ls.add(type(k.getConstantExpression()));
            else if (l instanceof PatternCaseLabelTree p && p.getPattern() instanceof BindingPatternTree b && none(b.getVariable().getModifiers()) && c.getLabels().size() == 1) { ls.add(type(b.getVariable().getType())); y = b.getVariable().getName().toString(); }
            else ls.add(other(l));
          }
          cs.add(node("case", list(ls), y, block(body)));
        }
        yield node("switch", expr(w.getExpression()), list(cs), last);
      }
      default -> other(s);
    };
  }

  /** What javac adds to a record's component is no word of its text; it takes no others. */
  static String components(List<? extends VariableTree> ps) { return list(each(ps, (VariableTree p) -> type(p.getType()) + " " + p.getName() + (p.getModifiers().getAnnotations().isEmpty() ? "" : other(p)))); }
  static String params(List<? extends VariableTree> ps) { return list(each(ps, (VariableTree p) -> type(p.getType()) + " " + p.getName() + (p.getModifiers().getAnnotations().isEmpty() && !p.getModifiers().getFlags().contains(Modifier.FINAL) ? "" : other(p)))); }
  static String number(VariableTree v) {
    var value = v.getInitializer();
    var text = value instanceof NewClassTree n && n.getClassBody() == null && n.getArguments().size() == 1 && n.getArguments().getFirst() instanceof LiteralTree l && l.getValue() instanceof String s && type(n.getIdentifier()).equals("BigInteger") ? s
        : value instanceof MethodInvocationTree m && m.getMethodSelect().toString().equals("BigInteger.valueOf") && m.getArguments().size() == 1 ? literal(m.getArguments().getFirst()) : other(value);
    return only(v.getModifiers(), Modifier.PRIVATE, Modifier.STATIC, Modifier.FINAL) && type(v.getType()).equals("BigInteger") ? v.getName() + "=" + text : other(v);
  }
  static String literal(ExpressionTree e) {
    if (e instanceof UnaryTree u && u.getKind() == Tree.Kind.UNARY_MINUS) { var x = literal(u.getExpression()); return x.equals("0") ? x : "-" + x; }
    return e instanceof LiteralTree l && (l.getValue() instanceof Integer || l.getValue() instanceof Long) ? l.getValue().toString() : other(e);
  }

  static class Parts {
    List<String> numbers = new ArrayList<>(), records = new ArrayList<>(), unions = new ArrayList<>(), enums = new ArrayList<>(), fns = new ArrayList<>();
    void record(ClassTree c, String of) {
      var fields = new ArrayList<VariableTree>();
      var checks = "[]"; var strange = "";
      for (var m : c.getMembers()) {
        if (m instanceof VariableTree v && !v.getModifiers().getFlags().contains(Modifier.STATIC)) fields.add(v);
        else if (m instanceof com.sun.tools.javac.tree.JCTree.JCMethodDecl d && (d.mods.flags & com.sun.tools.javac.code.Flags.COMPACT_RECORD_CONSTRUCTOR) != 0 && only(d.getModifiers(), Modifier.PUBLIC) && d.getThrows().isEmpty()) checks = block(d.getBody());
        else strange += other(m);
      }
      var is = c.getImplementsClause();
      if (of == null ? !is.isEmpty() || !only(c.getModifiers(), Modifier.PUBLIC) : is.size() != 1 || !type(is.getFirst()).replaceAll("<.*", "").equals(of) || !none(c.getModifiers())) strange += other(c);
      records.add(node("record", (of == null ? "" : of + ".") + c.getSimpleName(), of == null ? "" : of, list(each(c.getTypeParameters(), (TypeParameterTree t) -> t.getBounds().isEmpty() && t.getAnnotations().isEmpty() ? t.getName().toString() : other(t))), components(fields), checks) + strange);
    }
    void item(Tree t, String outer) {
      switch (t) {
        case VariableTree v -> numbers.add(number(v));
        case ClassTree c when c.getKind() == Tree.Kind.RECORD -> record(c, null);
        case ClassTree c when c.getKind() == Tree.Kind.ENUM && only(c.getModifiers(), Modifier.PUBLIC) && c.getImplementsClause().isEmpty() -> enums.add(node(c.getSimpleName().toString(), each(c.getMembers(), (Tree m) ->
            m instanceof VariableTree v && v.getModifiers().getAnnotations().isEmpty() && v.getInitializer() instanceof NewClassTree n && n.getClassBody() == null && n.getArguments().isEmpty() ? v.getName().toString() : other(m))));
        case ClassTree c when c.getKind() == Tree.Kind.INTERFACE && only(c.getModifiers(), Modifier.PUBLIC, Modifier.SEALED) && c.getImplementsClause().isEmpty() && c.getPermitsClause().isEmpty() -> {
          unions.add(c.getSimpleName().toString());
          for (var m : c.getMembers()) if (m instanceof ClassTree r && r.getKind() == Tree.Kind.RECORD) record(r, c.getSimpleName().toString()); else unions.add(other(m));
        }
        case MethodTree m when m.getReturnType() == null -> {
          if (!only(m.getModifiers(), Modifier.PRIVATE) || !m.getParameters().isEmpty() || !m.getBody().getStatements().isEmpty() || !m.getThrows().isEmpty() || !m.getTypeParameters().isEmpty()) fns.add(other(m));
        }
        case MethodTree m when m.getBody() != null && m.getThrows().isEmpty() && m.getTypeParameters().isEmpty() && (only(m.getModifiers(), Modifier.PUBLIC, Modifier.STATIC) || only(m.getModifiers(), Modifier.PRIVATE, Modifier.STATIC)) ->
          fns.add(node("fn", m.getModifiers().getFlags().contains(Modifier.PUBLIC) ? "public" : "private", type(m.getReturnType()), m.getName().toString(), params(m.getParameters()), block(m.getBody())));
        default -> fns.add(other(t));
      }
    }
  }

  static final Set<String> IMPORTS = Set.of("java.math.BigInteger", "leanto.Rt", "java.util.List");
  static String file(CompilationUnitTree u) {
    if (u.getTypeDecls().size() != 1 || !(u.getTypeDecls().getFirst() instanceof ClassTree c) || c.getKind() != Tree.Kind.CLASS || u.getPackageName() == null || !u.getPackageAnnotations().isEmpty()) return other(u);
    if (!only(c.getModifiers(), Modifier.PUBLIC, Modifier.FINAL) || c.getExtendsClause() != null || !c.getImplementsClause().isEmpty() || !c.getTypeParameters().isEmpty()) return other(c);
    for (var i : u.getImports()) if (i.isStatic() || !IMPORTS.contains(i.getQualifiedIdentifier().toString())) return other(i);
    var p = new Parts();
    for (var m : c.getMembers()) p.item(m, c.getSimpleName().toString());
    return node("file", u.getPackageName() + "." + c.getSimpleName(), list(p.numbers), list(p.records), list(p.unions), list(p.enums), list(p.fns));
  }

  public static void main(String[] args) throws Exception {
    var tool = ToolProvider.getSystemJavaCompiler();
    var files = tool.getStandardFileManager(null, null, null);
    int same = 0, all = 0, refused = 0, wrong = 0;
    for (var line : Files.readAllLines(Path.of(args[0]))) {
      all++;
      int tab = line.indexOf('\t');
      if (tab == line.length() - 1) continue;
      var text = plain(line.substring(0, tab)); var tree = plain(line.substring(tab + 1));
      var said = new DiagnosticCollector<JavaFileObject>();
      var source = new SimpleJavaFileObject(URI.create("string:///C.java"), JavaFileObject.Kind.SOURCE) { @Override public CharSequence getCharContent(boolean ignore) { return text; } };
      var unit = ((JavacTask) tool.getTask(null, files, said, List.of("--release", "21"), null, List.of(source))).parse().iterator().next();
      if (said.getDiagnostics().stream().anyMatch(d -> d.getKind() == javax.tools.Diagnostic.Kind.ERROR)) { refused++; if (args.length > 2) System.err.println(said.getDiagnostics().getFirst()); continue; }
      var its = file(unit);
      if (its.equals(tree)) { same++; continue; }
      if (++wrong > 4) continue;
      int i = 0;
      while (i < Math.min(its.length(), tree.length()) && its.charAt(i) == tree.charAt(i)) i++;
      int from = Math.max(0, i - 60);
      System.err.println("read another way:\n" + (text.length() < 1500 ? text : "(long)") + "\n  leanto: " + tree.substring(from, Math.min(tree.length(), i + 120)) + "\n  javac:  " + its.substring(from, Math.min(its.length(), i + 120)));
    }
    System.out.println(args[0] + ": of " + all + " texts leanto reads " + (same + wrong + refused) + ": " + same + " as javac does, " + refused + " are no Java to javac");
    if (wrong > 0 || same < Integer.parseInt(args[1])) { System.err.println(wrong + " read another way, and at least " + args[1] + " have to be compared"); System.exit(1); }
  }
}
