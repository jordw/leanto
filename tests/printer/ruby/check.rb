# What a Ruby printer writes, against Ruby's own parser (Prism), compiler and, for some, run.
#
#     ruby check.rb < <lines>        each tree is what Prism finds in its text
#     ruby check.rb -show < <lines>  what Prism finds in each text
#
# A line is {"id", "kind", "text", "tree"}. Of the kind "body", text is a method's body and tree the list of its statements; of "items",
# text is some of a module's statements, and tree their list; of "file" and "runtime", a whole file. "comments" are those after the first
# statement, or of "items" all. With "load", Ruby also has to compile the text, in a thread, as a file that a thread requires is. With
# "value", the body is run, and has to return that: {"str": [characters]} or {"hex": digits}. A last line {"end": n} says how many trees there
# were before it. Lines with "fault" hold what a printer with that fault writes: a line before them names all faults, and each has to have a
# text that is not read as its tree.
#
# The JSON of a tree is what Prism has for it, without what is only where it was written, parentheses among it:
#
#     ["name", x]  (a variable, or a method called without parentheses)  ["const", "A::B"]  ["true"]  ["false"]  ["nil"]  ["self"]
#     ["ivar", "@a"]  ["int", hexadecimal digits]  ["str", s]  ["sym", s]  ["send", receiver | null, name, [argument], block | null]
#     (a block is [[parameter], body])  ["and", a, b]  ["or", a, b]  ["ternary", q, a, b]  ["array", [e]]  ["splat", e]  ["kw", key, e]
#     (among arguments)  ["hash", [[key, e]]]  ["yield", [e]]
#
#     ["set", name, e]  ["ivarset", name, e]  ["casgn", name, e]  ["multi", [name], rest, e]  ["ret", e]  ["next"]  ["while", q, body]
#     ["if", q, then, else]  ["case", e, [[[label], body]], else]  ["begin", body, [class], handler]
#     ["def", name, [parameter], [[keyword, default]], body]  ["class", name, base | null, body]  ["module", name, body]
#     ["sclass", e, body]  ["alias", new, old]  ["file", [statement]]
#
# Anything else is ["other", what], which no tree is.

require "json"
require "prism"

def other(n) = ["other", n.class.name.split("::").last]

def const(n)
  case n
  when Prism::ConstantReadNode then n.name.to_s
  when Prism::ConstantPathNode then (n.parent ? const(n.parent) : "") + "::" + n.name.to_s
  else "?"
  end
end

def text(s)
  t = s.dup
  t.valid_encoding? ? t : nil
end

def body(n)
  case n
  when nil then []
  when Prism::StatementsNode then n.body.map { |s| node(s) }
  else [node(n)]
  end
end

def params(p)
  return [] if p.nil?
  return [other(p)] unless p.optionals.empty? && p.posts.empty? && p.rest.nil? && p.keyword_rest.nil? && p.block.nil?
  p.requireds.map { |r| r.is_a?(Prism::RequiredParameterNode) ? r.name.to_s : other(r) }
end

def block(b)
  case b
  when nil then nil
  when Prism::BlockNode
    ps = b.parameters
    return other(b) unless ps.nil? || (ps.is_a?(Prism::BlockParametersNode) && ps.locals.empty?)
    return other(b) if ps && ps.parameters&.keywords&.any?
    [ps ? params(ps.parameters) : [], body(b.body)]
  else other(b)
  end
end

def arguments(a)
  return [] if a.nil?
  a.arguments.flat_map do |x|
    if x.is_a?(Prism::KeywordHashNode)
      x.elements.map { |e| e.is_a?(Prism::AssocNode) ? ["kw", node(e.key), node(e.value)] : other(e) }
    else
      [node(x)]
    end
  end
end

# an `if`'s or a `case`'s other branch
def otherwise(n)
  case n
  when nil then []
  when Prism::ElseNode then body(n.statements)
  when Prism::IfNode then [node(n)]
  else [other(n)]
  end
end

def node(n)
  case n
  when nil then nil
  when Prism::ParenthesesNode
    s = n.body
    s.is_a?(Prism::StatementsNode) && s.body.length == 1 ? node(s.body[0]) : other(n)
  when Prism::LocalVariableReadNode then ["name", n.name.to_s]
  when Prism::ConstantReadNode, Prism::ConstantPathNode then ["const", const(n)]
  when Prism::TrueNode then ["true"]
  when Prism::FalseNode then ["false"]
  when Prism::NilNode then ["nil"]
  when Prism::SelfNode then ["self"]
  when Prism::InstanceVariableReadNode then ["ivar", n.name.to_s]
  when Prism::IntegerNode then ["int", n.value.to_s(16)]
  when Prism::StringNode
    t = text(n.unescaped)
    t ? ["str", t] : other(n)
  when Prism::SymbolNode then ["sym", n.unescaped]
  when Prism::CallNode
    return other(n) if n.safe_navigation?
    return ["name", n.name.to_s] if n.variable_call?
    # (`A::f(x)` is a method of a module, and nothing else is written so)
    op = n.call_operator_loc&.slice
    return other(n) unless op.nil? || op == "." || (op == "::" && (n.receiver.is_a?(Prism::ConstantReadNode) || n.receiver.is_a?(Prism::ConstantPathNode)))
    ["send", node(n.receiver), n.name.to_s, arguments(n.arguments), block(n.block)]
  when Prism::AndNode then n.operator_loc.slice == "&&" ? ["and", node(n.left), node(n.right)] : other(n)
  when Prism::OrNode then n.operator_loc.slice == "||" ? ["or", node(n.left), node(n.right)] : other(n)
  when Prism::ArrayNode then ["array", n.elements.map { |e| node(e) }]
  when Prism::SplatNode then ["splat", node(n.expression)]
  when Prism::HashNode then ["hash", n.elements.map { |e| e.is_a?(Prism::AssocNode) ? [node(e.key), node(e.value)] : other(e) }]
  when Prism::YieldNode then ["yield", arguments(n.arguments)]
  when Prism::IfNode
    if n.if_keyword_loc.nil?
      ["ternary", node(n.predicate), *body(n.statements), *otherwise(n.subsequent)]
    elsif n.if_keyword_loc.slice == "if" && n.end_keyword_loc.nil?
      other(n)
    else
      ["if", node(n.predicate), body(n.statements), otherwise(n.subsequent)]
    end
  when Prism::LocalVariableWriteNode then ["set", n.name.to_s, node(n.value)]
  when Prism::InstanceVariableWriteNode then ["ivarset", n.name.to_s, node(n.value)]
  when Prism::ConstantWriteNode then ["casgn", n.name.to_s, node(n.value)]
  when Prism::MultiWriteNode
    names = n.lefts.map { |l| l.is_a?(Prism::LocalVariableTargetNode) ? l.name.to_s : other(l) }
    return other(n) unless n.rights.empty?
    rest = case n.rest
           when nil then false
           when Prism::ImplicitRestNode then true
           when Prism::SplatNode then n.rest.expression.nil? || other(n)
           else other(n)
           end
    ["multi", names, rest, node(n.value)]
  when Prism::ReturnNode
    a = n.arguments&.arguments
    a && a.length == 1 ? ["ret", node(a[0])] : other(n)
  when Prism::NextNode then n.arguments ? other(n) : ["next"]
  when Prism::WhileNode
    n.begin_modifier? || n.closing_loc.nil? ? other(n) : ["while", node(n.predicate), body(n.statements)]
  when Prism::CaseNode
    ["case", node(n.predicate), n.conditions.map { |w| [w.conditions.map { |c| node(c) }, body(w.statements)] }, otherwise(n.else_clause)]
  when Prism::BeginNode
    r = n.rescue_clause
    return other(n) unless r && r.subsequent.nil? && r.reference.nil? && n.else_clause.nil? && n.ensure_clause.nil?
    ["begin", body(n.statements), r.exceptions.map { |e| node(e) }, body(r.statements)]
  when Prism::DefNode
    return other(n) unless n.receiver.nil?
    p = n.parameters
    req, keys = [], []
    if p
      return other(n) unless p.optionals.empty? && p.posts.empty? && p.rest.nil? && p.keyword_rest.nil? && p.block.nil?
      req = p.requireds.map { |r| r.is_a?(Prism::RequiredParameterNode) ? r.name.to_s : other(r) }
      keys = p.keywords.map { |k| k.is_a?(Prism::OptionalKeywordParameterNode) ? [k.name.to_s, node(k.value)] : other(k) }
    end
    ["def", n.name.to_s, req, keys, body(n.body)]
  when Prism::ClassNode then ["class", const(n.constant_path), node(n.superclass), body(n.body)]
  when Prism::ModuleNode then ["module", const(n.constant_path), body(n.body)]
  when Prism::SingletonClassNode then ["sclass", node(n.expression), body(n.body)]
  when Prism::AliasMethodNode then ["alias", n.new_name.unescaped, n.old_name.unescaped]
  else other(n)
  end
end

def in_method(text) = "def f(x)\n" + text.split("\n", -1).map { |l| "  " + l + "\n" }.join + "end\n"

# The text as a file: a body is read as a method's, where `return` and `next` stand as they do in what is written, and items as a module's,
# where they stand (at the top of a file, a comment could be a magic one).
def source(line)
  case line["kind"]
  when "body" then in_method(line["text"])
  when "items" then "module M\n" + line["text"] + "\nend\n"
  else line["text"]
  end
end

# What Prism finds in a text, and its comments, or why it finds nothing.
def parsed(line)
    src = source(line)
  r = Prism.parse(src)
  return [nil, nil, r.errors.first.message] unless r.success?
  stmts = r.value.statements.body
  if line["kind"] == "body"
    d = stmts[0]
    return [nil, nil, "not one method"] unless stmts.length == 1 && d.is_a?(Prism::DefNode)
    tree = body(d.body)
  elsif line["kind"] == "items"
    return [nil, nil, "not one module"] unless stmts.length == 1 && stmts[0].is_a?(Prism::ModuleNode)
    tree = body(stmts[0].body)
  else
    tree = ["file", stmts.map { |s| node(s) }]
  end
  after = line["kind"] == "items" ? 1 : (stmts.first&.location&.start_line || 0)
  comments = r.comments.select { |c| c.location.start_line > after }.map do |c|
    t = c.location.slice.dup.force_encoding("UTF-8")
    t == "#" ? "" : t.start_with?("# ") ? t[2..] : "not as comments are: " + t
  end
  [tree, comments, nil]
rescue SystemStackError => e
  [nil, nil, e.class.name]
end

# Why Ruby does not compile a text, or nil.
def load_error(line)
  src = source(line)
  Thread.new do
    RubyVM::InstructionSequence.compile(src)
    nil
  rescue SyntaxError, SystemStackError, NoMemoryError => e
    "#{e.class}: #{e.message[0, 300]}"
  end.value
end

def same_value(v, want)
  if want.key?("str")
    v.is_a?(String) && v.encoding == Encoding::UTF_8 && v.codepoints == want["str"]
  else
    v.is_a?(Integer) && v == want["hex"].to_i(16)
  end
end

# nil, or why running the body doesn't give its value
def run_error(line)
  m = Module.new
  m.module_eval("def self.f(x)\n#{line["text"]}\nend\n")
  v = m.f(Object.new)
  same_value(v, line["value"]) ? nil : "running it gives #{v.inspect[0, 200]}, not #{line["value"].to_s[0, 200]}"
rescue StandardError, SyntaxError => e
  "running it raises #{e.class}: #{e.message[0, 300]}"
end

# (what is printed of a number here is not held to a limit, and the trees are deep)
$VERBOSE = nil
show = ARGV.include?("-show")
count = runs = loads = failed = faulty = 0
done = -1
faults = nil
harmless = {}
found = {}
fail_with = lambda do |message|
  failed += 1
  $stderr.puts message.scrub[0, 1500] if failed <= Integer(ENV.fetch("PRINTER_SHOWN", "12"))
end
$stdin.each_line do |raw|
  begin
    line = JSON.parse(raw, max_nesting: false)
  rescue JSON::ParserError => e
    fail_with.("line #{count + 1} is no JSON: #{e.message[0, 100]}")
    break
  end
  if line.key?("end")
    done = line["end"]
    next
  end
  if line.key?("faults")
    faults, harmless = line["faults"], line["harmless"]
    next
  end
  count += 1
  tree, comments, error = parsed(line)
  if show
    puts line["text"].inspect, "  " + (error || JSON.generate(tree, max_nesting: false))
    next
  end
  if line.key?("fault")
    faulty += 1
    if error || tree != line["tree"] || (line.key?("comments") && comments != line["comments"])
      found[line["fault"]] = true
    elsif line["load"] && load_error(line)
      found[line["fault"]] = true
    elsif line.key?("value") && run_error(line)
      found[line["fault"]] = true
    end
    next
  end
  what = line["id"]
  if error
    fail_with.("#{what}: #{error}\n#{line["text"][0, 1000]}")
    next
  end
  if tree != line["tree"]
    fail_with.("#{what}: another tree\n#{line["text"][0, 400]}\nthe tree  #{JSON.generate(line["tree"], max_nesting: false)[0, 500]}\nPrism reads #{JSON.generate(tree, max_nesting: false)[0, 500]}")
    next
  end
  if line.key?("comments") && comments != line["comments"]
    fail_with.("#{what}: other comments\n#{line["text"][0, 400]}\nthe tree  #{line["comments"]}\nPrism reads #{comments}")
    next
  end
  if line["load"]
    loads += 1
    if (why = load_error(line))
      fail_with.("#{what}: taken, and Ruby doesn't compile it: #{why}\n#{line["text"][0, 600]}")
      next
    end
  end
  if line.key?("value")
    runs += 1
    why = run_error(line)
    fail_with.("#{what}: #{why}\n#{line["text"][0, 600]}") if why
  end
end
exit 0 if show
fail_with.("the trees broke off: #{count} lines, and the last says #{done}") if done != count
fail_with.("no trees") if count == 0
if faults.nil?
  puts "printer ruby: #{count} trees, #{loads} compiled, #{runs} run; #{failed} failures"
else
  missed = faults.reject { |f| found[f] || harmless.key?(f) }
  faults.each { |f| fail_with.("the fault \"#{f}\" is listed as harmless, and was found") if found[f] && harmless.key?(f) }
  fail_with.("faults that were not found: #{missed.join("; ")}") unless missed.empty?
  known = faults.select { |f| !found[f] && harmless.key?(f) }
  puts "printer ruby faults: #{faults.length - missed.length - known.length} of #{faults.length} faults found; not found, and harmless: #{known.join(", ")}; #{faulty} faulty texts; #{failed} failures"
end
exit(failed > 0 ? 1 : 0)
