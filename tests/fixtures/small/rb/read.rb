# frozen_string_literal: true

# Whether Ruby's own parser reads as leanto does: each line of the file is a text and the tree that leanto read it as
# (tests/fixtures/small/ReadRb.lean), or null, which says nothing. `read.rb <file> <n>`: at least n have to be read by both.

require "json"
require "prism"

# Something that leanto has no tree for.
class Other < StandardError; end

BIN = %w[+ - * / % & ^ >> == != < <= > >=].freeze

def other(node) = raise(Other, node.class.name)

def path(node)
  case node
  when Prism::ConstantReadNode then node.name.to_s
  when Prism::ConstantPathNode then "#{path(node.parent) if node.parent}::#{node.name}"
  else other(node)
  end
end

def constant?(node) = node.is_a?(Prism::ConstantReadNode) || node.is_a?(Prism::ConstantPathNode)

def args(node)
  (node&.arguments || []).flat_map do |a|
    case a
    when Prism::SplatNode then [["dots", expr(a.expression)]]
    when Prism::KeywordHashNode
      a.elements.map do |e|
        other(e) unless e.is_a?(Prism::AssocNode) && e.key.is_a?(Prism::SymbolNode) && e.operator_loc.nil?
        k = e.key.unescaped
        ["kw", k, e.value.is_a?(Prism::ImplicitNode) ? ["id", k] : expr(e.value)]
      end
    else [expr(a)]
    end
  end
end

def one(statements)
  other(statements) unless statements.is_a?(Prism::StatementsNode) && statements.body.length == 1
  statements.body[0]
end

def lambda_of(block)
  ps = block.parameters
  other(block) unless ps.is_a?(Prism::BlockParametersNode) && ps.locals.empty? && ps.parameters
  ps = ps.parameters
  other(block) unless ps.requireds.length == 1 && ps.optionals.empty? && ps.rest.nil? && ps.keywords.empty? && ps.block.nil? && ps.posts.empty?
  ["obj", "lambda", [[ps.requireds[0].name.to_s, expr(one(block.body))]]]
end

def call(node)
  other(node) if node.safe_navigation? || node.block.is_a?(Prism::BlockArgumentNode)
  name = node.name.to_s
  r = node.receiver
  es = args(node.arguments)
  closed = !node.opening_loc.nil?
  return ["call", ["id", ".tap"], [expr(r), lambda_of(node.block)]] if name == "tap" && r && node.block && !closed && node.call_operator == "."
  other(node) if !closed && !node.arguments.nil? && !BIN.include?(name)
  if node.block
    other(node) if es.empty?
    es.insert(1, lambda_of(node.block))
  end
  return closed ? ["call", ["id", name], es] : ["id", name] if r.nil?
  return ["un", "!", expr(r)] if name == "!" && !closed && node.message == "!"
  return ["un", "-", expr(r)] if name == "-@" && node.message == "-"
  return ["bin", name, expr(r), es[0]] if BIN.include?(name) && node.call_operator_loc.nil? && es.length == 1
  return ["idx", expr(r), es[0]] if name == "[]" && node.call_operator_loc.nil? && es.length == 1

  if constant?(r)
    return ["new", path(r), es] if name == "new" && node.call_operator == "."
    if path(r) == "Rt" && node.call_operator == "."
      return closed ? ["call", ["id", "Rt.#{name}"], es] : ["id", "Rt.#{name}"]
    end
    return ["call", ["id", "#{path(r)}::#{name}"], es] if node.call_operator == "::" && closed

    other(node)
  end
  other(node) unless node.call_operator == "."
  return ["isNull", expr(r)] if name == "nil?" && !closed
  return ["isA", expr(r), [path(node.arguments.arguments[0])]] if name == "is_a?" && es.length == 1

  closed ? ["call", ["mem", expr(r), name], es] : ["mem", expr(r), name]
end

def expr(node)
  case node
  when Prism::IntegerNode then node.value.negative? ? ["un", "-", ["int", (-node.value).to_s]] : ["int", node.value.to_s]
  when Prism::StringNode then ["str", node.unescaped]
  when Prism::SymbolNode then ["sym", node.unescaped]
  when Prism::TrueNode then %w[id true]
  when Prism::FalseNode then %w[id false]
  when Prism::NilNode then %w[id nil]
  when Prism::LocalVariableReadNode then ["id", node.name.to_s]
  when Prism::ItLocalVariableReadNode then %w[id it]
  when Prism::ConstantReadNode, Prism::ConstantPathNode then ["cls", path(node)]
  when Prism::CallNode then call(node)
  when Prism::AndNode then node.operator == "&&" ? ["bin", "&&", expr(node.left), expr(node.right)] : other(node)
  when Prism::OrNode then node.operator == "||" ? ["bin", "||", expr(node.left), expr(node.right)] : other(node)
  when Prism::ArrayNode then ["arr", node.elements.map { |e| e.is_a?(Prism::SplatNode) ? ["dots", expr(e.expression)] : expr(e) }]
  when Prism::ParenthesesNode
    inside = one(node.body)
    # `(a unless b)`
    return ["cond", expr(inside.predicate), %w[id nil], expr(one(inside.statements))] if inside.is_a?(Prism::UnlessNode) && inside.end_keyword_loc.nil?
    # `(a if b)`
    return ["cond", expr(inside.predicate), expr(one(inside.statements)), %w[id nil]] if inside.is_a?(Prism::IfNode) && inside.if_keyword_loc && inside.end_keyword_loc.nil?

    expr(inside)
  when Prism::IfNode
    other(node) if node.if_keyword_loc
    ["cond", expr(node.predicate), expr(one(node.statements)), expr(one(node.subsequent.statements))]
  else other(node)
  end
end

def body(node)
  return [] if node.nil?

  other(node) unless node.is_a?(Prism::StatementsNode)
  node.body.map { |s| statement(s) }
end

def rest(node)
  case node
  when nil then []
  when Prism::ElseNode then body(node.statements)
  when Prism::IfNode then [statement(node)]
  else other(node)
  end
end

def statement(node)
  case node
  when Prism::ReturnNode
    es = args(node.arguments)
    other(node) unless es.length == 1 && es[0][0] != "dots" && es[0][0] != "kw"
    ["ret", es[0]]
  when Prism::NextNode then node.arguments ? other(node) : ["cont"]
  when Prism::LocalVariableWriteNode then ["set", node.name.to_s, expr(node.value)]
  when Prism::WhileNode
    other(node) unless node.predicate.is_a?(Prism::TrueNode) && node.closing_loc
    ["loop", body(node.statements)]
  when Prism::UnlessNode
    other(node) if node.end_keyword_loc
    ["if", ["un", "!", expr(node.predicate)], body(node.statements), []]
  when Prism::IfNode
    return ["run", expr(node)] unless node.if_keyword_loc

    ["if", expr(node.predicate), body(node.statements), rest(node.subsequent)]
  when Prism::CaseNode
    ["switch", expr(node.predicate), node.conditions.map { |c| [c.conditions.map { |x| expr(x) }, body(c.statements)] }, rest(node.else_clause)]
  else ["run", expr(node)]
  end
end

# What a method ends with is what it returns.
def result(stmts)
  return stmts if stmts.empty?

  *before, last = stmts
  last = case last[0]
         when "run" then ["ret", last[1]]
         when "if" then ["if", last[1], result(last[2]), result(last[3])]
         when "switch" then ["switch", last[1], last[2].map { |l, b| [l, result(b)] }, result(last[3])]
         else last
         end
  before + [last]
end

def names(node, defaults: false)
  return [] if node.nil?

  other(node) unless node.optionals.empty? && node.rest.nil? && node.posts.empty? && node.block.nil? && node.keyword_rest.nil? && (defaults || node.keywords.empty?)
  node.requireds.map { |x| x.name.to_s }
end

def method_of(node)
  other(node) unless node.is_a?(Prism::DefNode) && node.receiver.nil?
  ["def", node.name.to_s, names(node.parameters), result(body(node.body))]
end

def symbols(call, name)
  other(call) unless call.is_a?(Prism::CallNode) && call.receiver.nil? && call.name == name && call.arguments
  call.arguments.arguments.map { |x| x.is_a?(Prism::SymbolNode) ? x.unescaped : other(x) }
end

# A class: its name, the module that it is of, its fields, what they are set to, and whether it has the method `with`.
def class_of(node, of)
  other(node) unless node.is_a?(Prism::ClassNode) && path(node.superclass) == "Rt::Record"
  name = path(node.constant_path)
  ss = node.body ? node.body.body.dup : []
  if of
    i = ss.shift
    other(node) unless i.is_a?(Prism::CallNode) && i.receiver.nil? && i.name == :include && i.arguments.arguments.map { |x| path(x) } == [of]
  end
  full = of ? "#{of}::#{name}" : name
  return [full, of, [], [], false] if ss.empty?

  fields = symbols(ss.shift, :attr_reader)
  init = ss.shift
  other(node) unless init.is_a?(Prism::DefNode) && init.name == :initialize && init.receiver.nil? && names(init.parameters) == fields
  sets = init.body.body
  other(node) unless sets.map { |s| s.is_a?(Prism::InstanceVariableWriteNode) && s.name.to_s } == fields.map { |f| "@#{f}" }
  copy = ss.shift
  if copy
    ks = copy.parameters.keywords
    other(node) unless copy.name == :with && copy.receiver.nil? && names(copy.parameters, defaults: true).empty? && ks.map { |k| k.name.to_s } == fields &&
                       ks.all? { |k| k.is_a?(Prism::OptionalKeywordParameterNode) && k.value.is_a?(Prism::InstanceVariableReadNode) && k.value.name.to_s == "@#{k.name}" } &&
                       expr(one(copy.body)) == ["new", name, fields.map { |f| ["id", f] }]
  end
  other(node) unless ss.empty?
  [full, of, fields, sets.map { |s| expr(s.value) }, !copy.nil?]
end

def whole(program)
  out = { "module" => "", "requires" => [], "hidden" => [], "unions" => [], "enums" => [], "fns" => [], "classes" => [] }
  ss = program.statements.body.dup
  while ss[0].is_a?(Prism::CallNode) && ss[0].name == :require_relative
    r = ss.shift
    out["requires"] << r.arguments.arguments[0].unescaped
  end
  until ss[0].is_a?(Prism::ConstantWriteNode)
    other(program) unless ss.length == 1 && ss[0].is_a?(Prism::ModuleNode) && ss[0].body
    out["module"] += "::#{path(ss[0].constant_path)}"
    ss = ss[0].body.body.dup
  end
  rt = ss.shift
  other(rt) unless rt.name == :Rt && path(rt.value) == "Leanto::Rt"
  # (a file of types alone has no methods)
  methods = ss.pop if ss.last.is_a?(Prism::SingletonClassNode)
  other(methods) unless methods.nil? || methods.expression.is_a?(Prism::SelfNode)
  ss.each do |s|
    next out["classes"] << class_of(s, nil) if s.is_a?(Prism::ClassNode)

    other(s) unless s.is_a?(Prism::ModuleNode)
    name = path(s.constant_path)
    inside = s.body ? s.body.body : []
    if inside[0].is_a?(Prism::ConstantWriteNode)
      v = inside[0].value
      other(s) unless inside.length == 1 && inside[0].name == :VALUES && v.is_a?(Prism::CallNode) && v.name == :freeze && v.arguments.nil?
      out["enums"] << [name, v.receiver.elements.map(&:unescaped)]
    else
      out["unions"] << name
      out["classes"].concat(inside.map { |c| class_of(c, name) })
    end
  end
  hidden = false
  (methods&.body ? methods.body.body : []).each do |m|
    next hidden = true if m.is_a?(Prism::CallNode) && m.name == :private && m.receiver.nil? && m.arguments.nil?

    out["fns"] << method_of(m)
    out["hidden"] << m.name.to_s if hidden
  end
  out
end

both = refused = only_leanto = wrong = 0
File.foreach(ARGV[0], encoding: "UTF-8") do |line|
  text, tree = JSON.parse(line, max_nesting: false).values_at("text", "tree")
  # (what leanto refuses says nothing; some of it is too much for Prism, too)
  next refused += 1 unless tree

  parsed = Prism.parse(text)
  unless parsed.errors.empty?
    only_leanto += 1
    warn "only leanto reads it (#{parsed.errors[0].message}):\n#{text}\n" if only_leanto < 6
    next
  end
  got = begin
    if tree.is_a?(Hash)
      parsed.data_loc ? "the file's end is before" : whole(parsed.value)
    else
      method_of(one(parsed.value.statements))
    end
  rescue Other, NoMethodError => e
    "#{e.class}: #{e.message}"
  end
  next both += 1 if got == tree

  wrong += 1
  warn "#{text}\nRuby:   #{got.is_a?(String) ? got : JSON.generate(got, max_nesting: false)}\nleanto: #{JSON.generate(tree, max_nesting: false)}\n" if wrong < 6
end
puts "Ruby's parser reads #{both} texts as leanto does (it refuses #{refused})"
abort "#{wrong} are something else to Ruby" if wrong.positive?
abort "leanto reads #{only_leanto} that Ruby doesn't" if only_leanto.positive?
abort "only #{both}" if both < Integer(ARGV[1])
