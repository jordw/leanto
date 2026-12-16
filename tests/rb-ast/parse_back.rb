# frozen_string_literal: true

# Parse-back check for the Ruby AST printer (Leanto/Backend/RubyAst.lean).
#
# usage: ruby tests/rb-ast/parse_back.rb <log>
#
# <log> is what LEANTO_RB_AST_LOG collected while leanto generated Ruby: one
# line per function body, tab separated: name, the body as printed, the body
# with every operand, argument and value in parentheses (both escaped: \\, \n,
# \t). Prism, Ruby's own parser, reads each text as the body of a method, the
# parentheses are dropped, and the two syntax trees must be the same. The fully
# parenthesised text fixes the tree the printer meant (its grouping explicit),
# so a mismatch means the printed text, read by Ruby, groups differently from
# the tree it was printed from.
require "prism"

def unescape(s)
  s.gsub(/\\(.)/) { |m| { "n" => "\n", "t" => "\t" }.fetch(m[1], m[1]) }
end

# Flags that say only where a node is (it starts a line) or that a literal is
# static, which a parenthesised operand changes; everything else is kept.
POSITIONAL = Prism::NodeFlags::NEWLINE | Prism::NodeFlags::STATIC_LITERAL

# The node's structure, parentheses and implicit-value wrappers dropped: its
# class, the values it carries (names, literals, flags), its children.
def dump(node)
  case node
  when Prism::ParenthesesNode
    body = node.body
    stmts = body.is_a?(Prism::StatementsNode) ? body.body : [body]
    return dump(stmts.first) if stmts.length == 1
  when Prism::ImplicitNode
    return dump(node.value)
  end
  return node.map { |n| dump(n) } if node.is_a?(Array)
  return node unless node.is_a?(Prism::Node)

  fields = node.deconstruct_keys(nil).reject { |k, _| k == :location || k == :node_id || k.to_s.end_with?("_loc") }
  fields = fields.to_h do |k, v|
    v = (v & ~POSITIONAL) if k == :flags && v.is_a?(Integer)
    [k, dump(v)]
  end
  [node.class.name, fields]
end

def parse(text, name, which)
  src = "def leanto_body\n#{text}end\n"
  r = Prism.parse(src)
  raise "#{name}: the #{which} text does not parse: #{r.errors.map(&:message).join('; ')}\n#{src}" unless r.errors.empty?

  dump(r.value)
end

log = ARGV.fetch(0)
n = 0
bad = 0
File.foreach(log, chomp: true) do |line|
  name, printed, canon = line.split("\t", -1)
  printed = unescape(printed)
  canon = unescape(canon)
  n += 1
  begin
    next if parse(printed, name, "printed") == parse(canon, name, "parenthesised")

    bad += 1
    warn "#{name}: the printed body groups differently from its tree\n--- printed\n#{printed}--- tree\n#{canon}" if bad <= (ENV["RB_AST_SHOW"] || 5).to_i
  rescue RuntimeError => e
    bad += 1
    warn e.message if bad <= (ENV["RB_AST_SHOW"] || 5).to_i
  end
end
puts "tests/rb-ast: #{n - bad} of #{n} bodies parse back to their trees"
exit(bad.zero? && n.positive? ? 0 : 1)
