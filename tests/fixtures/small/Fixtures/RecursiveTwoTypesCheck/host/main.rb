require_relative "tests/fixtures/small/fixtures/recursive_two_types"
Two = Tests::Fixtures::Small::Fixtures::RecursiveTwoTypes
Leaf = Two::Tree::Leaf.new
def node(l, key, r) = Two::Tree::Node.new(l, key, r)

def refused(what)
  yield
rescue ArgumentError => e
  raise "#{what}: not leanto's own error: #{e.message}" unless e.message.include?("expected")
else
  raise "not refused: #{what}"
end

puts Two.sum_tree(node(node(Leaf, 7, Leaf), 3, Leaf))
puts Two.join_tree(node(node(Leaf, "a", Leaf), "b", Leaf))
puts Two.sum_all([node(Leaf, 4, Leaf), Leaf, node(Leaf, 5, Leaf)])
puts Two.sum_wood(Two::Wood.new("oak", node(Leaf, 6, Leaf)))
puts Two.join_wood(Two::Wood.new("oak", node(Leaf, "s", Leaf)))

["x", nil, -1, 1.5, true].each do |bad|
  tree = node(Leaf, bad, Leaf)
  refused("sum_tree #{bad.inspect}") { Two.sum_tree(tree) }
  refused("sum_all #{bad.inspect}") { Two.sum_all([Leaf, tree]) }
  refused("sum_wood #{bad.inspect}") { Two.sum_wood(Two::Wood.new("oak", tree)) }
end
[3, nil, "\xff"].each do |bad|
  tree = node(Leaf, bad, Leaf)
  refused("join_tree #{bad.inspect}") { Two.join_tree(tree) }
  refused("join_wood #{bad.inspect}") { Two.join_wood(Two::Wood.new("oak", tree)) }
end
