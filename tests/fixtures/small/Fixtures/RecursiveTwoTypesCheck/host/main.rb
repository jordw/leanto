require_relative "tests/fixtures/small/fixtures/recursive_two_types"
Two = Tests::Fixtures::Small::Fixtures::RecursiveTwoTypes
Leaf = Two::Tree::Leaf.new
Here = Two::PathCore::Here.new
def step(key, rest = Here) = Two::PathCore::Step.new(key, rest)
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
puts Two.sum_wood(Two::Wood.new("oak", node(Leaf, 6, Leaf), [1]))
puts Two.join_wood(Two::Wood.new("oak", node(Leaf, "s", Leaf), [1]))
puts Two.ring(Two::Wood.new("oak", Leaf, [8, 9]), 1)
Last = Two::Page::Last.new
def page(key, more, sizes) = Two::Page::Sheet.new(Last, key, more, sizes)
puts "#{Two.more_number(page(1, [5, 6], [7, 8]), 1)} #{Two.more_text(page("k", %w[a b], []), 1)}"
puts Two.root_ring(node(Leaf, Two::Wood.new("oak", Leaf, [8, 9]), Leaf), 1)
lit = Two::Expr::Lit.new("a")
tip = Two::Bin::Tip.new([3, 4])
puts "#{Two.expr_number(Two::Expr::Lit.new(4))} #{Two.expr_text(Two::Expr::Add.new(lit, lit))} #{Two.bin_number(tip, 1)} #{Two.bin_text(Two::Bin::One.new("x", tip))}"
puts Two.shelf_size(Two::Shelf.new([nil, Leaf], 2))
puts "#{Two.root_number(Two::Rose.new(1, [Two::Rose.new(2, [])]))} #{Two.root_text(Two::Rose.new("r", [Two::Rose.new("s", [])]))}"
puts "#{Two.first_number(step(3))} #{Two.first_text(step("t"))} #{Two.first_length(Two::Path::Step.new([1, 2], Two::Path::Here.new))}"

["x", nil, -1, 1.5, true].each do |bad|
  tree = node(Leaf, bad, Leaf)
  refused("sum_tree #{bad.inspect}") { Two.sum_tree(tree) }
  refused("root_number #{bad.inspect}") { Two.root_number(Two::Rose.new(bad, [])) }
  refused("first_number #{bad.inspect}") { Two.first_number(step(bad)) }
  refused("more_number #{bad.inspect}") { Two.more_number(page(bad, [], []), 0) }
  refused("sum_wood #{bad.inspect}") { Two.sum_wood(Two::Wood.new("oak", tree, [])) }
end
[3, nil, "\xff"].each do |bad|
  tree = node(Leaf, bad, Leaf)
  refused("join_tree #{bad.inspect}") { Two.join_tree(tree) }
  refused("root_text #{bad.inspect}") { Two.root_text(Two::Rose.new(bad, [])) }
  refused("first_text #{bad.inspect}") { Two.first_text(step(bad)) }
  refused("join_wood #{bad.inspect}") { Two.join_wood(Two::Wood.new("oak", tree, [])) }
end

# what a value is made of is looked at where it is made, whichever type it is for
Fake = Struct.new(:l, :key, :r)
["junk", nil, Fake.new(Leaf, 40, Leaf), 3].each do |child|
  refused("Node #{child.inspect}") { node(child, 1, Leaf) }
  refused("Node, right #{child.inspect}") { node(Leaf, "x", child) }
  refused("Wood #{child.inspect}") { Two::Wood.new("oak", child, []) }
  refused("Rose #{child.inspect}") { Two::Rose.new(1, [child]) }
  refused("Step #{child.inspect}") { step(1, child) }
end
refused("Wood, rings") { Two::Wood.new("oak", Leaf, [1, -1]) }

# and an array inside of one isn't gone through again by each method
many = (0...1_000_000).to_a
big = Two::Wood.new("oak", Leaf, many)
whole = page(1, many, many)
tree = node(Leaf, big, Leaf)
tips = Two::Bin::Tip.new(many)
[-> { Two.ring(big, 5) }, -> { Two.bin_number(tips, 5) }, -> { Two.more_number(whole, 5) }, -> { Two.root_ring(tree, 5) }].each_with_index do |call, i|
  took = Array.new(5) do
    t = Process.clock_gettime(Process::CLOCK_MONOTONIC)
    20.times { call.() }
    Process.clock_gettime(Process::CLOCK_MONOTONIC) - t
  end
  raise "call #{i} goes through the array" unless took.min < 0.005
end
