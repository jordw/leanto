require_relative "tests/fixtures/small/fixtures/recursive_types"

R = Tests::Fixtures::Small::Fixtures::RecursiveTypes

def keys(tree) = tree.is_a?(R::Tree::Leaf) ? [] : keys(tree.left) + [tree.key] + keys(tree.right)

if __FILE__ == $PROGRAM_NAME
  rule = R::Rule::And.new(R::Rule::Not.new(R::Rule::Not.new(R::Rule::Role.new("admin"))),
                          R::Rule::Or.new(R::Rule::Above.new(100), R::Rule::Not.new(R::Rule::Role.new("guest"))))
  query = R::Query::Both.new(R::Query::Tags.new(["a", "b"]), R::Query::Both.new(R::Query::Tags.new([]), R::Query::Tags.new(["c"])))
  simple = R.simplify(rule)
  puts R.text(rule), R.text(simple)
  puts "#{R.depth(rule)} #{R.depth(simple)}"
  puts "#{R.same(rule, simple)} #{R.same(simple, R.simplify(simple))}"
  [["admin", 5], ["guest", 500], ["admin", 500]].each { |r, c| puts R.allows(R::Who.new(r, c), rule) }
  [500, 0].each do |cents|
    found = R.first(R::Who.new("guest", cents), [R::Named.new("x", rule), R::Named.new("y", R::Rule::Above.new(1))])
    puts found.nil? ? "none" : R.text(found)
  end
  puts "#{R.names(query).join(",")} #{R.names(R.swap(query)).join(",")}"
  tree = [4, 2, 9, 2, 7].reduce(R::Tree::Leaf.new) { |t, k| R.insert(k, t) }
  puts "#{R.sum(tree)} #{keys(tree).join(",")}"
  puts R.last("-", R::Path::Step.new("a", R::Path::Step.new("b", R::Path::Done.new)))
  puts R.last("-", R::Path::Done.new)
  puts R.depth((1..200).reduce(rule) { |r, _| R::Rule::And.new(r, R::Rule::Role.new("x")) })
end
