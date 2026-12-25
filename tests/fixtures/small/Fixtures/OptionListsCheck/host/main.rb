require_relative "tests/fixtures/small/fixtures/option_lists"

O = Tests::Fixtures::Small::Fixtures::OptionLists

if __FILE__ == $PROGRAM_NAME
  t = O.gather([O.leaf(2), nil, O.leaf(3)])
  [t, O.wrap(t), O.wrap(O.wrap(O.leaf(7)))].each { |x| puts O.shown(x) }
end
