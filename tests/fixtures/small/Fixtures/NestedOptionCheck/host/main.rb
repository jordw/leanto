require_relative "tests/fixtures/small/fixtures/nested_option"

N = Tests::Fixtures::Small::Fixtures::NestedOption
Some = Leanto::Rt::Some

def show(x)
  return "none" if x.nil?
  x.val.nil? ? "some none" : "some (some #{x.val})"
end

def show_list(x)
  return "none" if x.nil?
  x.val.nil? ? "some none" : "some (some [#{x.val.join(",")}])"
end

if __FILE__ == $PROGRAM_NAME
  # none, some none, some (some 5): three different values, none of them collapsed
  [nil, Some.new(nil), Some.new(5)].each { |x| puts "#{N.code(N.keep(x))} #{show(N.keep(x))}" }
  [0, 1, 2].each { |k| puts show_list(N.wrap(["a", "b"], k)) }
end
