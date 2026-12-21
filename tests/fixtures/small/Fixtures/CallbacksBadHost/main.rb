require_relative "tests/fixtures/small/fixtures/callbacks"

C = Tests::Fixtures::Small::Fixtures::Callbacks

# A host that breaks the callback's type. Generated code must stop with an error; returning is the bug.
def bad(name)
  r = yield
  puts "WRONG #{name}: returned #{r.class} #{r.inspect}"
rescue StandardError, ScriptError
  puts "ok #{name}: error"
end

bad("nat negative") { C.twice(->(_x) { -1 }, 5) }
bad("nat sum negative") { C.sum_mapped(->(_x) { -1 }, [1, 2]) }
bad("nat a float") { C.twice(->(_x) { 1.5 }, 5) }
bad("nat nil") { C.twice(->(_x) { nil }, 5) }
bad("bool zero (truthy in Ruby)") { C.pick(->(_x) { 0 }, 4, 7) }
bad("bool a string") { C.pick(->(_x) { "no" }, 4, 7) }
bad("string a number") { C.label(->(_x) { 5 }, 1) }
bad("string a symbol") { C.label(->(_x) { :s }, 1) }
bad("int a float") { C.shift(->(_x) { 2.5 }, "v=", 1) }
