require_relative "tests/fixtures/small/fixtures/callbacks_dead"

C = Tests::Fixtures::Small::Fixtures::CallbacksDead

$log = []
f = ->(x) { $log << "f #{x}"; 3 * x + 1 }
h = ->(a, b) { $log << "h #{a} #{b}"; 10 * a + b }
p = ->(x) { $log << "p #{x}"; x % 2 == 0 }

def report(what, value)
  puts "#{what} #{value} | #{$log.join("; ")}"
  $log = []
end
report("unusedLet small", C.unused_let(f, 4).to_s)
report("unusedLet large", C.unused_let(f, 8).to_s)
report("oneBranch even", C.one_branch(p, f, 2).to_s)
report("oneBranch odd", C.one_branch(p, f, 3).to_s)
