require_relative "tests/fixtures/small/fixtures/callbacks_order"

C = Tests::Fixtures::Small::Fixtures::CallbacksOrder

$log = []
f = ->(x) { $log << "f #{x}"; 3 * x + 1 }
h = ->(a, b) { $log << "h #{a} #{b}"; 10 * a + b }
p = ->(x) { $log << "p #{x}"; x % 2 == 0 }

def report(what, value)
  puts "#{what} #{value} | #{$log.join("; ")}"
  $log = []
end

report("argOrder", C.arg_order(f, h, 1, 2).to_s)
report("sumOrder", C.sum_order(f, 1, 2).to_s)
report("andOrder 0 1", C.and_order(p, 0, 1).to_s)
report("andOrder 1 0", C.and_order(p, 1, 0).to_s)
report("orOrder 0 1", C.or_order(p, 0, 1).to_s)
report("orOrder 1 0", C.or_order(p, 1, 0).to_s)
report("ifOrder 2", C.if_order(p, f, 2).to_s)
report("ifOrder 3", C.if_order(p, f, 3).to_s)
report("condOrder 2 4", C.cond_order(p, f, 2, 4).to_s)
report("condOrder 2 3", C.cond_order(p, f, 2, 3).to_s)
report("condOrder 1 4", C.cond_order(p, f, 1, 4).to_s)
report("matchOrder succ", C.match_order(f, 5).to_s)
report("matchOrder zero", C.match_order(f, 0).to_s)
report("letOrder", C.let_order(f, 1, 2).to_s)
report("nested", C.nested(f, h, 1, 2).to_s)
report("mapSum", C.map_sum(f, [1, 2, 3]).to_s)
report("foldrOrder", C.foldr_order(h, [1, 2, 3]).to_s)
report("foldTwice", C.fold_twice(h, [1, 2, 3]).to_s)
report("foldFirsts", C.fold_firsts(f, [1, 2, 3]).to_s)
report("filterCount", C.filter_count(p, [1, 2, 3, 4]).to_s)
report("recList", C.rec_list(f, [1, 2, 3]).to_s)
report("spec", C.spec(f, 1).to_s)
report("viaBranch even", C.via_branch(p, f, 2).to_s)
report("viaBranch odd", C.via_branch(p, f, 3).to_s)
