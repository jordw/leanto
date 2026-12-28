require_relative "tests/fixtures/small/fixtures/map_beside"

M = Tests::Fixtures::Small::Fixtures::MapBeside
m = M.count(M.count(M.no_counts, "a", M::Tagged.new([1, 2])), "b", M::Tagged.new([]))
puts M.entries(m).join(",")
puts M.entries(M.count(m, "a", M::Tagged.new([3]))).join(",")
puts M.pages_in(M.book(["x", "yy", "x"]))
