# frozen_string_literal: true

# See held-maps.sh.
require_relative "held/rb/tests/fixtures/machine/held_maps"
H = Tests::Fixtures::Machine::HeldMaps
Rt = Leanto::Rt
def n(...) = Rt::Node.new(...)

def refused
  yield
  false
rescue ArgumentError
  true
end

def must(ok, what) = ok || abort("held_maps.rb: #{what}")

# a value that isn't of its type: at the top, below, a key, a size, and what is no node; the second time too
[n(1, "a", -1, nil, nil), n(2, "b", 1, n(1, "a", nil, nil, nil), nil), n(1, 2, 3, nil, nil), n(-1, "a", 1, nil, nil), n(2, "b", 1, nil, "c")].each do |bad|
  2.times do
    must(refused { H.find(bad, "a") } && refused { H.total(H::Box.new(bad)) } && refused { H.put(H::Box.new(bad), "a", 1) }, bad.inspect)
  end
end
good = H.put(H::Box.new(nil), "a", 1).counts
must(!refused { H.find(good, "a") } && !refused { H.total(H::Box.new(good)) }, "a right one")
# one that passed as another type
must(refused { H.has(Rt::Set.new(good), "a") } && !refused { H.has(Rt::Set.new(n(1, "a", true, nil, nil)), "a") }, "another type")
must(refused { H.nest(n(1, 1, n(1, "a", Rt::Cons.new(-3, nil), nil, nil), nil, nil)) }, "a map in a map")
must(!refused { H.nest(n(1, 1, n(1, "a", Rt::Cons.new(3, nil), nil, nil), nil, nil)) }, "a right map in a map")
# what is remembered is no part of the value; of a frozen one nothing is
other = Marshal.load(Marshal.dump(good))
must(other == good && other.inspect == good.inspect && other.hash == good.hash && other.passed.nil?, "a copy")
must(!refused { H.find(n(1, "a", 1, nil, nil).freeze, "a") }, "a frozen one")
must(!refused { H.deep(nil) } && !refused { H.deep(Rt::Some.new(nil)) } && !refused { H.deep(Rt::Some.new(3)) }, "options")
must(refused { H.deep(Rt::Some.new(-1)) } && refused { H.deep(Rt::Some.new("3")) } && refused { H.deep(3) }, "wrong options")

r = Random.new(1)
passing = [nil]
failing = []
20_000.times do |i|
  kids = Array.new(2) { !failing.empty? && r.rand < 0.05 ? [failing.last(20).sample(random: r), true] : [passing.last(30).sample(random: r), false] }
  # (a map no more than 7 deep, which `size` says here: an error shows the whole)
  kids = kids.map { |k, no| k && k.size > 6 ? [nil, false] : [k, no] }
  val = r.rand < 0.03 ? -1 : i
  m = n(1 + kids.map { |k, _| k ? k.size : 0 }.max, i.to_s, val, kids[0][0], kids[1][0])
  fails = val.negative? || kids.any?(&:last)
  (fails ? failing : passing) << m
  asked = [[m, fails], [passing.sample(random: r), false]]
  asked << [failing.sample(random: r), true] unless failing.empty?
  asked.each { |x, no| must(refused { H.find(x, "a") } == no, "map #{i}") if r.rand < 0.6 }
end
puts "Ruby refuses what isn't of its type in a map"
