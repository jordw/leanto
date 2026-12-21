require_relative "tests/fixtures/small/fixtures/host_twins"

H = Tests::Fixtures::Small::Fixtures::HostTwins

def ns(xs) = xs.join(",")

def render_trail(t) = "#{t.label}|#{ns(t.seen)}|#{t.best.nil? ? "-" : t.best}"

def render_rows(t) = "#{t.label}|#{t.seen.map { |r| ns(r) }.join(";")}"

def render_step(s)
  s.is_a?(H::Step::Await) ? "await [#{ns(s.state)}] #{s.request}" : "done [#{ns(s.result)}]"
end

if __FILE__ == $PROGRAM_NAME
  t = H.extend_(H.start_trail("x", [1, 2, 3]), 10)
  puts H.trail_sum(t)
  puts render_trail(t)
  puts H.trail_sum(H::Trail.new("h", [7, 8], nil))
  puts H.trail_rows(H.rows_of([4, 5]))
  puts render_rows(H.rows_of([4, 5]))
  puts H.trail_rows(H::Trail.new("ab", [[1], [2, 3]], nil))
  b = H.begin_(["p", "q"])
  puts render_step(b)
  puts render_step(H.advance(b, 9))
  puts ns(H.finish(H.advance(b, 9)))
  puts render_step(H.advance(H::Step::Done.new([5]), 3))
  puts render_step(H.begin_([]))
  puts ns(H.finish(H::Step::Done.new([1, 2])))
  puts H.encode_trail_of_nat(t)
  puts H.encode_step(H.advance(b, 9))
  puts H.encode_trail_of_list_nat(H.rows_of([4, 5]))
end
