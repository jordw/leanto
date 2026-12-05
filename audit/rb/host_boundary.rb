# frozen_string_literal: true

# What host Ruby code can do to generated values (audit/rb/gen/probe/host.rb,
# from audit/rb/probe/Probe/Host.lean). Lean's answers are in comments; they
# need no computation beyond the definitions.
require_relative "gen/probe/host"
H = Probe::Host

def show(label)
  r = yield
  puts "#{label}: => #{r.inspect[0, 200]}"
rescue StandardError => e
  puts "#{label}: #{e.class}: #{e.message[0, 160]}"
end

puts "-- an enum is any Symbol: a typo is not rejected"
show("level_rank(:hihg)  (Lean: no such value; a type error)") { H.level_rank(:hihg) }
show("bump(:hihg)") { H.bump(:hihg) }
show("is_high(\"high\")  (a String, not the Symbol)") { H.is_high("high") }
show("Level.include?(:hihg)") { H::Level.include?(:hihg) }
puts "-- a union has no common class to test or match against"
show("Shape::Circle.new(r: 1).is_a?(Shape)") { H::Shape::Circle.new(r: 1).is_a?(H::Shape) }
show("area(St.new(...))  (Lean: a type error)") { H.area(H::St.new(log: [], names: [], label: "")) }
puts "-- a Nat field or argument accepts any Integer (or anything)"
show("sum_sub(-3, 2)  (Nat - Nat is never negative in Lean)") { H.sum_sub(-3, 2) }
show("area(Circle.new(r: -2))") { H.area(H::Shape::Circle.new(r: -2)) }
show("area(Circle.new(r: 1.5))") { H.area(H::Shape::Circle.new(r: 1.5)) }
show("Shape::Circle.new(r: nil)") { H.area(H::Shape::Circle.new(r: nil)) }
puts "-- Data is frozen, its arrays and strings are not"
s = H::St.new(log: [1], names: ["a"], label: +"x")
show("s.log << 2; s") { s.log << 2; s }
show("s.label << \"!\"; label(s)") { s.label << "!"; H.label(s) }
puts "-- results share structure with arguments (Ruby norm, but no freezing)"
r = H.label(s)
show("label(s) << '?'; s.label") { r << "?"; s.label }
puts "-- a returned string literal is frozen, a computed one is not"
show("greeting(nil).frozen?") { H.greeting(nil).frozen? }
show("greet(\"a\").frozen?") { H.greet("a").frozen? }
show("greeting(nil) << '!'") { H.greeting(nil) << "!" }
puts "-- in-place updates never touch the host's arrays (Own.lean)"
xs = [1, 2]
show("push_in(xs, 3); xs") { H.push_in(xs, 3); xs }
show("push_in on a frozen array") { H.push_in([1].freeze, 2) }
st = H::St.new(log: [0], names: [], label: "")
show("run(st, 3) twice; st.log") { H.run(st, 3); H.run(st, 3); st.log }
show("both(st)") { H.both(st) }
str = +"ab"
show("append_str(str, 2); str") { H.append_str(str, 2); str }
show("append_str(frozen, 2)") { H.append_str("ab".freeze, 2) }
puts "-- a returned array is the host's to mutate; constants are rebuilt per call"
t = H.get_table(nil)
show("get_table(nil) << 99; get_table(nil)") { t << 99; H.get_table(nil) }
