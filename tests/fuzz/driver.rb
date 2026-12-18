# Differential fuzz driver (Ruby): see driver.mts for the protocol.
# Args: <pricing.rb> <billing.rb> <cases.jsonl>
require 'json'
$VERBOSE = nil
require ARGV[0]
require ARGV[1]
P = Small::Fixtures::Pricing
B = Billing
def enc(v)
  case v
  when Integer then v.to_s
  when true, false then v
  when nil then nil
  when Array then v.map { |x| enc(x) }
  when Leanto::Rt::Cons
    out = []
    l = v
    until l.nil?
      out << enc(l.head)
      l = l.tail
    end
    out
  else v.to_s
  end
end
def rblist(xs)
  xs.reverse.inject(nil) { |t, h| Leanto::Rt::Cons.new(h, t) }
end
bad = 0; n = 0
File.readlines(ARGV[2]).each do |line|
  next if line.strip.empty?
  c = JSON.parse(line); n += 1
  a = c["args"]
  got = case c["fn"]
        when "basisPoints" then enc(P.basis_points(Integer(a[0]), Integer(a[1])))
        when "allocate" then (v = P.allocate_(Integer(a[0]), rblist(a[1].map { |x| Integer(x) })); v.nil? ? [] : enc(v))
        when "instalments" then (v = P.instalments(Integer(a[0]), Integer(a[1])); v.nil? ? [] : enc(v))
        when "isLeap" then B.is_leap(Integer(a[0]))
        when "daysInMonth" then enc(B.days_in_month(Integer(a[0]), Integer(a[1])))
        when "parseDigits" then (v = B.parse_digits(a[0]); v.nil? ? nil : v.to_s)
        end
  if got != c["want"]
    bad += 1
    puts "DIFF #{c['fn']} #{a.inspect} got #{got.inspect} Lean #{c['want'].inspect}" if bad <= 5
  end
end
puts "fuzz-rb: #{n - bad} of #{n} agree with Lean"
exit(bad.zero? ? 0 : 1)
