# frozen_string_literal: true

# The generated Ruby against Lean's own answers (tests/fixtures/small/Vectors.lean, tests/fixtures/small/SampleVectors.lean).
require "json"

dir = File.expand_path("../../../../.lake/rb-new", __dir__)
Dir["#{dir}/*.rb"].each { |f| require f }
Rt = Leanto::Rt

def camel(s) = s.to_s.delete_suffix("_").gsub(/_([a-z0-9])/) { $1.upcase }

# What Lean's JSON has for a value: numbers as strings, lists as arrays.
def out(v)
  case v
  when Integer then v.to_s
  when Symbol then camel(v)
  when Rt::Cons, Array then v.to_a.map { |x| out(x) }
  when Rt::Node then out(Ops.stock_list(v))
  when Rt::Record
    names = v.class.name.split("::")
    tag = names.length == 3 ? { "tag" => names.last.sub(/^./, &:downcase) } : {}
    tag.merge(v.to_h.to_h { |k, x| [camel(k), camel(k) == "evidence" && x.nil? ? [] : out(x)] })
  else v
  end
end

NATS = %w[amount now requestedAt expiresAt lowMax mediumMax].freeze
def into(type, v)
  fields = type.instance_method(:initialize).parameters.map { |_, f| camel(f) }
  type.new(*fields.map do |f|
    x = v.fetch(f)
    case f
    when "action" then into(Consent::ActionDesc, x)
    when "policy" then into(Consent::Policy, x)
    when "ev" then union(Consent::Evidence, x)
    else NATS.include?(f) ? Integer(x) : x
    end
  end)
end
def union(type, v) = into(type.const_get(v["tag"].sub(/^./, &:upcase)), v)

ints = ->(xs) { xs.map { |x| Integer(x) } }
list = ->(xs) { Rt.list(xs) }
nums = ->(xs) { Rt.list(ints.(xs)) }
map = ->(m) { m.reduce(Ops.no_stock) { |t, (k, v)| Ops.stock(t, k, Integer(v)) } }
int = ->(x) { Integer(x) }
same = ->(x) { x }
two = [int, int]
args = {
  "nats" => two, "ints" => two, "intConv" => two, "u8" => two, "u16" => two, "u32" => two, "u64" => two, "uConv" => two,
  "strs" => [same, same], "initials" => [same], "text" => [same, same], "splits" => [same, same], "json" => [same],
  "checked" => [ints, int], "depth" => [same], "narrow" => [int], "digits" => [same], "total" => [int], "shift" => [int], "arrs" => [ints, int, int],
  "noNats" => [], "sumDown" => [int, int], "bigSum" => [], "mulN53" => [int, int], "addN53" => [int, int], "mulI53" => [int, int], "cmp53" => [int, int], "bigMap" => [], "bigFilter" => [], "bigFoldr" => [], "bigAppend" => [], "bigFlatMap" => [], "bigSumR" => [], "bigDblR" => [], "bigFilterR" => [], "bigIdsR" => [], "bigCountR" => [], "bigPickR" => [], "bigStock" => [int], "stockUp" => [same], "notes" => [same], "lists" => [ints, ints], "arrays" => [ints], "slices" => [ints, ints, int, int],
  "stock" => [map, same, int], "stockTotal" => [map], "tierPct" => [:to_sym.to_proc],
  "subtotal" => [->(xs) { xs.map { |x| Cart::LineItem.new(x["sku"] || "", Integer(x["unitCents"]), Integer(x["qty"])) } }]
}
churn = lambda do |k|
  m = Ops.no_stock
  200.times { |i| m = Ops.stock(m, (i * k % 211).to_s, i + 1) }
  100.times { |i| m = Ops.remove(m, (i * k % 211).to_s) }
  m
end

bad = 0
check = lambda do |what, got, want|
  next if got == want

  bad += 1
  puts "DIFF #{what}\n got #{got.inspect}\nLean #{want.inspect}" if bad <= 5
end
# an empty list is `nil` here and [] in Lean's JSON
empty = ->(v) { v.is_a?(Array) ? (v.empty? ? nil : v.map(&empty)) : v }

ops = JSON.parse(File.read("#{dir}/ops.json"))
ops.each do |f, as, want|
  got = if f == "churn" then churn.(Integer(as[0]))
        else
          mod = %w[subtotal tierPct].include?(f) ? Cart : Ops
          mod.public_send(f.gsub(/([a-z])([A-Z])/) { "#{$1}_#{$2.downcase}" }, *as.zip(args.fetch(f)).map { |a, g| g.(a) })
        end
  check.("#{f} #{as}", empty.(out(got)), empty.(want))
end
puts "#{ops.length - bad} of #{ops.length} agree with Lean, #{ops.map(&:first).uniq.length} functions"

# Lists fixture against Lean's answers (boundary wrappers are trusted code).
raise "totalBag" unless Ops.total_bag(Ops::Bag.new([1, 2, 3], "x")) == 6
raise "totalBag empty" unless Ops.total_bag(Ops::Bag.new([], "")) == 0
_bag = Ops.bag_of([4, 5], "y")
raise "bagOf" unless _bag.label == "y" && _bag.items == [4, 5]
raise "shifted" unless Ops.shifted([[10, [1, 2]], [100, [3]]]) == [11, 12, 103]
raise "shifted empty" unless Ops.shifted([]) == []
raise "sumOpt" unless Ops.sum_opt([1, 2]) == 3 && Ops.sum_opt(nil) == 0
raise "cmdSize login" unless Ops.cmd_size(Ops::Cmd::Login.new(["a", "b"])) == 2
raise "cmdSize login none" unless Ops.cmd_size(Ops::Cmd::Login.new(nil)) == 0
raise "cmdSize ping" unless Ops.cmd_size(Ops::Cmd::Ping.new) == 1
raise "cmdSize store" unless Ops.cmd_size(Ops::Cmd::Store.new(Ops::Inner.new(["x", "y"], 2))) == 4
raise "cmdOf 0" unless Ops.cmd_of(0).is_a?(Ops::Cmd::Ping)
raise "cmdOf 5" unless Ops.cmd_of(5).is_a?(Ops::Cmd::Login) && Ops.cmd_of(5).sessions == ["a", "b"]
_in = Ops.inner_of(["t"], 3)
raise "innerOf" unless _in.tags == ["t"] && _in.n == 3
_wc = Ops.wrap_cmd(Ops::Inner.new(["x"], 2))
raise "wrapCmd" unless _wc.is_a?(Ops::Cmd::Store) && _wc.inner.tags == ["x"] && _wc.inner.n == 2
raise "cmdTotal" unless Ops.cmd_total(Ops::Cmd::Ping.new) == 4

ver = ->(s) { Semver.version_parse(s) }
n2 = ->(m, f) { ->(a, b) { m.public_send(f, Integer(a), Integer(b)) } }
s1 = ->(m, f) { ->(s) { m.public_send(f, s) } }
i1 = ->(m, f) { ->(s) { m.public_send(f, Integer(s)) } }
arr = ->(l) { l }  # what exported functions return is an Array
samples = {
  "parse" => s1.(Money, :parse), "format" => i1.(Money, :format),
  "roundTrip" => ->(s) { (v = ver.(s)) && Semver.version_to_string(v) },
  "compare" => ->(a, b) { Semver.version_compare(ver.(a), ver.(b)) }, "satisfies" => ->(r, v) { Semver.satisfies(r, ver.(v)) },
  "luhnValid" => s1.(Validators, :luhn_valid), "luhnCheckDigit" => s1.(Validators, :luhn_check_digit), "ibanValid" => s1.(Validators, :iban_valid),
  "fnv1a" => s1.(Flags, :fnv1a), "bucket" => ->(f, u) { Flags.bucket(f, u) }, "inRollout" => ->(f, u, p) { Flags.in_rollout(f, u, Integer(p)) },
  "convertCents" => n2.(Money, :convert_cents), "percentOf" => n2.(Money, :percent_of), "splitCharge" => n2.(Money, :split_charge),
  "chargeRemainder" => n2.(Money, :charge_remainder), "centsAdd" => n2.(Money, :cents_add), "roundDiv" => n2.(Money, :round_div),
  "ledgerBalance" => ->(cs) { Money.ledger_balance(ints.(cs)) },
  "fitsI8" => i1.(Validators, :fits_i8), "fitsI16" => i1.(Validators, :fits_i16), "fitsI32" => i1.(Validators, :fits_i32),
  "parseInt64" => s1.(Validators, :parse_int64), "parseI8" => s1.(Validators, :parse_i8), "parseI16" => s1.(Validators, :parse_i16),
  "parseI32" => s1.(Validators, :parse_i32), "wireCount" => s1.(Validators, :wire_count), "byteChecksum" => s1.(Validators, :byte_checksum),
  "frameValid" => ->(c, k, p) { Validators.frame_valid(Integer(c), Integer(k), p) },
  "paxos" => lambda do |*a|
    size, drop, timeout, seed, steps = a.map { |x| Integer(x) }
    c = Paxos.simulate(Paxos::Config.new(size, drop, timeout), seed, steps)
    [arr.(Paxos.cluster_chosen(c)), Paxos.cluster_agrees(c), c.steps, c.delivered, c.dropped, arr.(c.inflight).length, c.seed]
  end,
  "orset" => lambda do |n, ops|
    ops = ops.map do |k, a, b, e|
      case Integer(k)
      when 0 then Orset::Op::Add.new(Integer(a), e)
      when 1 then Orset::Op::Remove.new(Integer(a), e)
      else Orset::Op::Merge.new(Integer(a), Integer(b))
      end
    end
    Orset.run(Integer(n), ops).map do |r|
      s = r.state
      [arr.(Orset.elements(Orset.state_elements(s))), s.adds.tree&.size || 0, s.removed.tree&.size || 0, Orset.state_contains(s, "e3")]
    end
  end,
  "raft" => lambda do |*a|
    size, drop, seed, steps = a.map { |x| Integer(x) }
    c = Raft.simulate(Raft::Config.new(size, 4, 12, 6, 2, 2, drop, 5), seed, steps)
    [arr.(Raft.cluster_leaders(c)), c.committed.map { |e| [e.term, e.cmd] }, c.nodes.map { |n| [n.current_term, n.log.length, n.commit_index] },
     Raft.cluster_election_safety(c), Raft.cluster_log_matching(c), Raft.cluster_state_machine_safety(c), Raft.cluster_leader_completeness(c),
     c.delivered, c.dropped, c.duplicated, c.crashes, c.partitions, c.requests, c.seed]
  end
}
before = bad
n = 0
data = JSON.parse(File.read("#{dir}/samples.json"))
data["rows"].each do |f, as, want|
  n += 1
  check.("#{f} #{as}", out(samples.fetch(f).(*as)), want)
end
asked = []
data["runs"].each do |run|
  s = Consent.start(into(Consent::ConsentRequest, run["request"]))
  run["steps"].each_with_index do |want, i|
    n += 1
    check.("consent", out(s), want)
    asked |= [want.dig("request", "tag") || "done"]
    break if s.is_a?(Consent::Step::Done) || i == run["responses"].length

    s = Consent.resume(s.state, union(Consent::Response, run["responses"][i]))
  end
end
puts "#{n - bad + before} of #{n} sample answers agree with Lean; consent asked for: #{asked.join(", ")}"

# Under RBS's runtime type checks (check.sh) the signatures are the test: every call above checked its arguments and its
# result against them, and raised if they did not fit. Wrong arguments are refused by the checker before the code sees them.
if ENV.key?("RBS_TEST_TARGET")
  puts "#{n} sample calls checked against the signatures" if bad.zero?
  exit(bad.positive? ? 1 : 0)
end

# What is not a value of the argument's type is refused, and says where.
refused = [
  ["a", -> { Cart.tier_pct("basic") }], ["a", -> { Cart.tier_pct(:gold_) }], ["cents", -> { Money.format(1.5) }], ["cents", -> { Money.format(nil) }],
  ["s", -> { Money.parse(nil) }], ["s", -> { Money.parse("\xff") }], ["s", -> { Money.parse("a".b) }], ["seed", -> { Paxos.simulate(Paxos::Config.new(3, 0, 0), 2**64, 1) }],
  ["steps", -> { Paxos.simulate(Paxos::Config.new(3, 0, 0), 1, -1) }], ["cfg", -> { Paxos.simulate(nil, 1, 1) }], ["Config#size", -> { Paxos::Config.new("3", 0, 0) }],
  ["Ballot#node", -> { Paxos::Ballot.new(1, 2).with(node: -1) }], ["charges", -> { Money.ledger_balance(Rt.list([1, 2])) }], ["charges", -> { Money.ledger_balance([1, "2"]) }],
  ["charges", -> { Money.ledger_balance(nil) }]
]
refused.each do |place, f|
  f.call
  bad += 1
  puts "not refused: #{place}"
rescue ArgumentError => e
  next if e.message.start_with?("#{place}: expected")

  bad += 1
  puts "refused for another reason: #{place}: #{e.message}"
end
puts "#{refused.length} wrong arguments tried"
exit 1 if bad.positive?
