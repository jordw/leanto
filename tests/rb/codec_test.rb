# frozen_string_literal: true

# JSON codecs (docs/design.md §3.5) against Lean's own encoding; port of
# tests/ts/codec.test.ts. Every case of tests/vectors/codecs.json (from
# tests/vectors/Codecs.lean, written by `Leanto.EncodeJson`) is computed again
# here from its kind and args: the generated codec must decode Lean's JSON to
# that value and encode the value to Lean's JSON text exactly. Then round
# trips over random values, and decoders' errors on malformed input (the
# TypeScript decoders' messages, word for word).
require "json"
require "minitest/autorun"
require_relative "gen/examples/cart"
require_relative "gen/examples/or_set"
require_relative "gen/examples/paxos"
require_relative "gen/examples/raft"
require_relative "gen/examples/semver"
require_relative "gen/fixtures/bounded"
require_relative "gen/fixtures/classes"
require_relative "gen/fixtures/lib"
require_relative "gen/fixtures/nested_option"
require_relative "gen/fixtures/generic_option"
require_relative "gen/fixtures/json_names"
require_relative "gen/fixtures/regress"
require_relative "gen/fixtures/semantics"
require_relative "gen/fixtures/spike"
require_relative "gen/fixtures/trees"
require_relative "gen/fixtures/lean_lib"

class CodecTest < Minitest::Test
  Rt = Leanto::Rt
  C = Examples::Cart
  O = Examples::ORSet
  P = Examples::Paxos
  R = Examples::Raft
  S = Examples::Semver
  B = Fixtures::Bounded
  K = Fixtures::Classes
  L = Fixtures::Lib
  G = Fixtures::Regress
  M = Fixtures::Semantics
  X = Fixtures::Spike
  N = Fixtures::NestedOption
  GO = Fixtures::GenericOption
  JN = Fixtures::JsonNames
  T = Fixtures::Trees
  VECTORS = JSON.parse(File.read(File.join(__dir__, "../vectors/codecs.json")))

  PAXOS_CFGS = [P::Config.new(3, 0, 2), P::Config.new(5, 10, 5), P::Config.new(7, 30, 10)].freeze
  RAFT_CFGS = [R::Config.new(3, 3, 10, 8, 0, 0, 0, 0), R::Config.new(5, 3, 8, 5, 1, 1, 10, 5)].freeze
  ORSET_OPS = [
    O::Op::Add.new(0, "a"), O::Op::Add.new(1, "b"), O::Op::Add.new(0, "𝄞"), O::Op::Remove.new(0, "a"),
    O::Op::Merge.new(1, 0), O::Op::Add.new(2, "é"), O::Op::Merge.new(2, 1), O::Op::Remove.new(2, "b"),
    O::Op::Add.new(1, "a"), O::Op::Merge.new(0, 2)
  ].freeze
  WIDE = G::Wide.new(1, 2, 3)
  PAXOS_STEP = Rt.prod_codec(P.node_codec, Rt.list_codec(P.packet_codec))
  RAFT_STEP = Rt.prod_codec(R.node_codec, Rt.list_codec(R.packet_codec))
  U8 = Rt.uint_codec(8)
  U16 = Rt.uint_codec(16)
  U32 = Rt.uint_codec(32)
  U64 = Rt.uint_codec(64)

  # kind => ->(args) { [codec, value] }; nil: not representable in Ruby
  KINDS = {
    "paxos.simulate" => ->(a) { [P.cluster_codec, P.simulate(PAXOS_CFGS[a[0].to_i], a[1].to_i, a[2].to_i)] },
    "raft.simulate" => ->(a) { [R.cluster_codec, R.simulate(RAFT_CFGS[a[0].to_i], a[1].to_i, a[2].to_i)] },
    "paxos.step.propose" => ->(_) { [PAXOS_STEP, P.step(P.node_init(1, [0, 2]), P::Event::Propose.new("v\"1\""))] },
    "paxos.step.timeout" => ->(_) { [PAXOS_STEP, P.step(P.node_init(1, [0, 2]), P::Event::Timeout.new)] },
    "raft.step.timeout" => ->(_) { [RAFT_STEP, R.step(R.node_init(1, [0, 2]), R::Event::ElectionTimeout.new)] },
    "raft.step.request" => ->(_) { [RAFT_STEP, R.step(R.node_init(1, [0, 2]), R::Event::ClientRequest.new("set x"))] },
    "orset.run" => ->(a) { [Rt.list_codec(O.replica_codec), O.run(3, ORSET_OPS.take(a[0].to_i))] },
    "semver.parse" => ->(a) { [Rt.option_codec(S.version_codec), S.version_parse(a[0])] },
    "cart.items" => lambda { |_|
      [Rt.list_codec(C.line_item_codec), [C::LineItem.new("a-1", 250, 3), C::LineItem.new("", 0, 2**64)]]
    },
    "cart.tiers" => ->(_) { [Rt.list_codec(C.tier_codec), %i[basic silver gold]] },
    "spike.pair" => ->(_) { [X.pair_codec(Rt.string_codec), X.swap(X::Pair.new("x", "y"))] },
    "spike.pairNat" => ->(_) { [X.pair_codec(Rt.nat_codec), X.swap(X::Pair.new(1, 2))] },
    "spike.shapes" => lambda { |_|
      [Rt.list_codec(X.shape_codec), [X::Shape::Circle.new(2), X::Shape::Rect.new(3, 4), X::Shape::Empty.new]]
    },
    "spike.posnat" => ->(_) { [X.pos_nat_codec, X.pos_nat_one] },
    "regress.odd" => ->(_) { [Rt.list_codec(G.odd_codec), G.odd_sample] },
    "regress.labeled" => ->(_) { [Rt.list_codec(G.labeled_codec), [G.mk_item("t"), G::Labeled::Blank.new]] },
    "regress.wide" => lambda { |_|
      [Rt.prod_codec(G.narrow_codec, G.wide_codec), [G.narrow(G.bump_a(WIDE)), G.bump_a(WIDE)]]
    },
    "regress.pt" => lambda { |_|
      [Rt.list_codec(G.pt_codec), [G::Pt.new(0, -5), G::Pt.new(7, 123_456_789_012_345_678_901_234_567_890)]]
    },
    "regress.widths" => ->(_) { [Rt.prod_codec(U8, U64), G.widths(4_294_967_295)] },
    "regress.meters" => ->(a) { [Rt.list_codec(G.meter_codec), G.meters(Integer(a[0]))] },
    "semantics.pt" => ->(_) { [M.pt_codec, M::Pt.new(-1, 1)] },
    "semantics.enums" => ->(_) { [Rt.prod_codec(M.suit_codec, Rt.list_codec(M.color_codec)), [:spades, %i[red blue]]] },
    "lib.split" => lambda { |_|
      [Rt.prod_codec(Rt.list_codec(L.order_codec), Rt.list_codec(L.order_codec)),
       L.split([L::Order.new("o1", 5, true), L::Order.new("o\n2", 0, false)])]
    },
    "classes.money" => ->(_) { [Rt.list_codec(K.money_codec), [K::Money.new(0), K::Money.new(12_345)]] },
    "classes.order" => lambda { |_|
      [Rt.list_codec(Fixtures::LeanLib.ordering_codec), [K.order(1, 2), K.order(2, 2), K.order(3, 2)]]
    },
    "builtin.strings" => lambda { |_|
      [Rt.list_codec(Rt.string_codec),
       ["", "\"quoted\" \\ back", "tab\tnl\ncr\rff\fbs\bnul\0us\x1f del\x7f", "é 𝄞 \u2028 \ue000"]]
    },
    "builtin.chars" => ->(_) { [Rt.list_codec(Rt.char_codec), ["a", "\"", "\0", "é", "𝄞", "\uffff"]] },
    "builtin.except" => lambda { |_|
      [Rt.list_codec(Rt.except_codec(Rt.string_codec, Rt.nat_codec)), [Rt::Ok.new(3), Rt::Err.new("bad")]]
    },
    "builtin.optionUnit" => ->(_) { [Rt.list_codec(Rt.boxed_option_codec(Rt.unit_codec)), [nil, Rt::Some.new(nil)]] },
    "builtin.options" => ->(_) { [Rt.list_codec(Rt.option_codec(Rt.nat_codec)), [nil, 0]] },
    "builtin.nestedOptions" => lambda { |_|
      [Rt.list_codec(Rt.boxed_option_codec(Rt.option_codec(Rt.nat_codec))), [nil, Rt::Some.new(nil), Rt::Some.new(0)]]
    },
    "builtin.optionMap" => ->(_) { [Rt.map_codec(Rt.string_codec, Rt.option_codec(Rt.nat_codec)), { "a" => nil, "b" => 2 }] },
    "nested.slots" => ->(a) { [N.slots_codec, N.mk_slots(N.parse_nested(a[0]), a[1] == "t")] },
    "generic.holder" => ->(a) { [GO.holder_at_option_t_codec(Rt.nat_codec), GO.mk_holder(GO.parse_opts(a[0]))] },
    "generic.holderOpts" => ->(a) { [GO.holder_at_option_t_codec(Rt.nat_codec), GO.holder_of_opts(GO.parse_opts(a[0]))] },
    # JSON keys and tags are Lean's names, not the generated identifiers
    "names.rate" => ->(a) { [JN.rate_codec, JN.mk_rate(Integer(a[0]))] },
    "names.shapes" => ->(a) { [Rt.list_codec(JN.shape_codec), JN.mk_shapes(Integer(a[0]))] },
    "names.dir" => ->(a) { [JN.dir_codec, JN.mk_dir(Integer(a[0]))] },
    "trees.full" => ->(a) { [T.tree_codec, T.tree_full(Integer(a[0]), Integer(a[1]), "n")] },
    "trees.path" => ->(a) { [T.tree_codec, T.tree_path(Integer(a[0]))] },
    "trees.value" => ->(a) { [T.value_codec, T.value_sample(Integer(a[0]))] },
    "trees.expr" => ->(a) { [T.expr_codec, T.expr_chain(Integer(a[0]))] },
    "builtin.uints" => lambda { |_|
      [Rt.prod_codec(U8, Rt.prod_codec(U16, Rt.prod_codec(U32, U64))),
       [255, [65_535, [4_294_967_295, 18_446_744_073_709_551_615]]]]
    },
    "builtin.ints" => ->(_) { [Rt.list_codec(Rt.int_codec), [0, -1, 1, -18_446_744_073_709_551_617]] },
    "builtin.bigNats" => ->(a) { [Rt.list_codec(Rt.nat_codec), [7**a[0].to_i, (10**a[0].to_i) + 1]] },
    "builtin.bigInts" => ->(a) { [Rt.list_codec(Rt.int_codec), [-(7**a[0].to_i), -(10**a[0].to_i) - 1]] },
    "builtin.map" => lambda { |_|
      [Rt.map_codec(Rt.prod_codec(Rt.string_codec, Rt.nat_codec), Rt.bool_codec),
       { ["b", 2] => true, ["a", 10] => false, ["a", 9] => true }]
    },
    "builtin.set" => ->(_) { [Rt.set_codec(Rt.string_codec), Rt.set_of_list(["z", "é", "𝄞", "\ue000", "a"])] },
    "builtin.treeMap" => lambda { |_|
      [Rt.tree_map_codec(Rt.string_codec, Rt.nat_codec),
       Rt.tmap_of_list(nil, [["z", 1], ["", 2], ["é", 3], ["😀", 4], ["a", 5], ["a", 6]])]
    },
    "builtin.treeSet" => ->(_) { [Rt.tree_set_codec(Rt.int_codec), Rt.tmap_set_of_list(nil, [3, -1, 2, 3])] },
    "builtin.unit" => ->(_) { [Rt.unit_codec, nil] }
  }.freeze

  def test_codecs_agree_with_leans_encoding_on_every_vector
    assert_equal 118, VECTORS.size
    seen = {}
    VECTORS.each do |v|
      kind = v["kind"]
      assert KINDS.key?(kind), "no Ruby case for #{kind}"
      seen[kind] = true
      mk = KINDS[kind] or next
      codec, value = mk.(v["args"])
      label = "#{kind} #{v['args'].join(' ')}"
      assert codec.decode(v["json"]) == value, "#{label}: decode(Lean's JSON) differs"
      assert_equal v["json"], codec.encode(value), "#{label}: encode differs"
      # and back: decode ∘ encode on the value, encode ∘ decode on the text
      assert codec.decode(codec.encode(value)) == value, label
      assert_equal v["json"], codec.encode(codec.decode(v["json"])), label
    end
    assert_equal KINDS.keys.sort, seen.keys.sort, "a Ruby case has no Lean vector"
  end

  # `some none` is `{"some": null}`: `boxed_option_codec`; `option_codec`
  # refuses a nullable inner codec, which would make it `none`.
  def test_option_of_a_nullable_type_is_boxed
    boxed = Rt.boxed_option_codec(Rt.option_codec(Rt.nat_codec))
    assert_equal '{"some":null}', boxed.encode(Rt::Some.new(nil))
    assert_equal Rt::Some.new(nil), boxed.decode('{"some":null}')
    assert_nil boxed.decode("null")
    assert_raises(Rt::DecodeError) { boxed.decode('{"other":1}') }
    assert_raises(ArgumentError) { Rt.option_codec(Rt.unit_codec) }
  end

  # The TS test's seeded generator.
  class Rand
    def initialize = @seed = 12_345

    def call(n)
      @seed = ((@seed * 1_103_515_245) + 12_345) % 2_147_483_648
      @seed % n
    end
  end

  CHARS = ["a", "Z", "0", "\"", "\\", "\n", "\0", "é", "𝄞", "\u2028", "\ue000", "\uffff"].freeze

  def test_random_values_round_trip_and_encode_deterministically
    r = Rand.new
    str = -> { Array.new(r.(5)) { CHARS[r.(CHARS.size)] }.join }
    big = -> { [0, 1, (2**64) - 1, 2**64, 10**30, r.(1000)][r.(6)] }
    many = ->(f) { Array.new(r.(4)) { f.() } }
    ballot = -> { P::Ballot.new(big.(), big.()) }
    msg = lambda {
      case r.(4)
      when 0 then P::Msg::Prepare.new(ballot.())
      when 1 then P::Msg::Promise.new(ballot.(), r.(2).zero? ? [ballot.(), str.()] : nil)
      when 2 then P::Msg::Nack.new(ballot.(), ballot.())
      else P::Msg::Decided.new(str.())
      end
    }
    state = lambda {
      tags = many.(-> { [str.(), O::Tag.new(big.(), big.())] })
      O::State.new(Rt.set_of_list(tags), Rt.set_of_list(tags.take(1)))
    }
    lease = -> { B::Lease.new(((r.(2) * 2) - 1) * r.(2**31) * r.(2**22), r.(2**31) * r.(2**22)) }
    cases = [
      -> { [Rt.list_codec(P.packet_codec), many.(-> { P::Packet.new(big.(), big.(), msg.()) })] },
      -> { [Rt.list_codec(C.line_item_codec), many.(-> { C::LineItem.new(str.(), big.(), big.()) })] },
      -> { [Rt.list_codec(G.pt_codec), many.(-> { G::Pt.new(big.(), r.(2).zero? ? big.() : -big.()) })] },
      -> { [X.pair_codec(Rt.option_codec(Rt.char_codec)), X::Pair.new(r.(2).zero? ? "𝄞" : nil, CHARS[r.(CHARS.size)])] },
      -> { [O.state_codec, state.()] },
      -> { [Rt.map_codec(Rt.string_codec, Rt.list_codec(Rt.int_codec)), many.(-> { [str.(), many.(-> { -big.() })] }).to_h] },
      -> { [Rt.list_codec(B.lease_codec), many.(lease)] }
    ]
    2000.times do |i|
      codec, value = cases[i % cases.size].()
      text = codec.encode(value)
      back = codec.decode(text)
      assert_equal value, back, text
      assert_equal text, codec.encode(back)
    end
  end

  def test_maps_and_sets_encode_the_same_whatever_their_insertion_order
    m = Rt.map_codec(Rt.string_codec, Rt.nat_codec)
    a = { "x" => 1, "𝄞" => 2, "\ue000" => 3 }
    b = { "\ue000" => 3, "x" => 1, "𝄞" => 2 }
    assert_equal m.encode(a), m.encode(b)
    assert_equal "[[\"x\",\"1\"],[\"\ue000\",\"3\"],[\"𝄞\",\"2\"]]", m.encode(a)
    assert_equal '["1","10","9"]', Rt.set_codec(Rt.nat_codec).encode(Rt.set_of_list([10, 9, 1]))
  end

  def test_structures_with_map_fields_round_trip
    # Raft nodes hold `nextIndex`/`matchIndex : HashMap Nat Nat`
    cl = R.simulate(RAFT_CFGS[1], 99, 400)
    text = R.cluster_codec.encode(cl)
    assert_includes text, '"nextIndex":[['
    assert_equal cl, R.cluster_codec.decode(text)
    dup = R.node_codec.encode(R.node_init(1, [0, 2])).sub('"nextIndex":[]', '"nextIndex":[["0","1"],["0","2"]]')
    e = assert_raises(Rt::DecodeError) { R.node_codec.decode(dup) }
    assert_equal "$.nextIndex: duplicate key in a map", e.message
  end

  def test_encode_and_decode_values_and_text
    item = C::LineItem.new("a", 1, 2)
    assert_equal({ "sku" => "a", "unitCents" => "1", "qty" => "2" }, C.line_item_codec.encode_value(item))
    assert_equal '{"sku":"a","unitCents":"1","qty":"2"}', C.line_item_codec.encode(item)
    assert_equal item, C.line_item_codec.decode_value({ "sku" => "a", "unitCents" => "1", "qty" => "2", "extra" => 1 })
    assert_equal '"gold"', C.tier_codec.encode(:gold)
    # an enum's symbols are snake_case, its JSON the constructor names
    e = Rt.enum_codec("E", { "electionTimeout" => :election_timeout })
    assert_equal :election_timeout, e.decode('"electionTimeout"')
    assert_equal '"electionTimeout"', e.encode(:election_timeout)
    # a field named `tag` is `tag_` (the discriminant is `tag`)
    labeled = G.mk_item("t")
    assert G.labeled_codec.encode(labeled).start_with?('{"tag":"item","tag_":"t",'), G.labeled_codec.encode(labeled)
    assert_equal labeled, G.labeled_codec.decode(G.labeled_codec.encode(labeled))
    # decoded values are frozen, like the generated code's own
    assert_predicate Rt.list_codec(C.line_item_codec).decode('[{"sku":"a","unitCents":"1","qty":"2"}]'), :frozen?
  end

  N53 = "expected a Nat53 (a whole number from 0 to 2^53 - 1)"

  def test_nat53_and_int53_are_json_numbers
    lease = B::Lease.new(-((2**53) - 1), (2**53) - 1)
    assert_equal '{"leaseFrom":-9007199254740991,"leaseMs":9007199254740991}', B.lease_codec.encode(lease)
    assert_equal lease, B.lease_codec.decode(B.lease_codec.encode(lease))
    # a whole number written with an exponent or a fraction of zero is that number
    assert_equal 1000, Rt.n53_codec.decode("1e3")
    assert_equal(-2, Rt.i53_codec.decode("-2.0"))
    [
      # numbers are named as JavaScript writes them
      ["1e21", "$: #{N53}, got the number 1e+21"],
      ["0.0000001", "$: #{N53}, got the number 1e-7"],
      ["-1", "$: #{N53}, got the number -1"],
      ["9007199254740992", "$: #{N53}, got the number 9007199254740992"],
      ["123456789012345678901234567890", "$: #{N53}, got the number 1.2345678901234568e+29"],
      ["true", "$: #{N53}, got the boolean true"],
      ['"1"', "$: #{N53}, got the string \"1\""]
    ].each do |text, message|
      e = assert_raises(Rt::DecodeError, text) { Rt.n53_codec.decode(text) }
      assert_equal message, e.message, text
    end
    e = assert_raises(Rt::DecodeError) { B.lease_codec.decode('{"leaseFrom":1.5,"leaseMs":0}') }
    assert_equal "$.leaseFrom: expected an Int53 (a whole number of magnitude below 2^53), got the number 1.5", e.message
  end

  def test_decoders_reject_malformed_input_with_the_json_path
    shape = 'a constructor of Shape ("circle", "rect", "empty")'
    nat = "expected a Nat as a string of decimal digits"
    [
      [C.line_item_codec, { "sku" => "a", "unitCents" => 1, "qty" => "2" }, "$.unitCents: #{nat}, got the number 1"],
      [C.line_item_codec, { "sku" => "a", "qty" => "2" }, '$: missing field "unitCents"'],
      [C.line_item_codec, [], "$: expected a LineItem (an object), got an array"],
      [Rt.list_codec(C.line_item_codec), [{ "sku" => "a", "unitCents" => "1", "qty" => "-2" }],
       "$[0].qty: #{nat}, got the string \"-2\""],
      [Rt.nat_codec, "007", "$: #{nat}, got the string \"007\""],
      [Rt.int_codec, "-0", '$: expected an Int as a string of decimal digits, got the string "-0"'],
      [Rt.uint_codec(8), "256", "$: 256 is out of range for UInt8"],
      [X.shape_codec, { "tag" => "square" }, "$.tag: expected #{shape}, got the string \"square\""],
      [X.shape_codec, { "tag" => "rect", "w" => "1" }, '$: missing field "h"'],
      [X.shape_codec, {}, "$.tag: expected #{shape}, got nothing"],
      [C.tier_codec, "platinum", '$: expected a constructor of Tier ("basic", "silver", "gold"), got the string "platinum"'],
      [Rt.char_codec, "ab", '$: expected a Char (a string of one code point), got the string "ab"'],
      [Rt.string_codec, "x\xED\xB0\x80".dup.force_encoding(Encoding::UTF_8), "$: a string with a lone surrogate is not a Lean String"],
      [Rt.prod_codec(Rt.nat_codec, Rt.nat_codec), ["1"], "$: expected a pair (an array of 2 elements), got an array"],
      [Rt.set_codec(Rt.nat_codec), %w[1 1], "$: duplicate element in a set"],
      [Rt.map_codec(Rt.nat_codec, Rt.bool_codec), [["1", true], ["2"]], "$[1]: expected a [key, value] pair, got an array"],
      [Rt.except_codec(Rt.string_codec, Rt.nat_codec), { "okay" => "1" },
       '$: expected an object {"ok": ...} or {"error": ...}, got an object'],
      [P.packet_codec,
       { "src" => "0", "dst" => "1",
         "msg" => { "tag" => "promise", "b" => { "round" => "1", "node" => "x" }, "accepted" => nil } },
       "$.msg.b.node: #{nat}, got the string \"x\""],
      # beyond the TypeScript list: keys that are not identifiers, long strings
      [Rt.map_codec(Rt.string_codec, Rt.nat_codec), [["a", true]], "$[0][1]: #{nat}, got the boolean true"],
      [Rt.list_codec(Rt.bool_codec), [true, nil], "$[1]: expected a boolean, got null"],
      # a description is cut at 40 UTF-16 units (here inside a surrogate pair)
      [Rt.nat_codec, "x" * 50, "$: #{nat}, got the string \"#{'x' * 40}…\""],
      [Rt.nat_codec, "#{'x' * 39}𝄞", "$: #{nat}, got the string \"#{'x' * 39}\\ud834…\""]
    ].each do |codec, j, message|
      e = assert_raises(Rt::DecodeError, j.inspect) { codec.decode_value(j) }
      assert_equal message, e.message, j.inspect
    end
    # JSON text with a lone surrogate escape, low or high: rejected before
    # parsing (at `$`; TS names the field)
    e = assert_raises(Rt::DecodeError) { Rt.list_codec(Rt.string_codec).decode('["x\uDC00"]') }
    assert_equal "$: a string with a lone surrogate is not a Lean String", e.message
    e = assert_raises(Rt::DecodeError) { Rt.string_codec.decode('"x\uD800"') }
    assert_equal "$: a string with a lone surrogate is not a Lean String", e.message
    e = assert_raises(Rt::DecodeError) { Rt.unit_codec.decode("nul") }
    assert e.message.start_with?("$: not JSON: "), e.message
    e = assert_raises(Rt::DecodeError) { Rt.decode_field({ "a b" => 1 }, "$", "a b", Rt.nat_codec) }
    assert_equal "$[\"a b\"]: #{nat}, got the number 1", e.message
  end

  # A Tree chain of n + 1 nodes: 2n + 2 nested arrays and objects.
  def deep_tree(n) = ('{"tag":"node","label":"","children":[' * (n + 1)) + ("]}" * (n + 1))

  # Deep values decode (the decoder moves to a fresh stack every
  # Rt::STACK_LEVELS levels) up to Rt::MAX_NESTING; deeper JSON, or JSON of
  # the wrong shape however deep, is a DecodeError, never a stack overflow
  def test_deeply_nested_json_is_a_decode_error_not_a_stack_overflow
    [10_001, 100_000].each do |n|
      [[Rt.list_codec(Rt.nat_codec), ("[" * n) + ("]" * n)],
       [Rt.unit_codec, ('{"a":' * n) + "null" + ("}" * n)]].each do |codec, text|
        assert_raises(Rt::DecodeError) { codec.decode(text) }
      end
    end
    assert_raises(Rt::DecodeError) { Fixtures::Trees.tree_codec.decode(deep_tree(Rt::MAX_NESTING / 2)) }
    text = deep_tree(10_001)
    assert_equal text, Fixtures::Trees.tree_codec.encode(Fixtures::Trees.tree_codec.decode(text))
  end

  def test_decode_errors_carry_path_and_reason
    e = assert_raises(Rt::DecodeError) { K.money_codec.decode("{}") }
    assert_kind_of StandardError, e
    assert_equal ["$", 'missing field "cents"'], [e.path, e.reason]
  end
end
