// JSON codecs (docs/design.md §3.5; port of tests/ts/codec.test.ts) against
// Lean's own encoding: every case of tests/vectors/codecs.json (from
// tests/vectors/Codecs.lean, written by Leanto.EncodeJson) is computed again
// here from its kind and args; the generated codec must decode Lean's JSON to
// that value, and encode the value to Lean's JSON text exactly. Then round
// trips over random values, and decoders' errors on malformed input.
package tests

import (
	"errors"
	"fmt"
	"strconv"
	"strings"
	"testing"

	"leanto.gen/examples/cart"
	"leanto.gen/examples/orset"
	"leanto.gen/examples/paxos"
	"leanto.gen/examples/raft"
	"leanto.gen/examples/semver"
	"leanto.gen/fixtures/bounded"
	"leanto.gen/fixtures/classes"
	"leanto.gen/fixtures/genericoption"
	"leanto.gen/fixtures/jsonnames"
	"leanto.gen/fixtures/lib"
	"leanto.gen/fixtures/nestedoption"
	"leanto.gen/fixtures/regress"
	"leanto.gen/fixtures/semantics"
	"leanto.gen/fixtures/spike"
	"leanto.gen/fixtures/trees"
	"leanto.gen/lean"
	"leanto.gen/rt"
)

// check is the check of one vector: decode Lean's text to the expected
// value, encode that value to Lean's text, and re-encode the decoded value.
type check func(t *testing.T, json, label string)

func c[T any](codec rt.Codec[T], value T) check {
	return func(t *testing.T, json, label string) {
		t.Helper()
		back, err := codec.Decode(json)
		if err != nil {
			t.Fatalf("%s: decode failed: %v", label, err)
		}
		eq(t, back, value, label+": decode(Lean's JSON)")
		eq(t, codec.Encode(value), json, label+": encode")
		eq(t, codec.Encode(back), json, label+": encode ∘ decode")
	}
}

func atoi(s string) int {
	k, err := strconv.Atoi(s)
	if err != nil {
		panic(err)
	}
	return k
}

func paxosCfg(i int) paxos.Config {
	cs := [][3]uint64{{3, 0, 2}, {5, 10, 5}, {7, 30, 10}}
	return paxos.Config{Size: n(cs[i][0]), DropPct: n(cs[i][1]), TimeoutPct: n(cs[i][2])}
}

func raftCfg(i int) raft.Config {
	if i == 0 {
		return raft.Config{Size: n(3), TimeoutPct: n(3), HeartbeatPct: n(10), ClientPct: n(8),
			CrashPct: n(0), PartitionPct: n(0), DropPct: n(0), DupPct: n(0)}
	}
	return raft.Config{Size: n(5), TimeoutPct: n(3), HeartbeatPct: n(8), ClientPct: n(5),
		CrashPct: n(1), PartitionPct: n(1), DropPct: n(10), DupPct: n(5)}
}

var orsetOps = []orset.Op{
	orset.OpAdd{Replica: n(0), Elem: "a"}, orset.OpAdd{Replica: n(1), Elem: "b"}, orset.OpAdd{Replica: n(0), Elem: "𝄞"},
	orset.OpRemove{Replica: n(0), Elem: "a"}, orset.OpMerge{Dst: n(1), Src: n(0)}, orset.OpAdd{Replica: n(2), Elem: "é"},
	orset.OpMerge{Dst: n(2), Src: n(1)}, orset.OpRemove{Replica: n(2), Elem: "b"}, orset.OpAdd{Replica: n(1), Elem: "a"},
	orset.OpMerge{Dst: n(0), Src: n(2)},
}

func wide() regress.Wide { return regress.Wide{A: n(1), B: n(2), C: n(3)} }

func setOf[K comparable](ks []K) rt.HashMap[K, rt.Unit] {
	m := map[K]rt.Unit{}
	for _, k := range ks {
		m[k] = rt.Unit{}
	}
	return rt.MapOf(m)
}

// kase is the check of a vector, from its kind and args.
func kase(kind string, args []string) check {
	paxosStep := rt.ProdCodec(paxos.NodeCodec(), rt.ListCodec(paxos.PacketCodec()))
	raftStep := rt.ProdCodec(raft.NodeCodec(), rt.ListCodec(raft.PacketCodec()))
	switch kind {
	case "paxos.simulate":
		return c(paxos.ClusterCodec(), paxos.Simulate(paxosCfg(atoi(args[0])), u64Of(args[1]), natOf(args[2])))
	case "raft.simulate":
		return c(raft.ClusterCodec(), raft.Simulate(raftCfg(atoi(args[0])), u64Of(args[1]), natOf(args[2])))
	case "paxos.step.propose":
		return c(paxosStep, paxos.Step(paxos.NodeInit(n(1), nats(0, 2)), paxos.EventPropose{V: "v\"1\""}))
	case "paxos.step.timeout":
		return c(paxosStep, paxos.Step(paxos.NodeInit(n(1), nats(0, 2)), paxos.EventTimeout{}))
	case "raft.step.timeout":
		return c(raftStep, raft.Step(raft.NodeInit(n(1), nats(0, 2)), raft.EventElectionTimeout{}))
	case "raft.step.request":
		return c(raftStep, raft.Step(raft.NodeInit(n(1), nats(0, 2)), raft.EventClientRequest{Cmd: "set x"}))
	case "orset.run":
		return c(rt.ListCodec(orset.ReplicaCodec()), orset.Run(n(3), orsetOps[:atoi(args[0])]))
	case "semver.parse":
		return c(rt.OptionCodec(semver.VersionCodec()), semver.VersionParse(args[0]))
	case "cart.items":
		return c(rt.ListCodec(cart.LineItemCodec()), []cart.LineItem{
			{Sku: "a-1", UnitCents: n(250), Qty: n(3)}, {Sku: "", UnitCents: n(0), Qty: natOf("18446744073709551616")}})
	case "cart.tiers":
		return c(rt.ListCodec(cart.TierCodec()), []cart.Tier{cart.TierBasic, cart.TierSilver, cart.TierGold})
	case "spike.pair":
		return c(spike.PairCodec(rt.StringCodec()), spike.Swap(spike.Pair[string]{Fst: "x", Snd: "y"}))
	case "spike.pairNat":
		return c(spike.PairCodec(rt.NatCodec()), spike.Swap(spike.Pair[rt.Nat]{Fst: n(1), Snd: n(2)}))
	case "spike.shapes":
		return c(rt.ListCodec(spike.ShapeCodec()), []spike.Shape{
			spike.ShapeCircle{R: n(2)}, spike.ShapeRect{W: n(3), H: n(4)}, spike.ShapeEmpty{}})
	case "spike.posnat":
		return c(spike.PosNatCodec(), spike.PosNatOne())
	case "regress.odd":
		return c(rt.ListCodec(regress.OddCodec()), regress.OddSample())
	case "regress.labeled":
		return c(rt.ListCodec(regress.LabeledCodec()), []regress.Labeled{regress.MkItem("t"), regress.LabeledBlank{}})
	case "regress.wide":
		return c(rt.ProdCodec(regress.NarrowCodec(), regress.WideCodec()), pair(regress.NarrowFn(regress.BumpA(wide())), regress.BumpA(wide())))
	case "regress.pt":
		return c(rt.ListCodec(regress.PtCodec()), []regress.Pt{
			{X: n(0), Y: z(-5)}, {X: n(7), Y: rt.IntFromString("123456789012345678901234567890")}})
	case "regress.widths":
		return c(rt.ProdCodec(rt.Uint8Codec(), rt.Uint64Codec()), regress.Widths(4294967295))
	case "regress.meters":
		return c(rt.ListCodec(regress.MeterCodec()), regress.Meters(natOf(args[0])))
	case "semantics.pt":
		return c(semantics.PtCodec(), semantics.Pt{X: z(-1), Y: n(1)})
	case "semantics.enums":
		return c(rt.ProdCodec(semantics.SuitCodec(), rt.ListCodec(semantics.ColorCodec())),
			pair(semantics.SuitSpades, []semantics.Color{semantics.ColorRed, semantics.ColorBlue}))
	case "lib.split":
		return c(rt.ProdCodec(rt.ListCodec(lib.OrderCodec()), rt.ListCodec(lib.OrderCodec())),
			lib.Split([]lib.Order{{ID: "o1", Cents: n(5), Paid: true}, {ID: "o\n2", Cents: n(0), Paid: false}}))
	case "classes.money":
		return c(rt.ListCodec(classes.MoneyCodec()), []classes.Money{{Cents: n(0)}, {Cents: n(12345)}})
	case "classes.order":
		return c(rt.ListCodec(lean.OrderingCodec()),
			[]lean.Ordering{classes.Order(n(1), n(2)), classes.Order(n(2), n(2)), classes.Order(n(3), n(2))})
	case "builtin.strings":
		return c(rt.ListCodec(rt.StringCodec()),
			[]string{"", "\"quoted\" \\ back", "tab\tnl\ncr\rff\fbs\bnul\x00us\x1f del\x7f", "é 𝄞   "})
	case "builtin.chars":
		return c(rt.ListCodec(rt.CharCodec()), []rune{'a', '"', 0, 'é', '𝄞', 0xFFFF})
	case "builtin.except":
		return c(rt.ListCodec(rt.ExceptCodec(rt.StringCodec(), rt.NatCodec())),
			[]rt.Except[string, rt.Nat]{rt.Ok[string](n(3)), rt.Err[rt.Nat]("bad")})
	case "builtin.optionUnit":
		return c(rt.ListCodec(rt.OptionCodec(rt.UnitCodec())), []rt.Option[rt.Unit]{rt.None[rt.Unit](), rt.Some(rt.Unit{})})
	case "builtin.options":
		return c(rt.ListCodec(rt.OptionCodec(rt.NatCodec())), []rt.Option[rt.Nat]{rt.None[rt.Nat](), rt.Some(n(0))})
	case "builtin.uints":
		return c(rt.ProdCodec(rt.Uint8Codec(), rt.ProdCodec(rt.Uint16Codec(), rt.ProdCodec(rt.Uint32Codec(), rt.Uint64Codec()))),
			pair(uint8(255), pair(uint16(65535), pair(uint32(4294967295), uint64(18446744073709551615)))))
	case "builtin.ints":
		return c(rt.ListCodec(rt.IntCodec()), []rt.Int{z(0), z(-1), z(1), rt.IntFromString("-18446744073709551617")})
	case "builtin.bigNats":
		k := natOf(args[0])
		return c(rt.ListCodec(rt.NatCodec()), []rt.Nat{n(7).Pow(k), n(10).Pow(k).Add(n(1))})
	case "builtin.bigInts":
		k := natOf(args[0])
		return c(rt.ListCodec(rt.IntCodec()), []rt.Int{n(7).Pow(k).ToInt().Neg(), n(10).Pow(k).Add(n(1)).ToInt().Neg()})
	case "builtin.map":
		return c(rt.MapCodec(rt.ProdCodec(rt.StringCodec(), rt.NatCodec()), rt.BoolCodec()), rt.MapOf(map[rt.Pair[string, rt.Nat]]bool{
			pair("b", n(2)): true, pair("a", n(10)): false, pair("a", n(9)): true}))
	case "builtin.set":
		return c(rt.SetCodec(rt.StringCodec()), setOf([]string{"z", "é", "𝄞", "", "a"}))
	case "builtin.treeMap":
		return c(rt.TreeMapCodec(rt.StringCodec(), rt.NatCodec()), rt.TreeOfEntries([]rt.Pair[string, rt.Nat]{
			pair("z", n(1)), pair("", n(2)), pair("é", n(3)), pair("😀", n(4)), pair("a", n(5)), pair("a", n(6))}))
	case "builtin.treeSet":
		return c(rt.TreeSetCodec(rt.IntCodec()), rt.TreeSetOf([]rt.Int{z(3), z(-1), z(2), z(3)}))
	case "builtin.unit":
		return c(rt.UnitCodec(), rt.Unit{})
	case "builtin.nestedOptions":
		return c(rt.ListCodec(rt.OptionCodec(rt.OptionCodec(rt.NatCodec()))), []rt.Option[rt.Option[rt.Nat]]{
			rt.None[rt.Option[rt.Nat]](), rt.Some(rt.None[rt.Nat]()), rt.Some(rt.Some(n(0)))})
	case "builtin.optionMap":
		return c(rt.MapCodec(rt.StringCodec(), rt.OptionCodec(rt.NatCodec())), rt.MapOf(map[string]rt.Option[rt.Nat]{
			"a": rt.None[rt.Nat](), "b": rt.Some(n(2))}))
	case "nested.slots":
		return c(nestedoption.SlotsCodec(), nestedoption.MkSlots(nestedoption.ParseNested(args[0]), args[1] == "t"))
	case "generic.holder":
		return c(genericoption.HolderAtOptionTCodec(rt.NatCodec()), genericoption.MkHolder(genericoption.ParseOpts(args[0])))
	case "generic.holderOpts":
		return c(genericoption.HolderAtOptionTCodec(rt.NatCodec()), genericoption.HolderOfOpts(genericoption.ParseOpts(args[0])))
	// JSON keys and tags are Lean's names, not the generated identifiers
	case "names.rate":
		return c(jsonnames.RateCodec(), jsonnames.MkRate(natOf(args[0])))
	case "names.shapes":
		return c(rt.ListCodec(jsonnames.ShapeCodec()), jsonnames.MkShapes(natOf(args[0])))
	case "names.dir":
		return c(jsonnames.DirCodec(), jsonnames.MkDir(natOf(args[0])))
	case "trees.full":
		return c(trees.TreeCodec(), trees.TreeFull(natOf(args[0]), natOf(args[1]), "n"))
	case "trees.path":
		return c(trees.TreeCodec(), trees.TreePath(natOf(args[0])))
	case "trees.value":
		return c(trees.ValueCodec(), trees.ValueSample(natOf(args[0])))
	case "trees.expr":
		return c(trees.ExprCodec(), trees.ExprChain(natOf(args[0])))
	}
	return nil
}

func TestCodecsAgreeWithLeansEncodingOnEveryVector(t *testing.T) {
	var vs []struct {
		Kind string   `json:"kind"`
		Args []string `json:"args"`
		JSON string   `json:"json"`
	}
	readVectors(t, "codecs.json", &vs)
	seen := map[string]bool{}
	for _, v := range vs {
		chk := kase(v.Kind, v.Args)
		if chk == nil {
			t.Fatalf("no Go case for %s", v.Kind)
		}
		seen[v.Kind] = true
		chk(t, v.JSON, v.Kind+" "+strings.Join(v.Args, " "))
	}
	// the TypeScript test's kinds: every one has vectors
	eq(t, len(seen), 51, "kinds seen")
}

// random is a small seeded generator (the TypeScript and Rust tests').
type random struct{ seed uint64 }

func (r *random) next(k uint64) uint64 {
	r.seed = (r.seed*1103515245 + 12345) % 2147483648
	return r.seed % k
}

var randChars = []string{"a", "Z", "0", "\"", "\\", "\n", "\x00", "é", "𝄞", " ", "", "￿"}

func (r *random) str() string {
	var s strings.Builder
	for k := r.next(5); k > 0; k-- {
		s.WriteString(randChars[r.next(12)])
	}
	return s.String()
}

func (r *random) big() rt.Nat {
	switch r.next(6) {
	case 0:
		return n(0)
	case 1:
		return n(1)
	case 2:
		return natOf("18446744073709551615")
	case 3:
		return natOf("18446744073709551616")
	case 4:
		return natOf("1000000000000000000000000000000")
	}
	return n(r.next(1000))
}

func list[T any](r *random, f func() T) []T {
	out := []T{}
	for k := r.next(4); k > 0; k-- {
		out = append(out, f())
	}
	return out
}

func roundTrip[T any](t *testing.T, codec rt.Codec[T], value T) {
	t.Helper()
	text := codec.Encode(value)
	back, err := codec.Decode(text)
	if err != nil {
		t.Fatalf("%s: %v", text, err)
	}
	eq(t, back, value, text)
	eq(t, codec.Encode(back), text)
}

func TestRandomValuesRoundTripAndEncodeDeterministically(t *testing.T) {
	r := &random{seed: 12345}
	ballot := func() paxos.Ballot { return paxos.Ballot{Round: r.big(), Node: r.big()} }
	for i := range 2000 {
		switch i % 7 {
		case 0:
			roundTrip(t, rt.ListCodec(paxos.PacketCodec()), list(r, func() paxos.Packet {
				var msg paxos.Msg
				switch r.next(4) {
				case 0:
					msg = paxos.MsgPrepare{B: ballot()}
				case 1:
					b := ballot()
					accepted := rt.None[rt.Pair[paxos.Ballot, string]]()
					if r.next(2) != 1 {
						accepted = rt.Some(pair(ballot(), r.str()))
					}
					msg = paxos.MsgPromise{B: b, Accepted: accepted}
				case 2:
					msg = paxos.MsgNack{B: ballot(), Promised: ballot()}
				default:
					msg = paxos.MsgDecided{V: r.str()}
				}
				return paxos.Packet{Src: r.big(), Dst: r.big(), Msg: msg}
			}))
		case 1:
			roundTrip(t, rt.ListCodec(cart.LineItemCodec()), list(r, func() cart.LineItem {
				return cart.LineItem{Sku: r.str(), UnitCents: r.big(), Qty: r.big()}
			}))
		case 2:
			roundTrip(t, rt.ListCodec(regress.PtCodec()), list(r, func() regress.Pt {
				x := r.big()
				y := rt.IntFromString(r.big().String())
				if r.next(2) == 1 {
					y = y.Neg()
				}
				return regress.Pt{X: x, Y: y}
			}))
		case 3:
			fst := rt.Some('𝄞')
			if r.next(2) == 1 {
				fst = rt.None[rune]()
			}
			snd := rt.Some(rune(0))
			if r.next(2) == 1 {
				snd = rt.Some('"')
			}
			roundTrip(t, spike.PairCodec(rt.OptionCodec(rt.CharCodec())), spike.Pair[rt.Option[rune]]{Fst: fst, Snd: snd})
		case 4:
			tags := list(r, func() rt.Pair[string, orset.Tag] {
				return pair(r.str(), orset.Tag{Replica: r.big(), Counter: r.big()})
			})
			roundTrip(t, orset.StateCodec(), orset.State{Adds: setOf(tags), Removed: setOf(tags[:min(1, len(tags))])})
		case 5:
			kvs := list(r, func() rt.Pair[string, []rt.Int] {
				return pair(r.str(), list(r, func() rt.Int { return rt.IntFromString(r.big().String()).Neg() }))
			})
			roundTrip(t, rt.MapCodec(rt.StringCodec(), rt.ListCodec(rt.IntCodec())), rt.MapOfList(kvs))
		default:
			roundTrip(t, rt.ListCodec(bounded.LeaseCodec()), list(r, func() bounded.Lease {
				b := []uint64{0, 1, 1000, rt.Max53 - 1, rt.Max53}[r.next(5)]
				from := int64(b)
				if r.next(2) == 1 {
					from = -from
				}
				return bounded.Lease{LeaseFrom: from, LeaseMs: b}
			}))
		}
	}
}

func decodeErr[T any](codec rt.Codec[T], json string) string {
	_, err := codec.Decode(json)
	if err == nil {
		return "no error for " + json
	}
	var de *rt.DecodeError
	if !errors.As(err, &de) {
		return "not a *rt.DecodeError: " + err.Error()
	}
	return err.Error()
}

func TestNat53AndInt53AreJSONNumbers(t *testing.T) {
	l := bounded.Lease{LeaseFrom: -rt.Max53, LeaseMs: rt.Max53}
	codec := bounded.LeaseCodec()
	eq(t, codec.Encode(l), `{"leaseFrom":-9007199254740991,"leaseMs":9007199254740991}`)
	back, err := codec.Decode(codec.Encode(l))
	eq(t, back, l)
	eq(t, err, nil)
	// a whole number written with an exponent or a fraction of zero is that number
	k, _ := rt.N53Codec().Decode("1e3")
	eq(t, k, 1000)
	m, _ := rt.I53Codec().Decode("-2.0")
	eq(t, m, -2)
	nat53 := "$: expected a Nat53 (a whole number from 0 to 2^53 - 1), got "
	// numbers are named as JavaScript writes them
	for _, b := range [][2]string{
		{"1e21", "the number 1e+21"},
		{"0.0000001", "the number 1e-7"},
		{"-1", "the number -1"},
		{"9007199254740992", "the number 9007199254740992"},
		{"15e299", "the number 1.5e+300"},
		{"1.23e-4", "the number 0.000123"},
		{"1e400", "the number Infinity"},
		{`"1"`, `the string "1"`},
	} {
		eq(t, decodeErr(rt.N53Codec(), b[0]), nat53+b[1])
	}
	eq(t, decodeErr(codec, `{"leaseFrom":1.5,"leaseMs":0}`),
		"$.leaseFrom: expected an Int53 (a whole number of magnitude below 2^53), got the number 1.5")
}

func TestStructuresWithMapFieldsRoundTrip(t *testing.T) {
	// Raft nodes hold nextIndex/matchIndex : HashMap Nat Nat
	cl := raft.Simulate(raftCfg(1), 99, n(400))
	codec := raft.ClusterCodec()
	text := codec.Encode(cl)
	if !strings.Contains(text, `"nextIndex":[[`) {
		t.Errorf("no map in %s", text)
	}
	back, err := codec.Decode(text)
	eq(t, err, nil)
	eq(t, back, cl)
	// a duplicate key in a map field is rejected at the field's path
	node := raft.NodeCodec().Encode(raft.NodeInit(n(1), nats(0, 2)))
	dup := strings.Replace(node, `"nextIndex":[]`, `"nextIndex":[["0","1"],["0","2"]]`, 1)
	eq(t, decodeErr(raft.NodeCodec(), dup), "$.nextIndex: duplicate key in a map")
}

func TestMapsAndSetsEncodeTheSameWhateverTheirInsertionOrder(t *testing.T) {
	m := rt.MapCodec(rt.StringCodec(), rt.NatCodec())
	a := rt.MapOfList([]rt.Pair[string, rt.Nat]{pair("x", n(1)), pair("𝄞", n(2)), pair("", n(3))})
	b := rt.MapOfList([]rt.Pair[string, rt.Nat]{pair("", n(3)), pair("x", n(1)), pair("𝄞", n(2))})
	eq(t, m.Encode(a), m.Encode(b))
	// code point order: U+E000 before U+1D11E
	eq(t, m.Encode(a), "[[\"x\",\"1\"],[\"\",\"3\"],[\"𝄞\",\"2\"]]")
}

func TestCodecsOfTypesWithoutParameters(t *testing.T) {
	item := cart.LineItem{Sku: "a", UnitCents: n(1), Qty: n(2)}
	eq(t, cart.LineItemCodec().Encode(item), `{"sku":"a","unitCents":"1","qty":"2"}`)
	back, err := cart.LineItemCodec().Decode(`{"sku":"a","unitCents":"1","qty":"2","extra":1}`)
	eq(t, err, nil)
	eq(t, back, item)
	eq(t, cart.TierCodec().Encode(cart.TierGold), `"gold"`)
	// a field named tag is tag_ (the discriminant is tag)
	text := regress.LabeledCodec().Encode(regress.MkItem("t"))
	if !strings.HasPrefix(text, `{"tag":"item","tag_":"t",`) {
		t.Errorf("Labeled: %s", text)
	}
	l, _ := regress.LabeledCodec().Decode(text)
	eq(t, l, regress.MkItem("t"))
}

func TestDecodersRejectMalformedInputWithTheJSONPath(t *testing.T) {
	bad := [][2]string{
		{decodeErr(cart.LineItemCodec(), `{"sku":"a","unitCents":1,"qty":"2"}`), "$.unitCents: expected a Nat as a string of decimal digits, got the number 1"},
		{decodeErr(cart.LineItemCodec(), `{"sku":"a","qty":"2"}`), `$: missing field "unitCents"`},
		{decodeErr(cart.LineItemCodec(), "[]"), "$: expected a LineItem (an object), got an array"},
		{decodeErr(rt.ListCodec(cart.LineItemCodec()), `[{"sku":"a","unitCents":"1","qty":"-2"}]`), `$[0].qty: expected a Nat as a string of decimal digits, got the string "-2"`},
		{decodeErr(rt.NatCodec(), `"007"`), `$: expected a Nat as a string of decimal digits, got the string "007"`},
		{decodeErr(rt.IntCodec(), `"-0"`), `$: expected an Int as a string of decimal digits, got the string "-0"`},
		{decodeErr(rt.Uint8Codec(), `"256"`), "$: 256 is out of range for UInt8"},
		{decodeErr(spike.ShapeCodec(), `{"tag":"square"}`), `$.tag: expected a constructor of Shape ("circle", "rect", "empty"), got the string "square"`},
		{decodeErr(spike.ShapeCodec(), `{"tag":"rect","w":"1"}`), `$: missing field "h"`},
		{decodeErr(cart.TierCodec(), `"platinum"`), `$: expected a constructor of Tier ("basic", "silver", "gold"), got the string "platinum"`},
		{decodeErr(rt.CharCodec(), `"ab"`), `$: expected a Char (a string of one code point), got the string "ab"`},
		{decodeErr(rt.CharCodec(), `"\uD800"`), `$: expected a Char (a string of one code point), got the string "\ud800"`},
		{decodeErr(rt.StringCodec(), `"x\uDC00"`), "$: a string with a lone surrogate is not a Lean String"},
		{decodeErr(rt.ProdCodec(rt.NatCodec(), rt.NatCodec()), `["1"]`), "$: expected a pair (an array of 2 elements), got an array"},
		{decodeErr(rt.SetCodec(rt.NatCodec()), `["1","1"]`), "$: duplicate element in a set"},
		{decodeErr(rt.MapCodec(rt.NatCodec(), rt.BoolCodec()), `[["1",true],["2"]]`), "$[1]: expected a [key, value] pair, got an array"},
		{decodeErr(rt.ExceptCodec(rt.StringCodec(), rt.NatCodec()), `{"okay":"1"}`), `$: expected an object {"ok": ...} or {"error": ...}, got an object`},
		{decodeErr(rt.OptionCodec(rt.UnitCodec()), "{}"), `$: missing field "some"`},
		{decodeErr(paxos.PacketCodec(), `{"src":"0","dst":"1","msg":{"tag":"promise","b":{"round":"1","node":"x"},"accepted":null}}`), `$.msg.b.node: expected a Nat as a string of decimal digits, got the string "x"`},
		// beyond the TypeScript list: keys that are not identifiers, a missing tag, bad JSON
		{decodeErr(rt.MapCodec(rt.StringCodec(), rt.NatCodec()), `[["a",true]]`), "$[0][1]: expected a Nat as a string of decimal digits, got the boolean true"},
		{decodeErr(rt.ListCodec(classes.MoneyCodec()), `[{"cents":"1"},{"cents":null}]`), "$[1].cents: expected a Nat as a string of decimal digits, got null"},
		{decodeErr(spike.ShapeCodec(), "{}"), `$.tag: expected a constructor of Shape ("circle", "rect", "empty"), got nothing`},
		// text that is not UTF-8: a surrogate in UTF-8's form (a Go string of a lone
		// surrogate) is rejected as an escaped one is; other bytes are not JSON
		{decodeErr(rt.StringCodec(), "\"a\xed\xa0\x80b\""), "$: a string with a lone surrogate is not a Lean String"},
		{decodeErr(rt.ListCodec(rt.StringCodec()), "[\"é😀\",\"\xed\xb0\x80\"]"), "$[1]: a string with a lone surrogate is not a Lean String"},
		{decodeErr(rt.StringCodec(), "\"aé\xffb\""), "$: not JSON: invalid UTF-8 at byte 4"},
		{decodeErr(rt.UnitCodec(), "nul"), "$: not JSON: unexpected character at byte 0"},
		{decodeErr(rt.ListCodec(rt.StringCodec()), `["é",]`), "$: not JSON: unexpected character at byte 6"},
		{decodeErr(rt.UnitCodec(), "null x"), "$: not JSON: trailing input at byte 5"},
		// a string's description is cut at 40 UTF-16 units
		{decodeErr(rt.NatCodec(), `"`+strings.Repeat("x", 50)+`"`), `$: expected a Nat as a string of decimal digits, got the string "` + strings.Repeat("x", 40) + `…"`},
	}
	for _, b := range bad {
		eq(t, b[0], b[1])
	}
	eq(t, rt.KeyPath("$", "a b"), `$["a b"]`)
}

func TestLongNumbersAndStringsDecode(t *testing.T) {
	// 200,000 digits: SetString is quadratic
	nines := strings.Repeat("9", 200_000)
	v, err := rt.NatCodec().Decode(`"` + nines + `"`)
	if err != nil || v.String() != nines {
		t.Fatal("200,000 nines", err)
	}
	w, err := rt.IntCodec().Decode(`"-1` + strings.Repeat("0", 200_000) + `"`)
	if err != nil || w.String() != "-1"+strings.Repeat("0", 200_000) {
		t.Fatal("-10^200000", err)
	}
}

// Nesting beyond rt.MaxJSONDepth is a DecodeError, not a fatal stack
// overflow (audit/go G2); deep valid values decode, and the path of an
// error deep inside one is rendered only then (G3).
func TestDeepNesting(t *testing.T) {
	d := rt.MaxJSONDepth + 1
	eq(t, decodeErr(rt.ListCodec(rt.NatCodec()), strings.Repeat("[", d)+strings.Repeat("]", d)),
		"$: not JSON: nesting deeper than "+strconv.Itoa(rt.MaxJSONDepth)+" at byte "+strconv.Itoa(rt.MaxJSONDepth))
	node := `{"tag":"node","label":"a","children":[`
	deep := func(n int, leaf string) string {
		return strings.Repeat(node, n) + leaf + strings.Repeat("]}", n)
	}
	n := rt.MaxJSONDepth/2 - 1
	if _, err := trees.TreeCodec().Decode(deep(n, `{"tag":"node","label":"b","children":[]}`)); err != nil {
		t.Fatal(err)
	}
	eq(t, decodeErr(trees.TreeCodec(), deep(3, `{"tag":"node","label":1,"children":[]}`)),
		"$"+strings.Repeat(".children[0]", 3)+".label: expected a string, got the number 1")
}

func TestDecodeErrorsCarryPathAndMessage(t *testing.T) {
	_, err := classes.MoneyCodec().Decode("{}")
	var de *rt.DecodeError
	if !errors.As(err, &de) {
		t.Fatalf("not a *rt.DecodeError: %v", err)
	}
	eq(t, de.Path, "$")
	eq(t, de.Message, `missing field "cents"`)
}

// Go values that are no Lean value (a zero value, a conversion) are
// rejected by the encoders, not written as text that is not JSON or that
// no decoder accepts (audit/go G4, G14).
func TestEncodersRejectInvalidValues(t *testing.T) {
	invalid := func(label string, f func() (string, error), want string) {
		t.Helper()
		text, err := f()
		var e *rt.InvalidValueError
		if !errors.As(err, &e) {
			t.Errorf("%s: wrote %q, err %v", label, text, err)
			return
		}
		eq(t, e.Error(), want)
	}
	invalid("nil union", func() (string, error) { return paxos.PacketCodec().TryEncode(paxos.Packet{}) },
		"leanto: <nil> is not a value of the Lean type Msg (a zero value, or a conversion?)")
	// an enum value that is no constructor cannot be written: cart.Tier is a
	// struct with an unexported tag (audit/go G10; gohost_test.go)
	for _, c := range []rune{-1, 0xd800, 0xdfff, 0x110000} {
		invalid("rune", func() (string, error) { return rt.CharCodec().TryEncode(c) },
			fmt.Sprintf("leanto: %d is not a value of the Lean type Char (a Unicode scalar value) (a zero value, or a conversion?)", c))
	}
	invalid("string", func() (string, error) { return rt.StringCodec().TryEncode("a\xffb") },
		`leanto: "a\xffb" is not a value of the Lean type String (valid UTF-8) (a zero value, or a conversion?)`)
	for _, c := range []rune{0, 0xd7ff, 0xe000, 0x10ffff} {
		text, err := rt.CharCodec().TryEncode(c)
		if err != nil {
			t.Fatal(err)
		}
		back, err := rt.CharCodec().Decode(text)
		if err != nil || back != c {
			t.Errorf("%x: %q decodes to %x, %v", c, text, back, err)
		}
	}
}
