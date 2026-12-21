// The generated Go against Lean's answers (tests/fixtures/small/Vectors.lean, tests/fixtures/small/SampleVectors.lean).
// A value's Go type says how its JSON is read and written: numbers are strings, lists are arrays.
package main

import (
	"encoding/json"
	"fmt"
	"os"
	"reflect"
	"sort"
	"strconv"
	"strings"

	"leanto/cart"
	"leanto/consent"
	"leanto/flags"
	"leanto/money"
	"leanto/ops"
	"leanto/orset"
	"leanto/paxos"
	"leanto/raft"
	"leanto/rt"
	"leanto/semver"
	"leanto/validators"
)

func of[T any]() reflect.Type { return reflect.TypeOf((*T)(nil)).Elem() }

// The structs of each union that occurs in an argument.
var unions = map[reflect.Type][]reflect.Type{
	of[consent.Response](): {of[consent.ResponseEvidenceReceived](), of[consent.ResponseExecuteRequested](), of[consent.ResponseTick](),
		of[consent.ResponseLinkVerdict](), of[consent.ResponseActionDone](), of[consent.ResponseNotified]()},
	of[consent.Evidence](): {of[consent.EvidenceUserMessage](), of[consent.EvidenceReaction](), of[consent.EvidenceSignedLink](),
		of[consent.EvidenceSignedLinkChecked](), of[consent.EvidenceModelClaim]()},
}
var enums = map[reflect.Type][]string{
	of[semver.Ordering](): {"lt", "eq", "gt"},
	of[cart.Tier]():       {"basic", "silver", "gold"},
}

func lower(s string) string { return strings.ToLower(s[:1]) + s[1:] }
func isRt(t reflect.Type, name string) bool {
	return t.Kind() == reflect.Pointer && strings.HasPrefix(t.Elem().Name(), name+"[")
}

// in is the JSON value j as a Go value of type t.
func in(t reflect.Type, j any) reflect.Value {
	v := reflect.New(t).Elem()
	if j == nil { // a field that the function does not read is left out
		return v
	}
	text := fmt.Sprint(j)
	if f, ok := j.(float64); ok {
		text = strconv.FormatFloat(f, 'f', -1, 64)
	}
	switch {
	case t == of[rt.Nat]():
		v.Set(reflect.ValueOf(rt.NatFromString(text)))
	case t == of[rt.Int]():
		v.Set(reflect.ValueOf(rt.IntFromString(text)))
	case enums[t] != nil:
		for i, n := range enums[t] {
			if n == text {
				v.SetUint(uint64(i))
			}
		}
	case isRt(t, "Map"):
		var m *rt.Map[string, rt.Nat]
		for _, e := range j.([]any) {
			m = ops.Stock(m, e.([]any)[0].(string), rt.NatFromString(e.([]any)[1].(string)))
		}
		v.Set(reflect.ValueOf(m))
	case isRt(t, "List"):
		xs := j.([]any)
		for i := len(xs) - 1; i >= 0; i-- {
			l := reflect.New(t.Elem())
			l.Elem().Field(0).Set(in(t.Elem().Field(0).Type, xs[i]))
			l.Elem().Field(1).Set(v)
			v = l
		}
	case t.Kind() == reflect.Slice:
		for _, x := range j.([]any) {
			v.Set(reflect.Append(v, in(t.Elem(), x)))
		}
	case t.Kind() == reflect.Interface:
		o := j.(map[string]any)
		for _, c := range unions[t] {
			if strings.HasSuffix(strings.ToLower(c.Name()), strings.ToLower(t.Name()+o["tag"].(string))) {
				v.Set(in(c, o))
				return v
			}
		}
		panic(fmt.Sprint("no constructor for ", o))
	case t.Kind() == reflect.Struct:
		for i := range t.NumField() {
			v.Field(i).Set(in(t.Field(i).Type, j.(map[string]any)[lower(t.Field(i).Name)]))
		}
	case t.Kind() == reflect.String:
		v.SetString(j.(string))
	case t.Kind() == reflect.Bool:
		v.SetBool(j.(bool))
	case v.CanUint():
		n, err := strconv.ParseUint(text, 10, 64)
		if err != nil {
			panic(err)
		}
		v.SetUint(n)
	case v.CanInt():
		n, err := strconv.ParseInt(text, 10, 64)
		if err != nil {
			panic(err)
		}
		v.SetInt(n)
	default:
		panic(t.String())
	}
	return v
}

// out is the JSON value that Lean writes for v.
func out(v reflect.Value) any {
	t := v.Type()
	switch {
	case t == of[rt.Nat]() || t == of[rt.Int]():
		return v.Interface().(fmt.Stringer).String()
	case enums[t] != nil:
		return enums[t][v.Uint()]
	case t == of[rt.Chars]():
		r := []any{}
		for l := v.Interface().(rt.Chars); !l.IsEmpty(); l = l.Tail() {
			r = append(r, fmt.Sprint(l.Head()))
		}
		return r
	case isRt(t, "Map"):
		return out(reflect.ValueOf(ops.StockList(v.Interface().(*rt.Map[string, rt.Nat]))))
	case isRt(t, "List"):
		r := []any{}
		for ; !v.IsNil(); v = v.Elem().Field(1) {
			r = append(r, out(v.Elem().Field(0)))
		}
		return r
	case t.Kind() == reflect.Slice:
		r := []any{}
		for i := range v.Len() {
			r = append(r, out(v.Index(i)))
		}
		return r
	case t.Kind() == reflect.Pointer:
		if v.IsNil() {
			return nil
		}
		return out(v.Elem())
	case t.Kind() == reflect.Interface:
		union, _, _ := strings.Cut(t.Name(), "[")
		o := out(v.Elem()).(map[string]any)
		ctor, _, _ := strings.Cut(v.Elem().Type().Name(), "[")
		o["tag"] = lower(strings.TrimPrefix(ctor, union))
		return o
	case strings.HasPrefix(t.Name(), "Pair["):
		return []any{out(v.Field(0)), out(v.Field(1))}
	case t.Kind() == reflect.Struct:
		o := map[string]any{}
		for i := range t.NumField() {
			o[lower(t.Field(i).Name)] = out(v.Field(i))
		}
		return o
	case v.CanUint() || v.CanInt():
		return fmt.Sprint(v.Interface())
	}
	return v.Interface()
}

func churn(k uint64) *rt.Map[string, rt.Nat] {
	var m *rt.Map[string, rt.Nat]
	for i := range uint64(200) {
		m = ops.Stock(m, fmt.Sprint(i*k%211), rt.NatOf(i+1))
	}
	for i := range uint64(100) {
		m = ops.Remove(m, fmt.Sprint(i*k%211))
	}
	return m
}

func n(i int) rt.Nat              { return rt.NatOf(uint64(i)) }
func ver(s string) semver.Version { return *semver.VersionParse(s) }

var funcs = map[string]any{
	"nats": ops.Nats, "ints": ops.Ints, "intConv": ops.IntConv, "u8": ops.U8, "u16": ops.U16, "u32": ops.U32, "u64": ops.U64, "uConv": ops.UConv,
	"strs": ops.Strs, "initials": ops.Initials, "text": ops.Text, "splits": ops.Splits, "json": ops.Json, "checked": ops.Checked, "depth": ops.Depth, "narrow": ops.Narrow, "digits": ops.Digits, "total": ops.Total, "shift": ops.Shift, "arrs": ops.Arrs, "noNats": ops.NoNats, "sumDown": ops.SumDown, "bigSum": ops.BigSum, "mulN53": ops.MulN53, "addN53": ops.AddN53, "mulI53": ops.MulI53, "cmp53": ops.Cmp53, "bigMap": ops.BigMap, "bigFilter": ops.BigFilter, "bigFoldr": ops.BigFoldr, "bigAppend": ops.BigAppend, "bigFlatMap": ops.BigFlatMap, "bigSumR": ops.BigSumR, "bigDblR": ops.BigDblR, "bigFilterR": ops.BigFilterR, "bigIdsR": ops.BigIdsR, "bigCountR": ops.BigCountR, "bigPickR": ops.BigPickR, "bigStock": ops.BigStock,
	"churn": churn, "stockUp": ops.StockUp, "notes": ops.Notes, "lists": ops.Lists, "arrays": ops.Arrays, "slices": ops.Slices, "stock": ops.Stock, "stockTotal": ops.StockTotal,
	"subtotal": cart.Subtotal, "tierPct": cart.TierPct,
	"parse": money.Parse, "format": money.Format, "convertCents": money.ConvertCents, "percentOf": money.PercentOf, "splitCharge": money.SplitCharge,
	"chargeRemainder": money.ChargeRemainder, "centsAdd": money.CentsAdd, "roundDiv": money.RoundDiv, "ledgerBalance": money.LedgerBalance,
	"roundTrip": func(s string) *string {
		if v := semver.VersionParse(s); v != nil {
			return rt.Some(semver.VersionToString(*v))
		}
		return nil
	},
	"compare":   func(a, b string) semver.Ordering { return semver.VersionCompare(ver(a), ver(b)) },
	"satisfies": func(r, v string) bool { return semver.Satisfies(r, ver(v)) },
	"luhnValid": validators.LuhnValid, "luhnCheckDigit": validators.LuhnCheckDigit, "ibanValid": validators.IbanValid,
	"fitsI8": validators.FitsI8, "fitsI16": validators.FitsI16, "fitsI32": validators.FitsI32, "parseInt64": validators.ParseInt64,
	"parseI8": validators.ParseI8, "parseI16": validators.ParseI16, "parseI32": validators.ParseI32, "wireCount": validators.WireCount,
	"byteChecksum": validators.ByteChecksum, "frameValid": validators.FrameValid,
	"fnv1a": flags.Fnv1a, "bucket": flags.Bucket, "inRollout": flags.InRollout,
	"paxos": func(size, drop, timeout rt.Nat, seed uint64, steps rt.Nat) []any {
		c := paxos.Simulate(paxos.Config{Size: size, DropPct: drop, TimeoutPct: timeout}, seed, steps)
		return []any{paxos.ClusterChosen(c), paxos.ClusterAgrees(c), c.Steps, c.Delivered, c.Dropped, n(len(c.Inflight)), c.Seed}
	},
	"raft": func(size, drop rt.Nat, seed uint64, steps rt.Nat) []any {
		c := raft.Simulate(raft.Config{Size: size, TimeoutPct: n(4), HeartbeatPct: n(12), ClientPct: n(6), CrashPct: n(2), PartitionPct: n(2), DropPct: drop, DupPct: n(5)}, seed, steps)
		committed, nodes := [][]any{}, [][]any{}
		for _, e := range c.Committed {
			committed = append(committed, []any{e.Term, e.Cmd})
		}
		for _, x := range c.Nodes {
			nodes = append(nodes, []any{x.CurrentTerm, n(len(x.Log)), x.CommitIndex})
		}
		return []any{raft.ClusterLeaders(c), committed, nodes, raft.ClusterElectionSafety(c), raft.ClusterLogMatching(c), raft.ClusterStateMachineSafety(c),
			raft.ClusterLeaderCompleteness(c), c.Delivered, c.Dropped, c.Duplicated, c.Crashes, c.Partitions, c.Requests, c.Seed}
	},
}

func orsetRun(args []any) any {
	list := args[1].([]any)
	l := make([]orset.Op, len(list))
	nat := func(x any) rt.Nat { return in(of[rt.Nat](), x).Interface().(rt.Nat) }
	for i := len(list) - 1; i >= 0; i-- {
		o := list[i].([]any)
		var op orset.Op = orset.OpMerge{Dst: nat(o[1]), Src: nat(o[2])}
		switch fmt.Sprint(o[0]) {
		case "0":
			op = orset.OpAdd{Replica: nat(o[1]), Elem: o[3].(string)}
		case "1":
			op = orset.OpRemove{Replica: nat(o[1]), Elem: o[3].(string)}
		}
		l[i] = op
	}
	size := func(s rt.Set[rt.Pair[string, orset.Tag]]) rt.Nat {
		if s.Tree == nil {
			return n(0)
		}
		return s.Tree.Size
	}
	r := []any{}
	for _, x := range orset.Run(nat(args[0]), l) {
		r = append(r, []any{orset.Elements(orset.StateElements(x.State)), size(x.State.Adds), size(x.State.Removed), orset.StateContains(x.State, "e3")})
	}
	return plain(r)
}

// plain lets out look inside an `any`.
func plain(v any) any {
	switch v := v.(type) {
	case []any:
		r := make([]any, len(v))
		for i, x := range v {
			r[i] = plain(x)
		}
		return r
	case [][]any:
		r := make([]any, len(v))
		for i, x := range v {
			r[i] = plain(x)
		}
		return r
	}
	return out(reflect.ValueOf(v))
}

func call(f string, args []any) any {
	fn := reflect.ValueOf(funcs[f])
	vals := make([]reflect.Value, len(args))
	for i, a := range args {
		vals[i] = in(fn.Type().In(i), a)
	}
	r := fn.Call(vals)[0]
	if xs, ok := r.Interface().([]any); ok {
		return plain(xs)
	}
	return out(r)
}

var total, bad int

func check(what string, got, want any) {
	total++
	if !reflect.DeepEqual(got, want) {
		if bad++; bad < 8 {
			g, _ := json.Marshal(got)
			w, _ := json.Marshal(want)
			fmt.Printf("DIFF %.200s\n got %.600s\nLean %.600s\n", what, g, w)
		}
	}
}

func read(path string, into any) {
	b, err := os.ReadFile(path)
	if err == nil {
		err = json.Unmarshal(b, into)
	}
	if err != nil {
		panic(err)
	}
}

func rows(rs [][]any) {
	used := map[string]bool{}
	for _, r := range rs {
		f, args := r[0].(string), r[1].([]any)
		used[f] = true
		if f == "orset" {
			check(f, orsetRun(args), r[2])
		} else {
			check(fmt.Sprint(f, args), call(f, args), r[2])
		}
	}
	names := []string{}
	for f := range used {
		names = append(names, f)
	}
	sort.Strings(names)
	fmt.Printf("%d of %d agree with Lean: %s\n", total-bad, total, strings.Join(names, " "))
}

func main() {
	var opRows [][]any
	read(os.Args[1], &opRows)
	var samples struct {
		Rows [][]any
		Runs []struct {
			Request   any
			Responses []any
			Steps     []any
		}
	}
	read(os.Args[2], &samples)
	rows(opRows)
	// Lists fixture against Lean's answers (boundary wrappers are trusted code).
	{
		nn := func(v uint64) rt.Nat { return rt.NatOf(v) }
		if ops.TotalBag(ops.Bag{Items: []rt.Nat{nn(1), nn(2), nn(3)}, Label: "x"}) != nn(6) {
			panic("totalBag")
		}
		if ops.TotalBag(ops.Bag{Items: []rt.Nat{}, Label: ""}) != nn(0) {
			panic("totalBag empty")
		}
		bag := ops.BagOf([]rt.Nat{nn(4), nn(5)}, "y")
		if bag.Label != "y" || len(bag.Items) != 2 || bag.Items[0] != nn(4) || bag.Items[1] != nn(5) {
			panic("bagOf")
		}
		sh := ops.Shifted([]rt.Pair[rt.Nat, []rt.Nat]{{A: nn(10), B: []rt.Nat{nn(1), nn(2)}}, {A: nn(100), B: []rt.Nat{nn(3)}}})
		if len(sh) != 3 || sh[0] != nn(11) || sh[1] != nn(12) || sh[2] != nn(103) {
			panic("shifted")
		}
		if len(ops.Shifted([]rt.Pair[rt.Nat, []rt.Nat]{})) != 0 {
			panic("shifted empty")
		}
		xs := []rt.Nat{nn(1), nn(2)}
		if ops.SumOpt(&xs) != nn(3) || ops.SumOpt(nil) != nn(0) {
			panic("sumOpt")
		}
		if ops.CmdSize(ops.CmdLogin{Sessions: &[]string{"a", "b"}}) != nn(2) {
			panic("cmdSize login")
		}
		if ops.CmdSize(ops.CmdLogin{Sessions: nil}) != nn(0) {
			panic("cmdSize login none")
		}
		if ops.CmdSize(ops.CmdPing{}) != nn(1) {
			panic("cmdSize ping")
		}
		if ops.CmdSize(ops.CmdStore{Inner: ops.Inner{Tags: []string{"x", "y"}, N: nn(2)}}) != nn(4) {
			panic("cmdSize store")
		}
		if _, ok := ops.CmdOf(nn(0)).(ops.CmdPing); !ok {
			panic("cmdOf 0")
		}
		if c5, ok := ops.CmdOf(nn(5)).(ops.CmdLogin); !ok || c5.Sessions == nil || len(*c5.Sessions) != 2 || (*c5.Sessions)[0] != "a" {
			panic("cmdOf 5")
		}
		inn := ops.InnerOf([]string{"t"}, nn(3))
		if len(inn.Tags) != 1 || inn.Tags[0] != "t" || inn.N != nn(3) {
			panic("innerOf")
		}
		wc, _ := ops.WrapCmd(ops.Inner{Tags: []string{"x"}, N: nn(2)}).(ops.CmdStore)
		if len(wc.Inner.Tags) != 1 || wc.Inner.N != nn(2) {
			panic("wrapCmd")
		}
		if ops.CmdTotal(ops.CmdPing{}) != nn(4) {
			panic("cmdTotal")
		}
	}
	total = 0
	rows(samples.Rows)
	for _, r := range samples.Runs {
		s := consent.Start(in(of[consent.ConsentRequest](), r.Request).Interface().(consent.ConsentRequest))
		for i, want := range r.Steps {
			check("consent", out(reflect.ValueOf(&s).Elem()), want)
			a, ok := s.(consent.StepAwait[consent.State, consent.Request, consent.Outcome])
			if !ok || i == len(r.Responses) {
				break
			}
			s = consent.Resume(a.State, in(of[consent.Response](), r.Responses[i]).Interface().(consent.Response))
		}
	}
	fmt.Printf("%d of %d sample answers agree with Lean\n", total-bad, total)
	if bad > 0 {
		os.Exit(1)
	}
}
