// The differential fuzzer's Go driver (port of tests/ts/fuzz.ts; see
// tests/fuzz/README.md): reads cases (one JSON object per line: id, probe,
// input) from the file named by its argument and prints one result per line:
// the probe's output encoded by the generated codec, `reject` when the input
// does not decode (a *rt.DecodeError), or `crash` for anything else (a
// panic). A stack overflow ends the process; bin/fuzz charges the case it was
// running with it and starts the driver again on the rest.
package main

import (
	"bufio"
	"errors"
	"fmt"
	"os"
	"strings"

	"leanto.gen/fixtures/fuzz"
	"leanto.gen/rt"
)

// probe decodes its input and returns how to run it and encode the output.
type probe func(text string) (func() string, error)

func mk[I, O any](in rt.Codec[I], f func(I) O, out rt.Codec[O]) probe {
	return func(text string) (func() string, error) {
		x, err := in.Decode(text)
		if err != nil {
			return nil, err
		}
		return func() string { return out.Encode(f(x)) }, nil
	}
}

var probes = map[string]probe{
	"natProbe":    mk(fuzz.NatInCodec(), fuzz.NatProbe, fuzz.NatOutCodec()),
	"intProbe":    mk(fuzz.IntInCodec(), fuzz.IntProbe, fuzz.IntOutCodec()),
	"uintProbe":   mk(fuzz.UInCodec(), fuzz.UintProbe, fuzz.UOutCodec()),
	"sintProbe":   mk(fuzz.SInCodec(), fuzz.SintProbe, fuzz.SOutCodec()),
	"optProbe":    mk(fuzz.OptInCodec(), fuzz.OptProbe, fuzz.OptOutCodec()),
	"charProbe":   mk(fuzz.CharInCodec(), fuzz.CharProbe, fuzz.CharOutCodec()),
	"strProbe":    mk(fuzz.StrInCodec(), fuzz.StrProbe, fuzz.StrOutCodec()),
	"strsProbe":   mk(fuzz.OpInCodec(), fuzz.StrsProbe, fuzz.TextCodec()),
	"posProbe":    mk(fuzz.OpInCodec(), fuzz.PosProbe, fuzz.TextCodec()),
	"casesProbe":  mk(fuzz.OpInCodec(), fuzz.CasesProbe, fuzz.TextCodec()),
	"listProbe":   mk(fuzz.ListInCodec(), fuzz.ListProbe, fuzz.ListOutCodec()),
	"mapProbe":    mk(fuzz.MapInCodec(), fuzz.MapProbe, fuzz.MapOutCodec()),
	"aliasProbe":  mk(fuzz.AliasInCodec(), fuzz.AliasProbe, fuzz.MachCodec()),
	"echoRec":     mk(fuzz.RecCodec(), fuzz.EchoRec, fuzz.RecCodec()),
	"echoTree":    mk(fuzz.TreeInCodec(), fuzz.EchoTree, fuzz.TreeInCodec()),
	"treeSummary": mk(fuzz.TreeInCodec(), fuzz.TreeSummary, fuzz.TreeStatsCodec()),
	"floatProbe":  mk(fuzz.FloatInCodec(), fuzz.FloatProbe, fuzz.FloatOutCodec()),
}

func clip(s string) string {
	if len(s) > 2000 {
		return strings.ToValidUTF8(s[:2000], "?")
	}
	return strings.ToValidUTF8(s, "?")
}

// guard runs f, turning a panic into a crash result.
func guard(id string, f func() fuzz.FuzzResult) (r fuzz.FuzzResult) {
	defer func() {
		if p := recover(); p != nil {
			r = fuzz.FuzzResult{ID: id, Kind: "crash", Text: clip(fmt.Sprintf("panic: %v", p))}
		}
	}()
	return f()
}

func run(c fuzz.FuzzCase) fuzz.FuzzResult {
	p, ok := probes[c.Probe]
	if !ok {
		return fuzz.FuzzResult{ID: c.ID, Kind: "crash", Text: "no probe " + c.Probe}
	}
	var call func() string
	r := guard(c.ID, func() fuzz.FuzzResult {
		var err error
		call, err = p(c.Input)
		if err != nil {
			var de *rt.DecodeError
			if errors.As(err, &de) {
				return fuzz.FuzzResult{ID: c.ID, Kind: "reject", Text: clip(err.Error())}
			}
			return fuzz.FuzzResult{ID: c.ID, Kind: "crash", Text: "decoding: " + clip(err.Error())}
		}
		return fuzz.FuzzResult{Kind: "decoded"}
	})
	if r.Kind == "crash" {
		r.Text = "decoding: " + r.Text
	}
	if r.Kind != "decoded" {
		return r
	}
	return guard(c.ID, func() fuzz.FuzzResult {
		return fuzz.FuzzResult{ID: c.ID, Kind: "ok", Text: call()}
	})
}

func main() {
	data, err := os.ReadFile(os.Args[1])
	if err != nil {
		panic(err)
	}
	out := bufio.NewWriter(os.Stdout)
	for _, line := range strings.Split(string(data), "\n") {
		if line == "" {
			continue
		}
		c, err := fuzz.FuzzCaseCodec().Decode(line)
		if err != nil {
			panic(err)
		}
		fmt.Fprintln(out, fuzz.FuzzResultCodec().Encode(run(c)))
		// flushed per case, so a stack overflow later leaves every earlier result written
		if err := out.Flush(); err != nil {
			panic(err)
		}
	}
}
