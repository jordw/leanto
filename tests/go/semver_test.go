// Semantic versioning (Examples/Semver.lean; port of tests/ts/semver.test.ts):
// parsing, precedence and ranges are generated from Lean. Every case must
// match Lean's own result (tests/vectors/semver.json, from
// tests/vectors/Semver.lean).
package tests

import (
	"encoding/json"
	"fmt"
	"testing"

	"leanto.gen/examples/semver"
)

type semverVectors struct {
	Parse []struct {
		Input  string `json:"input"`
		Result any    `json:"result"`
	} `json:"parse"`
	Compare []struct {
		A, B, Result string
	} `json:"compare"`
	Ranges []struct {
		Range string `json:"range"`
		Valid bool   `json:"valid"`
	} `json:"ranges"`
	Satisfies []struct {
		Range   string `json:"range"`
		Version string `json:"version"`
		Result  bool   `json:"result"`
	} `json:"satisfies"`
}

func semverJSON(v semver.Version) map[string]any {
	pre := []any{}
	for _, i := range v.Pre {
		switch i := i.(type) {
		case semver.IdentNum:
			pre = append(pre, map[string]any{"num": fmt.Sprint(i.N)})
		case semver.IdentAlnum:
			pre = append(pre, map[string]any{"alnum": i.S})
		}
	}
	build := []any{}
	for _, b := range v.Build {
		build = append(build, b)
	}
	return map[string]any{"major": fmt.Sprint(v.Major), "minor": fmt.Sprint(v.Minor), "patch": fmt.Sprint(v.Patch),
		"pre": pre, "build": build, "printed": semver.VersionToString(v)}
}

func canonical(t *testing.T, v any) string {
	t.Helper()
	b, err := json.Marshal(v)
	if err != nil {
		t.Fatal(err)
	}
	return string(b)
}

func semverParsed(t *testing.T, s string) semver.Version {
	t.Helper()
	v, ok := semver.VersionParse(s).Get()
	if !ok {
		t.Fatalf("%s does not parse", s)
	}
	return v
}

func TestSemver(t *testing.T) {
	var vs semverVectors
	readVectors(t, "semver.json", &vs)
	if len(vs.Parse) != 69 || len(vs.Compare) != 1024 || len(vs.Satisfies) != 999 {
		t.Fatalf("vector counts %d %d %d", len(vs.Parse), len(vs.Compare), len(vs.Satisfies))
	}
	for _, c := range vs.Parse {
		var got any
		if v, ok := semver.VersionParse(c.Input).Get(); ok {
			got = semverJSON(v)
		}
		if g, w := canonical(t, got), canonical(t, c.Result); g != w {
			t.Errorf("parse %q: got %s, want %s", c.Input, g, w)
		}
	}
	for _, c := range vs.Compare {
		if got := semver.VersionCompare(semverParsed(t, c.A), semverParsed(t, c.B)).String(); got != c.Result {
			t.Errorf("%s vs %s: got %s, want %s", c.A, c.B, got, c.Result)
		}
	}
	for _, c := range vs.Ranges {
		if got := semver.RangeParse(c.Range).IsSome(); got != c.Valid {
			t.Errorf("range %q parses: got %v", c.Range, got)
		}
	}
	for _, c := range vs.Satisfies {
		if got := semver.Satisfies(c.Range, semverParsed(t, c.Version)); got != c.Result {
			t.Errorf("%s in %q: got %v", c.Version, c.Range, got)
		}
	}
}
