// Fixtures.Recorder (Fixtures/Recorder.lean): the generated trace recorders
// against Lean's own traces (tests/vectors/recorder.json, from
// tests/vectors/Recorder.lean): fed Lean's input and responses, each recorder
// must write Lean's raw line, byte for byte -- escapes (quote, backslash,
// newline, tab, U+0001, non-BMP), Int/Float values, and the boxed Option/Unit
// responses included. The expected text is the raw line Lean wrote, never a
// re-encoding of the parsed value.
package tests

import (
	"encoding/json"
	"os"
	"strings"
	"testing"

	"leanto.gen/fixtures/recorder"
	"leanto.gen/lean"
	"leanto.gen/rt"
)

func recorderTraces(t *testing.T) []string {
	t.Helper()
	b, err := os.ReadFile("../vectors/recorder.json")
	if err != nil {
		t.Fatal(err)
	}
	var out []string
	for _, line := range strings.Split(string(b), "\n") {
		line = strings.TrimSuffix(line, ",")
		if !strings.HasPrefix(line, "{") {
			continue
		}
		if !strings.HasSuffix(line, "}") {
			t.Fatalf("a trace that is not one trace on one line: %.80s", line)
		}
		out = append(out, line)
	}
	if len(out) != 6 {
		t.Fatalf("%d traces, expected 6", len(out))
	}
	return out
}

func skipWs(s string, i int) int {
	for i < len(s) && (s[i] == ' ' || s[i] == '\t' || s[i] == '\r' || s[i] == '\n') {
		i++
	}
	return i
}

func stringEnd(s string, i int) int {
	j := i + 1
	for s[j] != '"' {
		if s[j] == '\\' {
			j += 2
		} else {
			j++
		}
	}
	return j + 1
}

func valueEnd(s string, i int) int {
	if s[i] == '"' {
		return stringEnd(s, i)
	}
	if s[i] != '{' && s[i] != '[' {
		j := i
		for j < len(s) && !strings.ContainsRune(",}] \t\r\n", rune(s[j])) {
			j++
		}
		return j
	}
	depth := 0
	j := i
	for j < len(s) {
		c := s[j]
		if c == '"' {
			j = stringEnd(s, j)
		} else {
			if c == '{' || c == '[' {
				depth++
			}
			if c == '}' || c == ']' {
				depth--
			}
			j++
			if depth == 0 {
				return j
			}
		}
	}
	return j
}

// members returns a JSON object's or array's [key, raw value] pairs in
// order (the key is empty for an array element).
func members(s string) [][2]string {
	obj := s[0] == '{'
	end := len(s) - 1
	var out [][2]string
	i := 1
	for {
		i = skipWs(s, i)
		if i >= end {
			break
		}
		key := ""
		if obj {
			ke := stringEnd(s, i)
			key = s[i+1 : ke-1]
			i = skipWs(s, ke)
			if s[i] != ':' {
				panic("expected ':' in " + s)
			}
			i = skipWs(s, i+1)
		}
		ve := valueEnd(s, i)
		out = append(out, [2]string{key, s[i:ve]})
		i = skipWs(s, ve)
		if i < end && s[i] == ',' {
			i++
		}
	}
	return out
}

func field(t *testing.T, s, key string) string {
	t.Helper()
	for _, m := range members(s) {
		if m[0] == key {
			return m[1]
		}
	}
	t.Fatalf("no field %s in %s", key, s)
	return ""
}

func elements(s string) []string {
	var out []string
	for _, m := range members(s) {
		out = append(out, m[1])
	}
	return out
}

// unboxed is the response inside Lean's boxing ({"some": ...}).
func unboxed(t *testing.T, raw string) string {
	t.Helper()
	if strings.HasPrefix(raw, "{") {
		return field(t, raw, "some")
	}
	return raw
}

func TestRecorderTracesAreLeans(t *testing.T) {
	opt := rt.OptionCodec(rt.StringCodec())
	for i, line := range recorderTraces(t) {
		var workflow string
		if err := json.Unmarshal([]byte(field(t, line, "workflow")), &workflow); err != nil {
			t.Fatal(err)
		}
		steps := elements(field(t, line, "steps"))
		switch workflow {
		case "Fixtures.Recorder.echoWorkflow":
			input, err := recorder.EchoInputCodec().Decode(field(t, line, "input"))
			if err != nil {
				t.Fatalf("trace %d input: %v", i, err)
			}
			run := recorder.EchoWorkflowRecorder()
			step := run.Start(input)
			for k, e := range steps {
				raw := field(t, e, "response")
				if raw == "null" {
					break
				}
				aw, ok := step.(lean.LeantoStepAwait[recorder.EchoState, recorder.EchoRequest, recorder.EchoOutcome])
				if !ok {
					t.Fatalf("trace %d step %d is done, but Lean recorded a response after it", i, k)
				}
				r, err := opt.Decode(unboxed(t, raw))
				if err != nil {
					t.Fatalf("trace %d response %d: %v", i, k, err)
				}
				step = run.Resume(aw.State, r)
			}
			if got := run.Text(); got != line {
				t.Fatalf("trace %d differs from Lean's trace text:\n lean: %s\n go:   %s", i, line, got)
			}
		case "Fixtures.Recorder.tickWorkflow":
			input, err := recorder.TickInputCodec().Decode(field(t, line, "input"))
			if err != nil {
				t.Fatalf("trace %d input: %v", i, err)
			}
			run := recorder.TickWorkflowRecorder()
			step := run.Start(input)
			for k, e := range steps {
				raw := field(t, e, "response")
				if raw == "null" {
					break
				}
				aw, ok := step.(lean.LeantoStepAwait[recorder.TickState, recorder.TickRequest, string])
				if !ok {
					t.Fatalf("trace %d step %d is done, but Lean recorded a response after it", i, k)
				}
				r, err := rt.UnitCodec().Decode(unboxed(t, raw))
				if err != nil {
					t.Fatalf("trace %d response %d: %v", i, k, err)
				}
				step = run.Resume(aw.State, r)
			}
			if got := run.Text(); got != line {
				t.Fatalf("trace %d differs from Lean's trace text:\n lean: %s\n go:   %s", i, line, got)
			}
		default:
			t.Fatalf("trace %d: unexpected workflow %q", i, workflow)
		}
	}
}
