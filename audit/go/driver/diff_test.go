package audit

import (
	"bufio"
	"fmt"
	"os"
	"testing"

	"leanto.gen/probe/alias"
	"leanto.gen/probe/misc"
	"leanto.gen/probe/num"
	"leanto.gen/probe/str"
	"leanto.gen/probe/typing"
	"leanto.gen/rt"
)

// lines reads one of the files Lean wrote (audit/go/probe/expected).
func lines(t *testing.T, name string) []string {
	f, err := os.Open("../probe/expected/" + name)
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()
	var out []string
	sc := bufio.NewScanner(f)
	sc.Buffer(make([]byte, 1<<20), 1<<26)
	for sc.Scan() {
		out = append(out, sc.Text())
	}
	return out
}

// replay compares f(i) with Lean's line i; it reports at most 10 mismatches.
func replay(t *testing.T, name string, f func(rt.Nat) string) {
	want := lines(t, name)
	bad := 0
	for i, w := range want {
		var got string
		func() {
			defer func() {
				if r := recover(); r != nil {
					got = fmt.Sprintf("PANIC: %v", r)
				}
			}()
			got = f(rt.NatOf(uint64(i)))
		}()
		if got != w {
			bad++
			if bad <= 10 {
				t.Errorf("%s line %d:\n lean: %s\n   go: %s", name, i, w, got)
			}
		}
	}
	if bad > 0 {
		t.Errorf("%s: %d of %d lines differ", name, bad, len(want))
	}
}

func TestNumNat(t *testing.T)  { replay(t, "num_nat.txt", num.NatPair) }
func TestNumInt(t *testing.T)  { replay(t, "num_int.txt", num.IntPair) }
func TestNumUint(t *testing.T) { replay(t, "num_uint.txt", num.Uints) }

func TestStr(t *testing.T)      { replay(t, "str.txt", str.StrLine) }
func TestPos(t *testing.T)      { replay(t, "pos.txt", str.PosLine) }
func TestNumParse(t *testing.T) { replay(t, "numparse.txt", str.NumParse) }
func TestChar(t *testing.T)     { replay(t, "char.txt", str.CharLine) }

func TestTyping(t *testing.T) { replay(t, "typing.txt", typing.Line) }

func TestAlias(t *testing.T) { replay(t, "alias.txt", alias.Line) }

func TestMisc(t *testing.T) { replay(t, "misc.txt", misc.Line) }
