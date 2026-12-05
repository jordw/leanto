package audit

import (
	"testing"

	"leanto.gen/probe/bang"
	"leanto.gen/rt"
)

// G15: run with -v and compare the stderr lines with Lean's (REPORT.md).
func TestBangMessages(t *testing.T) {
	one := []rt.Nat{rt.NatOf(1)}
	t.Log(bang.ListBang(one, rt.NatOf(3)))
	t.Log(bang.ArrBang(one, rt.NatOf(3)))
	t.Log(bang.HeadBang(nil))
	t.Log(bang.OptBang(rt.None[rt.Nat]()))
	t.Log(bang.SetBang(one, rt.NatOf(3)))
}
