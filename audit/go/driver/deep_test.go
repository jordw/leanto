package audit

import (
	"fmt"
	"os"
	"os/exec"
	"strings"
	"testing"

	"leanto.gen/probe/deep"
	"leanto.gen/rt"
)

// G-DEEP: mutual and tree recursion at the depths compiled Lean handles
// (REPORT.md: Lean's deepmain gives parity 10^7 and spine 10^7). Each depth
// runs in a child process, since Go's stack limit is a fatal error.
func TestDeepRecursion(t *testing.T) {
	if os.Getenv("AUDIT_DEEP") != "" {
		var which string
		var n uint64
		fmt.Sscan(os.Getenv("AUDIT_DEEP"), &which, &n)
		if which == "parity" {
			fmt.Println("result:", deep.Parity(rt.NatOf(n)))
		} else {
			fmt.Println("result:", deep.SpineSize(rt.NatOf(n)))
		}
		return
	}
	for _, c := range []string{"parity 1000000", "parity 10000000", "spine 1000000", "spine 10000000"} {
		cmd := exec.Command(os.Args[0], "-test.run=TestDeepRecursion$")
		cmd.Env = append(os.Environ(), "AUDIT_DEEP="+c)
		out, err := cmd.CombinedOutput()
		line := strings.SplitN(string(out), "\n", 2)[0]
		t.Logf("%s: %s (err %v)", c, line, err)
		if err != nil {
			t.Errorf("%s crashes in Go; compiled Lean returns", c)
		}
	}
}
