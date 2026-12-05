package audit

import (
	"testing"

	"leanto.gen/probe/generic"
)

// (Needed audit/go/patch_generic.sh before G1 was fixed.)
func TestGeneric(t *testing.T) { replay(t, "generic.txt", generic.Line) }
