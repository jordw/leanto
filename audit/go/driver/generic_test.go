package audit

import (
	"testing"

	"leanto.gen/probe/generic"
)

// Needs audit/go/patch_generic.sh first: without it the package does not compile.
func TestGeneric(t *testing.T) { replay(t, "generic.txt", generic.Line) }
