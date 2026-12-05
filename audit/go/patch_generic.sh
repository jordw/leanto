#!/bin/sh
# The suggested fix for finding G-INFER, applied by hand to the generated
# probe/generic package: explicit instantiation where a generic function
# takes a generic union (Go cannot infer through a sealed interface whose
# type parameter its method set does not mention). Run after run.sh, from
# the repo root; then `go test -run Generic` in audit/go/driver.
set -eu
f="$(dirname "$0")/probe/gen/probe/generic/generic.go"
sed -i \
  -e '173s/opt2IsJust(y)/opt2IsJust[rt.Nat](y)/' \
  -e '249s/opt2IsJust(w.O)/opt2IsJust[A](w.O)/' \
  -e '320s/opt2IsJust(val)/opt2IsJust[A](val)/' \
  -e '330s/optTree(rt.None())/optTree[rt.Nat](rt.None[Opt2[rt.Nat]]())/' \
  -e '337s/optTree(rt.Some(y))/optTree[rt.Nat](rt.Some(y))/' "$f"
