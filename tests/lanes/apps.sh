# Lane apps: apps/billing, a host-style project, in all six languages: its
# proofs, generated code, Lean's vectors and its hosts' tests.
. tests/lanes/lib.sh
u=""; $update && u=--update
step "apps/billing, all six languages (apps/billing/run.sh)"
sh apps/billing/run.sh $u
