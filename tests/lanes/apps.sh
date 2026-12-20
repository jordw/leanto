# Lane apps: apps/billing, a host-style project, in all six languages: its
# proofs, generated code, Lean's vectors and its hosts' tests.
. tests/lanes/lib.sh
u=""; $update && u=--update
step "apps/billing, all six languages (apps/billing/run.sh)"
# (the site lane generates apps/billing's TypeScript in the same Lake workspace: take turns)
flock /work/.lake/billing.lock sh apps/billing/run.sh $u
