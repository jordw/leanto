# Lane apps: apps/billing and apps/refund, host-style projects: their proofs,
# generated code, vectors, hosts; refund also replays its hosts' recorded
# traces with `leanto replay`. Each in all six languages.
. tests/lanes/lib.sh
u=""; $update && u=--update
step "apps/billing, all six languages (apps/billing/run.sh)"
sh apps/billing/run.sh $u
step "apps/refund (a workflow with effects; leanto replay: apps/refund/run.sh)"
sh apps/refund/run.sh $u
step "apps/consent (agent consent workflow; leanto replay: apps/consent/run.sh)"
sh apps/consent/run.sh $u
