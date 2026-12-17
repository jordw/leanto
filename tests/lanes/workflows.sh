# Lane workflows: apps/refund and apps/consent, workflows with effects run by
# hosts in several languages, whose recorded traces `leanto replay` checks
# against the Lean model. Beside lane apps, so neither waits for the other.
. tests/lanes/lib.sh
u=""; $update && u=--update
step "apps/refund (a workflow with effects; leanto replay: apps/refund/run.sh)"
sh apps/refund/run.sh $u
step "apps/consent (agent consent workflow; leanto replay: apps/consent/run.sh)"
sh apps/consent/run.sh $u
