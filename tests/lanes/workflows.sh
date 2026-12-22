# Lane workflows: apps/refund and apps/consent, workflows with effects run by
# hosts in several languages, and their steps compared with Lean's own. Beside lane apps, so neither waits for the other.
. tests/lanes/lib.sh
u=""; $update && u=--update
step "apps/refund: parallel gens under a stale lake manifest (tests/apps/stale-manifest.sh)"
bash tests/apps/stale-manifest.sh refund
step "apps/refund (a workflow with effects: apps/refund/run.sh)"
sh apps/refund/run.sh $u
step "apps/consent (agent consent workflow: apps/consent/run.sh)"
sh apps/consent/run.sh $u
