# Lane machines: `leanto check` on @[leanto_machine] machines (tests/machine):
# exit codes and traces, the Paxos machine and its canonical half, liveness
# under weak and strong fairness, the bound, and symmetry reduction. (Raft and
# Paxos under symmetry reduction are lanes raft and paxos.) The scripts run
# side by side, the longest first: each writes only in a directory of its own,
# and builds in dev/ under dev_build's lock.
. tests/lanes/lib.sh
side_by_side <<'STEPS'
check, machines check, gen and eval read the current source: edit, no rebuild, the answer is the rebuilt one's; a compile error fails: the leanto binary (tests/machine/stale-verify.sh) | bash tests/machine/stale-verify.sh standalone
check, machines check, gen and eval read the current source: edit, no rebuild, the answer is the rebuilt one's; a compile error fails: lake exe leanto (tests/machine/stale-verify.sh) | bash tests/machine/stale-verify.sh lake
check, machines check, gen and eval read the current source: edit, no rebuild, the answer is the rebuilt one's; a compile error fails: leanto machines check (tests/machine/stale-verify.sh) | bash tests/machine/stale-verify.sh machines
check, machines check, gen and eval read the current source: edit, no rebuild, the answer is the rebuilt one's; a compile error fails: gen, eval, a module no library builds (tests/machine/stale-verify.sh) | bash tests/machine/stale-verify.sh rest
the machines convention and `leanto machines check` (tests/machine/machines-cmd.sh) | bash tests/machine/machines-cmd.sh
canonical Paxos machine against the model's, exhaustively (tests/machine/canon-paxos.sh) | bash tests/machine/canon-paxos.sh
a failing, a live and a symmetric machine print byte-identical output at LEANTO_THREADS=1, 3 and default, compiled and interpreted (tests/machine/determinism.sh) | bash tests/machine/determinism.sh tests.fixtures.machine.MachineBuggy tests.fixtures.machine.MachineMutex tests.fixtures.machine.MachineSym
parallel check (Tasks) identical to sequential at LEANTO_THREADS=1 and default (tests/machine/parallel.sh) | bash tests/machine/parallel.sh "$S"
the symmetry audit compares inputs with ==, not their JSON (tests/machine/trust/syminputs.sh) | bash tests/machine/trust/syminputs.sh
scoped instances are audited as the machine captured them (tests/machine/trust/scoped.sh) | bash tests/machine/trust/scoped.sh
a partial rebuild leaves a stale machine module: leanto rebuilds it, the answer is the full rebuild's (tests/machine/partial.sh) | bash tests/machine/partial.sh
the trust gate refuses an unvalidated proof, divergent compiled code, a sorry-built LawfulBEq, a machine that is a mutant, empty vacuous reasons (tests/machine/trust/run.sh) | bash tests/machine/trust/run.sh
leanto check exit codes and traces (tests/machine/run.sh) | bash tests/machine/run.sh "$S"
machines by declaring module, forged native_decide axioms rejected (tests/machine/holes.sh) | bash tests/machine/holes.sh "$S"
Paxos agreement, 3 nodes, 1 proposer, 0 timeouts (tests/machine/paxos.sh) | bash tests/machine/paxos.sh
liveness under weak fairness, a mutex with and without (tests/machine/live.sh) | bash tests/machine/live.sh
human-readable traces beside the JSON counterexamples (tests/machine/human-trace.sh) | bash tests/machine/human-trace.sh
liveness under strong fairness, with and without (tests/machine/strong.sh) | bash tests/machine/strong.sh
the fair decomposition is the plain one's, and its memory follows the graph (tests/machine/decompose.sh) | bash tests/machine/decompose.sh
liveness at the bound, INCONCLUSIVE (bound) exit 3 vs a real bug exit 1 (tests/machine/bound.sh) | bash tests/machine/bound.sh
symmetry reduction (canon): same verdicts, fewer states, lifted traces (tests/machine/symmetry.sh) | bash tests/machine/symmetry.sh
proved symmetry skips the audit; bogus proof names refused (tests/machine/symproved.sh) | bash tests/machine/symproved.sh
a stale build output is never imported as the proof module; the machine is refused (tests/machine/symstale.sh) | bash tests/machine/symstale.sh
liveness at the bound, mixed SCC and inconclusive-then-failing (tests/machine/boundmore.sh) | bash tests/machine/boundmore.sh
compiled steps, the interpreter and the fallback print the same (tests/machine/compiled.sh) | bash tests/machine/compiled.sh
native_decide exemption narrowed to certificates; empty modules noted (tests/machine/check-hardening.sh) | bash tests/machine/check-hardening.sh
a constant canon, a lossy BEq and a lasso input outside the list are not accepted (tests/machine/review.sh) | bash tests/machine/review.sh
a step under namespace Std in a project module is refused as implemented_by, trust is by module (tests/machine/trust/namespaced.sh) | bash tests/machine/trust/namespaced.sh
a machine of an abbrev (tests/machine/abbrev-state.sh) | bash tests/machine/abbrev-state.sh
STEPS
# by itself: it ages the build output of a module that others check, and
# empties the cache of compiled machines
step "stale compiled objects refused, cache keyed on the .olean (tests/machine/compiled-stale.sh)"
bash tests/machine/compiled-stale.sh
