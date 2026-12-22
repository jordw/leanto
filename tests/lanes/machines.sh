# Lane machines: `leanto check` on @[leanto_machine] machines (tests/machine):
# exit codes and traces, the Paxos machine and its canonical half, liveness
# under weak and strong fairness, the bound, and symmetry reduction. Split
# out of lane checks (with lanes raft and paxos) so the machine tests run in
# parallel; measured from checks.log, these steps add up to about 150s.
. tests/lanes/lib.sh
step "machines: leanto check exit codes and traces (tests/machine/run.sh)"
bash tests/machine/run.sh "$S"
step "machines: machines by declaring module, forged native_decide axioms rejected (tests/machine/holes.sh)"
bash tests/machine/holes.sh "$S"
step "machines: Paxos agreement, 3 nodes, 1 proposer, 0 timeouts (tests/machine/paxos.sh)"
bash tests/machine/paxos.sh
step "machines: canonical Paxos machine against the explorer's, exhaustively (tests/machine/canon-paxos.sh)"
bash tests/machine/canon-paxos.sh
step "machines: liveness under weak fairness, a mutex with and without (tests/machine/live.sh)"
bash tests/machine/live.sh
step "machines: human-readable traces beside the JSON counterexamples (tests/machine/human-trace.sh)"
bash tests/machine/human-trace.sh
step "machines: liveness under strong fairness, with and without (tests/machine/strong.sh)"
bash tests/machine/strong.sh
step "machines: the fair decomposition is the plain one's, and its memory follows the graph (tests/machine/decompose.sh)"
bash tests/machine/decompose.sh
step "machines: liveness at the bound, INCONCLUSIVE (bound) exit 3 vs a real bug exit 1 (tests/machine/bound.sh)"
bash tests/machine/bound.sh
step "machines: symmetry reduction (canon): same verdicts, fewer states, lifted traces (tests/machine/symmetry.sh)"
bash tests/machine/symmetry.sh
step "machines: proved symmetry skips the audit; bogus proof names refused (tests/machine/symproved.sh)"
bash tests/machine/symproved.sh
step "machines: a stale build output is never imported as the proof module; the machine is refused (tests/machine/symstale.sh)"
bash tests/machine/symstale.sh
step "machines: liveness at the bound, mixed SCC and inconclusive-then-failing (tests/machine/boundmore.sh)"
bash tests/machine/boundmore.sh
step "machines: compiled steps, the interpreter and the fallback print the same (tests/machine/compiled.sh)"
bash tests/machine/compiled.sh
step "machines: stale compiled objects refused, cache keyed on the .olean (tests/machine/compiled-stale.sh)"
bash tests/machine/compiled-stale.sh
step "machines: a partial rebuild leaves a stale machine module: leanto rebuilds it, the answer is the full rebuild's (tests/machine/partial.sh)"
bash tests/machine/partial.sh
step "machines: native_decide exemption narrowed to certificates; empty modules noted (tests/machine/check-hardening.sh)"
bash tests/machine/check-hardening.sh
step "machines: a constant canon, a lossy BEq and a lasso input outside the list are not accepted (tests/machine/review.sh)"
bash tests/machine/review.sh
step "machines: parallel check (Tasks) identical to sequential at LEANTO_THREADS=1 and default (tests/machine/parallel.sh)"
bash tests/machine/parallel.sh "$S"
step "machines: the machines convention and `leanto machines check` (tests/machine/machines-cmd.sh)"
bash tests/machine/machines-cmd.sh
step "machines: the trust gate refuses an unvalidated proof, divergent compiled code, a sorry-built LawfulBEq, a machine that is a mutant, empty vacuous reasons (tests/machine/trust/run.sh)"
bash tests/machine/trust/run.sh
step "machines: the symmetry audit compares inputs with ==, not their JSON (tests/machine/trust/syminputs.sh)"
bash tests/machine/trust/syminputs.sh
step "machines: scoped instances are audited as the machine captured them (tests/machine/trust/scoped.sh)"
bash tests/machine/trust/scoped.sh
step "machines: a step under namespace Std in a project module is refused as implemented_by, trust is by module (tests/machine/trust/namespaced.sh)"
bash tests/machine/trust/namespaced.sh
step "machines: a failing, a live and a symmetric machine print byte-identical output at LEANTO_THREADS=1, 3 and default, compiled and interpreted (tests/machine/determinism.sh)"
bash tests/machine/determinism.sh tests.fixtures.machine.MachineBuggy tests.fixtures.machine.MachineMutex tests.fixtures.machine.MachineSym
step "machines: check, machines check, gen and eval read the current source: edit, no rebuild, the answer is the rebuilt one's; a compile error fails (tests/machine/stale-verify.sh)"
bash tests/machine/stale-verify.sh
