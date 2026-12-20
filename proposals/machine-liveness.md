# Liveness and fairness for machines (design, with a prototype)

Design plus a prototype in `Leanto/Machine.lean`; machines with no `live`
property print what they always did.

Machines check safety and "no stuck states" (a settled state is *reachable*:
a possibility, not a promise). 0.9 adds liveness: what must eventually
happen on every fair run.

Two forms, over a goal predicate `Q`:

- `◇Q`: every run from `init` reaches a `Q` state (`trigger := none`).
- `□(P → ◇Q)`, leads-to: after any `P` state, a `Q` state follows,
  possibly that very state (`trigger := some P`).

```lean
live := [⟨"noStarvation0", goal := (·.pc0 == .crit), trigger := some (·.pc0 == .trying)⟩]
```

`◇Q` is leads-to with a trigger true only at `init`. `□◇Q`, `◇□Q`, `U`
are out of scope (the next step: the same SCC search, Büchi style).

## Runs and fairness

A *run* is an infinite path of the bounded model, or a finite path ending
where no input is enabled (it stutters for ever there). Stuttering anywhere
else is not allowed: it would fail every `◇Q` for free. "May stop here" is
a self-loop input (the fixture's `nap1`).

Fairness is declared per **input family**: `fair : List (FairAction ι)`, each
a name and a predicate on inputs (as TLA+ `WF_vars(Action)`; per process or
per input). A run is weakly fair for `A` unless some `A` input is enabled
in every state from some point on and none is ever taken. No `fair` list:
every run counts. Enabled means `step s i ≠ none` for some `i` in `A`.

Strong fairness (`SF`) is not in the prototype; it needs the SCC search to
recurse (below). WF does not help a family enabled only intermittently
(a lock re-taken in between): the lasso is reported, not assumed away.

## Algorithm on the finite graph

On the visited states of the completed, invariant- and settled-clean search
(exact: no state or edge dropped):

1. `R` = the states where `Q` is false; keep only edges inside `R`.
2. Strongly connected components of `R` (iterative Tarjan).
3. A component `C` is *fair* iff it has an internal edge (a cycle exists)
   and, for every weak-fairness family `A`: some state of `C` where `A` is
   disabled, or some internal edge of `C` taking `A`. Because a closed walk
   may cover all of `C`, this is exactly "a weakly fair cycle lives in `C`".
   A state of `R` with no enabled input at all is a fair sink (a stop).
4. A trigger state `p` is a violation iff `p ∈ R` and a fair component or
   sink is reachable from `p` inside `R`. (For `◇Q`, `p = init`.) The check
   takes the first such `p` in breadth-first order, so the stem is a
   shortest path from `init`.
5. Counterexample: the stem to `p`, a path inside `R` to the fair component
   (entering at `t`), then a closed walk from `t` that visits, for each
   family, a disabled state or takes an enabled edge of it. `checkLasso`
   then re-checks the result independently of the search: a real run from
   `init`, the trigger at `triggerAt`, `Q` false from there on, the cycle
   closes, every family is disabled somewhere on it or taken on it, a
   stop has no enabled input. An internal error is reported if not.

Cost: linear in the graph times the families. For `SF(A)`, a
component with `A` enabled somewhere but no internal `A` edge is not
discarded: delete the `A`-enabled states and recurse (Emerson–Lei).

## Bounds: exactly how states at the bound are treated

The result is about the **bounded model**: runs using only the machine's
`inputs`, in the state graph the step function actually has. Every cycle the
checker finds is a cycle of that graph, so it is a real run of the model; it
cannot be "invented" by the search. What the bound can do is make the model
differ from the system the author means:

- **Terminal states** (no enabled input), typically where a guard such as
  `n < 4` cuts the model off. They are stops. The existing check already
  fails the machine if a terminal state is not `settled` (no settled state is
  reachable from it), and liveness runs only after that passes, so a terminal
  state reaching liveness is one the author declared a legitimate rest. A
  `◇Q` that needs the run to continue past it fails with a stop lasso, as it
  should: in this model nothing continues.
- **`settled` does not hide anything.** It plays no part in the liveness
  search: a state is not skipped or treated as an exit because it is settled,
  and a cycle through settled states counts. Only terminal states stop runs.
- **Clamped counters** (`min (n+1) 4`) give a self-loop at the bound that
  the real system lacks. A lasso whose cycle sits entirely on such states
  would be reported as a bug though it is a model artefact. Decided and
  implemented: an optional `atBound : σ → Bool` (default `fun _ => false`);
  a lasso whose cycle lies wholly in `atBound` states (for a stop lasso,
  the stop state) prints `INCONCLUSIVE (bound)` with its lasso and exits 3
  (2 was already `leanto check`'s usage-error code), never a pass, never a
  plain bug. The search first looks for a fair lasso that is not wholly at
  the bound and only falls back to an at-bound one, so a real bug is never
  hidden behind a bound lasso. Until `atBound` is set, guards (`none`) show
  the bound up as a stop instead.
- As for safety, nothing is said of inputs outside the list.

## Counterexample format

JSON, the trace shape of safety counterexamples plus a cycle:

```json
{"machine": "…", "property": "noStarvation0", "triggerAt": "4",
 "stem":  [{"state": …, "input": null}, {"state": …, "input": "go0"}, …],
 "cycle": [{"state": …, "input": "nap1"}]}
```

`stem` runs from `init` to the state where the cycle starts (its last
entry); `cycle` lists the steps from there back to it (empty: the machine
stops). `triggerAt` is the stem index where the trigger holds. The text
before it names the property, the fairness assumed and the sizes. It is
not yet a `leanto replay` shape.

## Can `native_decide` check a pass?

Yes for weak fairness, by a ranking certificate in the style of
`checkSettleCertificate` (WF1 rule): a rank `r : state → Nat` for every
`R`-state reachable (inside `R`) from a trigger state, and per rank `k` a
family `h k`, such that for every such state `s` of rank `k`:

1. `s` has an enabled input (not a stop);
2. every edge `s → s'` has `s' ∉ R` (goal reached) or `r s' ≤ k`;
3. `h k` is enabled at `s`, and every edge of `s` taking `h k` has
   `s' ∉ R` or `r s' < k`.

Then a run avoiding `Q` has non-increasing rank, so from some point it stays
at one rank `k`, where `h k` is enabled throughout and never taken (taking
it lowers the rank): not weakly fair. The soundness theorem is that
argument, with fair runs defined as functions `Nat → σ`. The search
produces the certificate: `r` is the reverse topological index of the SCC,
`h` the family the SCC fails (enabled throughout, never taken inside), so
completeness for WF is exactly step 3 of the algorithm. Like the settle
certificate it is then `native_decide`d, trusting the compiler, no more.
`SF` needs a nested ranking (one per Emerson–Lei level). Not implemented:
the prototype's passes say "no certificate".

## Prototype (this branch)

`Machine.fair`/`live` (default empty), `liveLasso`, `checkLasso`, `checkLive`,
run by `check` after the safety and settled checks. `Fixtures/MachineMutex.lean`
(turn mutex: no fairness fails, WF of both `go`s passes, WF of `go0` alone
fails with `go0` disabled on the cycle); `tests/machine/live.sh` compares
`leanto check` with Lean's own output; in `tests/lanes/checks.sh`.

## Open questions for the owner

1. Stuttering only at terminal states (above), versus TLA+'s stuttering
   everywhere with explicit `WF(Next)`. I chose the former: fewer ways to
   write a vacuous failure, but different from TLA+ models people port.
   Decided: keep stuttering only where no input is enabled.
2. `atBound` and an `INCONCLUSIVE` exit code (above), or leave it to guards.
   Decided: `atBound` as above, `INCONCLUSIVE (bound)`, exit 3.
3. A liveness failure prints only itself (preceded by any earlier
   properties' `INCONCLUSIVE (bound)` reports, so neither is lost);
   on success the OK line comes first.
4. `checkLasso` cannot check a step's input is in `inputs` (no `BEq ι`
   required). Require it? 5. Only the first failing property is reported.
