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

Strong fairness is declared the same way in `strong : List (FairAction ι)`
(TLA+ `SF`): a run is strongly fair for `A` if `A` enabled infinitely often
means `A` taken infinitely often. WF does not help a family enabled only
intermittently (a lock re-taken in between): the lasso is reported, not
assumed away; list it in `strong` instead.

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

Cost: linear in the graph times the families, times the number of strong
families (the recursion below). For `SF(A)`, a component with `A` enabled
somewhere but no internal `A` edge is not discarded: delete the
`A`-enabled states, take the strongly connected components of the rest and
treat each as `C` (Emerson–Lei; `LiveGraph.decompose`). A weak family
enabled at every state of `C` and taken by no internal edge discards `C`
whole (nothing inside is weakly fair either). A component that survives
has, for each strong family, an internal edge taking it or no state
enabling it, so a closed walk through all of it is fair. A family is cut at
most once on a path (afterwards it is enabled nowhere), so the recursion is
at most `strong.length + 1` deep.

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

## The certificate for a pass

Implemented (`Machine.liveCertified`, `live_sound`, `live_of_certified`).
The search emits, per property, the `¬goal` states reachable inside `¬goal`
from a trigger state, each with a *rank vector*, and a kind per vector
prefix: a path in the decomposition tree above. `checkLiveCert` checks, per
state: not a stop; every proper prefix of its vector is a strong cut
(`sf c`); its own node is `trivial`, a weak family enabled at the state
(`wf c`) or a strong family enabled at the state (`sf c`; these are the
cut-off states). Per edge to a non-goal state: the target is ranked, its
vector is lower at the first index where the two differ, and no node common
to both is `trivial` or names a family the edge's input is in. Every
reachable trigger state outside `goal` is ranked.

`live_sound` proves that acceptance implies `Holds` for every fair run,
`Fair` being weak fairness of every `fair` family and strong fairness of
every `strong` one, over runs `Nat → σ` with the input taken at each
position (`Run`, `IsRun`: inputs from the list only, a stutter only where
no input is enabled; `FiniteRun.toRun` is the finite run that ends in a
stop). The proof descends the tree: at a node the run is either at the
node's own (cut-off) states infinitely often, which contradicts the node's
family (a weak one enabled throughout and never taken, a strong one enabled
infinitely often and never taken), or it eventually stays in one child,
whose index cannot rise. With no strong family every vector has length 1
and this is the WF1 ranking sketched earlier: the SCC index plus the family
the component fails.

What stays trusted: the search itself (it only proposes), `native_decide`
(the compiler), and the model: bounded inputs, stuttering only at stops.
The pass line of `leanto check` says the certificate was re-checked (the
hash-map version, equal to the list version the theorem is about:
`checkLiveCertFast_eq`).

## Prototype (this branch)

`Machine.fair`/`live` (default empty), `liveLasso`, `checkLasso`, `checkLive`,
run by `check` after the safety and settled checks. `tests/fixtures/machine/MachineMutex.lean`
(turn mutex: no fairness fails, WF of both `go`s passes, WF of `go0` alone
fails with `go0` disabled on the cycle); `tests/machine/live.sh` compares
`leanto check` with Lean's own output; in `tests/lanes/checks.sh`.
`tests/fixtures/machine/MachineMutexCert.lean` proves the pass. Strong fairness:
`tests/fixtures/machine/MachineStrong.lean` (families enabled only intermittently: WF
fails, SF holds), `tests/fixtures/machine/MachineStrongCert.lean`, `tests/machine/strong.sh`.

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
