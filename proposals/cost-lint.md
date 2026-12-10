# Cost lint: flag accidentally superlinear Lean source at `gen` time

Status: implemented (`Leanto/CostLint.lean`, run by `leanto gen`).
This note records the design and the sweep that justified its patterns;
the user-facing contract is in [docs/costs.md](../docs/costs.md),
"Cost lint".

## The problem

[docs/costs.md](../docs/costs.md) lists each primitive's cost per
language, and the perf lane (`bin/test --perf`, `tests/perf/`) checks
that generated code does not grow faster than the Lean it came from.
That cannot catch the other case: Lean source that is itself
accidentally superlinear (`xs ++ [x]` in a loop, `xs[i]!` in a loop,
`xs.length` per iteration, a naive two-call recursion). Generated code
faithfully reproduces it, in every language, and the author hears
about it only from a slow program. The lint reports it at translate
time.

## Design

- **Where.** On the Core IR (`Leanto.IR.Module`, typed `Prim`s), after
  lowering: loops made from tail recursion are `.loop`s, folds are
  primitives with lambdas, self-calls are visible. The lint is
  read-only — it never mutates a module — so generated code is
  byte-identical with or without it (`bin/gen-diff main`).
- **Copy pattern.** One pattern needs the ownership passes: after
  `Leanto.IR.Own.run`/`Leanto.IR.InPlace.inPlace`, a copying primitive
  (`array_push`, not `array_push_owned`) inside a loop means uniqueness
  was not proved, so generated code copies per iteration. That check
  runs on the per-language IR in `leanto gen` (skipped for Rust, which
  reference-counts itself). Map `alter`/`modify` count only when their
  function updates an array value: scalar-valued maps ride the
  versioned map at amortized O(1) (docs/costs.md), so flagging them
  would be noise.
- **Patterns** (one hit per function and pattern, located at the
  declaration, naming the cheaper alternative):
  1. append-at-end (`list_append`, or `string_append` of a string that
     is also read each iteration — a string only appended to is linear:
     a builder, or TypeScript's lazy rope) of the very value a loop,
     fold or recursion is building;
  2. `list_get_bang` (`xs[i]!` on a `List`) by a varying index inside a
     loop/fold/recursion;
  3. `List.length`/`contains`/`elem` rescanning a list every iteration;
  4. the copy pattern above;
  5. exponential recursion: two or more self-calls along one path on
     arguments bound by a constant subtraction (`fib`-style), as
     opposed to structurally smaller subterms (a tree walk) or halving
     (a merge sort), which do not warn.
- **Severity.** Warning by default (exit 0, code generated).
  `leanto gen --cost-lint=error` makes hits errors: exit 1, nothing
  written. `--cost-lint=off` disables it.
- **Opt-out.** `@[leanto_cost_lint "<reason>"]` on the declaration
  (inside the `@[...]` group, e.g.
  `@[leanto, leanto_cost_lint "..."]`). The reason string is required
  by the attribute's syntax (`Leanto/Attr.lean`), so a justified
  quadratic is documented, not silenced. Every message names the
  opt-out.

Precision is the point: each pattern needs the same variable on both
sides (the accumulator being appended to, the varying index and the
list, the loop-assigned list being rescanned), so single appends,
consing, head reads, array indexing, lengths computed once, owned
pushes and structural recursions stay silent. Fixtures/CostLint.lean
carries a must-warn and a near-miss case per pattern.

## Sweep (2026-12, this implementation)

`leanto gen --to ts` over `Fixtures` (which imports `Examples`),
every `Examples.*` module, `apps/billing` (`Billing`), `apps/refund`
(`Refund`), `apps/consent`'s core (`Examples.Consent`) and the
standalone fixture modules gave 34 hits in Fixtures+Examples and 2 in
billing, 0 elsewhere. Every hit was audited: all are deliberate
constructions (the aliasing/shared/benchmark/fuzz fixtures exist to
exercise exactly these shapes, replayed at small `n`) or bounded
showcase code (`Examples.Money.digits`/`groupThousands` and
`Billing.groupDigits` work on digit lists; `Billing.Account.renew`
appends ≤ 2 actions per fuel-bounded period; `Examples.Raft.mergeEntries`
truncates a log). Each carries a `@[leanto_cost_lint]` opt-out with its
reason at the declaration; none was loosened away, and no Lean source
was rewritten for the lint.
