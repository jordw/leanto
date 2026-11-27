# leanto

**Lean, to TypeScript. Lean, to Ruby. Lean, to Python.**

leanto is a code generator for the Lean programming language. You write your
app's logic in Lean, prove what matters about it, and leanto generates
readable TypeScript, Ruby and Python that does exactly the same thing. Your app
(Rails, a TS frontend, a Python service) becomes a thin shell around it.

It is designed for repos where an agent writes most of the Lean and humans
review the specs.

> Status: early. Nothing generates code yet.

See [plan.md](plan.md) for the architecture, decisions and milestones.

## Development

The Lean toolchain runs in Docker, so nothing needs installing on the host:

```sh
bin/dev lake build
bin/dev lake exe leanto list Examples.Billing
```

## Roadmap

| Milestone | Scope |
|---|---|
| M0 | `@[leanto]` attribute, LCNF → core IR for a tiny subset, `--dump-ir` snapshots |
| M1 | Types and JSON codecs in TS, Ruby and Python |
| M2 | Pure functions; shared conformance vectors in vitest, pytest, Minitest |
| M3 | `Except` and `Id` do-blocks lowered to loops |
| M4 | `Step` workflows (effects as data) with interpreters |
| M5 | Spec/proof checks, axiom checks, schema checks, replay |
