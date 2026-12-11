# Typed exports: a local RPC interface for generated code

Status: design (0.8 work). Not a Spec: nothing here changes `Specs/` or the
promise. It proposes a new attribute, a generated interface per language,
and a wire protocol; nothing is built yet.

## The problem

Generated code is called today by importing its functions. Calling it from
another process (an editor, a service, a shell script, a model) means
writing the glue by hand: pick the API JSON codecs, decode, call, encode,
and invent a protocol. Every user writes that glue differently, in every
language, and none of it is checked against the Lean signature.

The goal is to call a leanto module the way one calls a local service, with
three properties:

1. **Typed.** A caller sees ordinary typed methods. There is no
   `call("name", json)` in any public API. A wrong argument type is a
   compile or type-check error.
2. **Transport-independent.** The same interface runs in process (a direct
   call, no encoding) or over a pipe (an RPC stub), and the caller's code is
   identical, so tests run in process and deployments run out of process.
3. **Contracted.** An export carries its invariants and says how strongly
   each guarantee is established (proved, tested-only, unspecified).

## What gets exported

`@[leanto_export]` on a `@[leanto]` function marks it as part of the
module's service. Nothing is exported by default, so helpers stay private.

An export is **refused, with a located reason**, when a parameter or result
type has no API codec (closures, for example), when it is not first-order,
or when its contract (below) cannot be translated. An export is never
emitted with a check silently dropped.

## The generated interface

Per module, leanto generates an interface from the export signatures, using
the module's real generated types:

| Language | Shape |
|---|---|
| TypeScript | `interface Billing { renew(a: Account, acts: Action[], n: bigint): [Account, Action[]] }` |
| Python | a `typing.Protocol` |
| Ruby | a class, with signatures in the existing `sig/` RBS |
| Java | an `interface` |
| Go | an `interface` |
| Rust | a `trait` |

Two implementations of each interface are generated:

- `Billing.local()` calls the generated functions directly, with no
  encoding.
- `Billing.spawn(cmd)` / `Billing.connect(stream)` is a stub that encodes
  the typed arguments with the API codecs, sends one request, and decodes
  the typed result.

Sync or async: Python, Ruby, Go, Java and Rust block in the stub. TypeScript
cannot block on a pipe, so its interface returns `Promise` and `local()`
returns resolved promises. **Open question**, below.

## The wire

JSON-RPC 2.0, one message per line, over stdio. `<module> serve` runs the
loop. Requests carry an id, so a client may pipeline.

- Leanto functions are pure, so there are no sessions. A state machine
  (`apps/consent`) passes its state in and out of each call.
- A `DecodeError` (it already carries the path) is "invalid params", with
  the path and the violated invariant in the message.
- A refused or limit-exceeded call is a typed error the interface declares.
- Dispatch, name to decode-call-encode, exists only inside `serve` and the
  stub. It is generated from the same signature list as the interface, so
  the two cannot drift. It is not public API.

The only dynamic users are the shell (below) and any adapter (an MCP server
over the same table is small, and is left for after the core).

## The shell

The generated executable, per language packaged the local way (a `bin` entry
in `package.json`, a `[project.scripts]` entry, an `exe/` script, a
`cmd/<name>/main.go`, a `main` class, a `bin` target):

```
billing list                     # exports and their signatures
billing schema <fn>              # argument and result types
billing call <fn> [<json>|-]     # one call; JSON in, one JSON line out
billing serve                    # the JSON-RPC loop
```

`call` and `leanto eval` print the same line for the same arguments, which is
what the conformance lane uses.

## The contract

An export's contract has three layers.

1. **Preconditions are the argument types.** Refined types (`{ n // n > 0 }`,
   `Fin`, structures with proof fields) appear in the interface as the
   constructor-checked types, so a caller cannot build an invalid argument,
   in process or on the wire. On the wire, the server's decode runs the same
   check and returns "invalid params" naming the path and the invariant.
   This is the checking leanto already does at the boundary.
2. **Postconditions are what the function guarantees.** What the result type
   carries is part of the type. A richer guarantee (a balance never goes
   negative) names a spec in `Specs/`. The generated interface's doc comment,
   and a `contract` entry in `list`/`schema`, say whether each guarantee is
   **proved**, **tested-only** or **unspecified**, as `leanto check` reports
   it.
3. **State-machine invariants** (the `.invariant` declarations `explore`
   uses) attach to exports that step a machine; every call preserves them,
   and the spec says so.

Rules kept from the rest of leanto:

- A contract that cannot be translated (an undecidable precondition, a
  refinement with no codec) is refused, never dropped.
- Runtime checks only re-verify what the types carry. The conformance lane
  does not approve a contract; Lean's own execution and the proofs do.
- `Specs/` stays human-owned. An export may reference a spec; a model may not
  add or weaken one to make an export pass.

## Limits

`Nat` is a bignum, so a request can ask for unbounded work or send an
unbounded number. `serve` has a request size cap and a per-call timeout (the
`leanto vectors --timeout` mechanism), both configurable, and a call that
exceeds either returns the typed limit error. `call` takes the same flags.

## Tests

- **Conformance:** one request file (typed calls, drawn as `leanto vectors`
  draws them) runs through `local()`, through the stub and `serve`, and
  through `leanto eval`. All three outputs must be byte-equal, per language.
  Expected values come from Lean.
- **Refusals:** a fixture per refusal (no codec, closure, untranslatable
  contract) with the exact message, in the errors lane.
- **Contract:** a fixture whose invariant is violated by a request must
  return "invalid params" and never reach the function (a counter in the
  function proves it); a fixture per state (proved, tested-only,
  unspecified) checks what `list` prints.
- **Limits:** an oversized request and a non-terminating call return their
  typed errors, and the server keeps serving the next request.
- **No drift:** the interface, stub and dispatch table are generated from one
  signature list; a test edits an export's type and checks all three change.

## Plan

1. M0: `@[leanto_export]`, the signature list in the IR dump, the refusals.
2. M1: TypeScript and Python, `local()`, stub, `serve`, `call`, with the
   conformance lane. These two first, because their packaging is simplest.
3. M2: Ruby, Go, Java, Rust.
4. M3: contract entries in `list`/`schema` from `leanto check`.
5. Swift and C# (0.8 backends) get it from their first milestone.
6. Later: an MCP adapter over the same table.

## Open questions

- **Sync or async in TypeScript.** Always-async makes `local()` slightly
  slower and noisier; a second, synchronous `local()` interface avoids that
  at the cost of two interfaces.
- **Must an export name a spec?** Allowing an unspecified export, shown as
  "unspecified", is the lenient default; a `--require-spec` mode for CI would
  reject them.
- **Where the stub lives.** In the generated module (self-contained) or in
  the runtime package (smaller generated code, version coupling, which the
  runtime already has).
- **Versioning the wire.** Whether `serve` advertises the leanto and module
  versions in a handshake line, so a stub refuses a mismatched server.
