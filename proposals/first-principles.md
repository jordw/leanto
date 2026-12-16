# A small core, with the proof built during translation

Status: a design to discuss (2026-12-16). Nothing here is built, except one
check: [docs/spikes/first-principles/Core.lean](../docs/spikes/first-principles/Core.lean).

## The idea

Today leanto translates a function, prints the result back as Lean, and asks
Lean's automation to rediscover that the two are equal. When their shapes
differ, it often can't. That step is the first blocker for 14 of the 28 core
app functions not yet proved in Java (in a few, because it doesn't support
something the function calls).

Instead, translate and prove in the same step. Each Lean construct gets one
rule that produces both the core code and the proof that it means the same.
The proofs compose the way the code does, so there is nothing to rediscover.
CakeML's translator from HOL to ML works this way.

**The check.** The original `Paxos.pickValue`, whose shape the current
automation can't prove, is proved against a 6-form core language by applying
one rule per construct. Standard axioms only; Lean checks it in about a second.
Both the core code and the proof were written by hand. The design depends on
generating them, and that is the first thing to test.

## The pieces

```
Lean function ──translate + prove──▶ Core ──proved once──▶ loops ──print──▶ TS, Go, …
```

**1. Core: eight forms.** Variable, literal, `let`, call, operation, build a
value, branch on a value, read a field. No function values, no assignment and
no loops. Today's internal language has 18 forms, including all three.

**2. Inline functions disappear.** `xs.map (fun x => …)` becomes its own small
recursive function with the body written in and captured variables passed as
arguments. So the differences in how languages capture variables stop mattering.

**3. 30 to 40 operations.** Number arithmetic and comparison, string basics,
array empty/size/read/write/push, map empty/look up/insert/remove. Everything
else (`filter`, `find`, `sort`, …) is Lean code that goes through the same
translator. Where the obvious definition would overflow the stack on a long
list, use the tail-recursive version Lean's library already proves equal.

**4. One step to loops, proved once.** A function that ends by calling itself
becomes a loop. This is the only transformation, and all six languages share it.

**5. Thin printers.** Each language supplies a template for each form and each
operation, how values are represented, and a proof per operation.

## What "proved" would say

For every input, the generated program returns the value the Lean function
returns. That is stronger than today's statement, which only covers runs that
return. It still assumes enough stack and memory.

**Still trusted:** Lean's kernel, our description of how each language behaves,
and the step from a template to text. The last one matters more than it does
today: thinner printers mean less proof about each language's own constructs.
Running every fixture in the real languages stays the check on it.

## What we keep, and what goes

| Keep | Replace, if this wins |
|---|---|
| Runtime functions and their proofs, for the operations that stay | Printing back to Lean and searching for a proof |
| The descriptions of how each language behaves, where they still apply | The IR evaluator and the proofs about it |
| Every fixture, expected value and test | The type-matching proof: types are known when the rule is applied |
| The example apps, their specs and proofs | In-place update and ownership passes, at first |

## Three decisions for you

**1. Code that can panic, such as `xs[i]!`.** Raft and Paxos both do this.
*Recommended:* allow it. The proof then says "returns Lean's value, or stops
with a panic", and the report names the functions where that applies. Functions
with no panic get the full statement.

**2. Going through a hash map's entries.** The order depends on Lean's internal
layout, which we currently have to copy. *Recommended:* refuse it, and use a
sorted map when order matters. Cart, Raft, RaftKit and Paxos only create, look
up and insert. ORSet would need changing.

**3. Lists as linked lists in all six languages**, as in TS, Ruby and Python
today. *Recommended:* yes for the trial, since it makes the proofs simplest.
Looking up by position is slower, so use `Array` for that.

## What could sink it

- **Speed.** Without in-place updates, every array write copies the array. Fine
  for small state, bad for building large arrays. A proved in-place step could
  come later, but it is real work.
- **Rust.** Linked lists and copying fit Rust worst, and the trial below leaves
  Rust out. So before deciding, hand-write one function's Rust output and time it.
- **Recursion.** Rules for structural recursion are straightforward. Functions
  with `termination_by` need Lean's generated induction principle, which hasn't
  been tested here.
- **The awkward cases.** The current translator is over 6,000 lines, partly
  because real Lean code has many forms. Some of that will come back.

## The trial

Cart and Paxos, in TS and Go, next to the current compiler. `main` doesn't change.

1. **Generate the proof.** The translator produces the core code and proof for
   the original `pickValue`, with no help. *If this fails, stop.*
2. **All of Cart and Paxos** to Core, with proofs, from unmodified source.
3. **TS and Go output**, passing the existing tests for both apps.
4. **Compare** with the current compiler, and time the Rust sample.

**Switch if all of these hold:**
- every function in both apps is proved in both languages, with no assumption
  beyond the trusted list above;
- no proof was written by hand for an app's own function;
- generating and checking Paxos takes under a minute;
- output is at most 1.5x slower overall, and nothing is 10x slower;
- you're happy to read the generated code.

If only step 1 works, it is still worth having: the same method could replace
today's proof search for the current internal language.
