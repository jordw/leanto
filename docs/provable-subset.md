# The provable subset

Status: **draft** (2026-12-16). The rules below are what `leanto list --subset`
checks (Leanto/Subset.lean); the decisions and open questions at the end say
where they came from.

leanto translates more Lean than it can prove. `gen --validate` labels every
exported function `proved end to end`, `proved end to end under the
transcription hypothesis`, `translation proved` or `translation tested only`
([end-to-end.md](end-to-end.md)). The *provable subset* says, before any of
that runs, which functions leanto **means** to prove: the Lean that critical
logic and state machines are written in. It is a rule about your source, so
you can predict it by reading your Lean:

* **In the subset and proved**: nothing to do.
* **In the subset, not proved yet**: a gap in leanto, not in your code. The
  reason names the first link of the chain that fails (`transcription`,
  `hypothesis`, `target`, `runtime`, `passes`, `backend`); report it if it
  blocks you.
* **Outside the provable subset**: your code uses something leanto does not
  promise to prove. It still compiles and is labelled as before (tested
  against Lean's conformance vectors). The reason names the construct, where
  it is, and what to write instead.

Being in the subset is not a proof. No label changes because of it, and
`--require-proved` still refuses every function that is not proved end to
end; it only says which of the two kinds of reason each refusal is.

## The rules

A function is in the subset when its own signature and body follow the rules
below, **and every function of your code it calls is in the subset too**
(where clauses, `let rec`, helpers, the instances it uses). An out callee
takes its callers out, and the reason names the callee and the root cause:
`calls Billing.applyAll, which is outside the provable subset: parameter f is
a function`.

"Your code" is every declaration outside Lean's library (`Init`, `Std`,
`Lean`, `Lake`) and leanto's own (`Leanto`): the same line leanto draws when
it decides what to generate.

### In

**Types**, in parameters, results and your types' fields:

| | |
|---|---|
| numbers | `Nat`, `Int`, `UInt8`..`UInt64`, `Int8`..`Int64`, `Float` |
| scalars | `Bool`, `String`, `Char`, `Unit` |
| refinements | `Fin n`, `Vector α n`, `{ x : α // p x }`, leanto's `Nat53`/`Int53` (the proof part is erased; proved results carry the range hypothesis) |
| library containers | `Option`, `Except ε`, pairs, `List`, `Array`, `ByteArray`, `Std.HashMap`, `Std.TreeMap`, `Std.HashSet`, `Std.TreeSet`, `Ordering`, leanto's `Step` (workflows), each at types of this table |
| your types | structures and inductives with no parameters: enums, records, sums, recursive, mutual and nested (`children : List Tree`) |
| aliases | `abbrev Money := Int` and `def Money := Int`: judged by what they unfold to |
| proofs | arguments and fields that are proofs (`(h : i < xs.size)`) are erased and never count |

**Code**: `match`, `if`, `let`, `have`, `do` blocks with `let mut`, `for`
loops over lists, arrays and ranges, `return`, `break`, `continue`; structural recursion and recursion Lean proves terminating
(`termination_by`, `decreasing_by`), mutual recursion included; library
functions, generic ones too, used at concrete types (`List.foldl`,
`Std.HashMap.insert`, `xs.map`); a lambda written in place as an argument
(`xs.map (fun x => x + 1)`, `xs.all (· > 0)`), or a named function or partial
application in the same place (`xs.map digitVal`, `xs.map (scale 3)`); a
local function (`let f := fun x => ...`) that is only called or passed in
place; your instances (`instance : BEq Key`, `deriving Ord`) at your types.

**Monads**: `Id` (`Id.run do`), `Option`, `Except ε`, and `StateM σ`
(`StateT σ Id`).

### Out

| construct | why | instead |
|---|---|---|
| a type parameter (`{α : Type}`, auto-bound `α`) | generic code: the proofs and the denotation are stated at concrete types | make it concrete; one copy per type you use |
| a type-class parameter (`[Ord α]`, `[inst : BEq Nat]`) | polymorphic over a class | make it concrete, call the instance's function directly |
| a parameter of function type (`(f : Nat → Nat)`) | a function as a value | an inductive of the cases, and a function that interprets it (below) |
| a function stored in data (a field `f : Nat → Nat`, a `List (Nat → Nat)`, a `Prod` with a function) | a function as a value | the same |
| a function as a result, chosen by `if`/`match`, or folded over (`ite` at a function type, `foldl` with a function accumulator) | a function as a value | the same |
| your own type with a type parameter (`structure Box (α : Type)`) | generic | concrete types |
| your own type with a value parameter or index (`structure Sized (n : Nat)`, `inductive Vec : Nat → Type`) | dependent types (leanto refuses them anyway) | a field holding the value, and a check |
| `USize`, `ISize` | platform-dependent width | `UInt64`, `Int64` |
| `Float32`, `FloatArray`, `Thunk`, `Task`, `IO`, `ST`, `EIO`, `BaseIO`, `EStateM`, `IO.Ref`, `ST.Ref` | effects and runtime types (leanto refuses them anyway) | keep effects in the host; `Float`, `Array Float` |
| `Subarray` in a signature or field | a view, not a value | `Array` and the bounds |
| monads other than the four above: `ReaderT`, `StateT σ m` with `m ≠ Id`, `ExceptT`, `OptionT`, `StateRefT` | a value of these is a function | pass the reader's value as a parameter; return `Except ε (α × σ)` |
| `while` and `repeat` loops | built on Lean's `Loop`, a `partial` function: Lean proves nothing about them | `for` over a range with a bound, or recursion with `termination_by` |
| `partial def`, `opaque`, `unsafe`, `@[implemented_by]`, `@[extern]` | Lean proves nothing about them (leanto refuses them anyway) | structural recursion, `termination_by`, or fuel |
| `sorry` and your own `axiom`s | (leanto refuses them anyway) | prove it |

Some code is refused by `gen` outright, with a located error, whatever the
subset says (docs/limitations.md): hash-map iteration order, a non-value `BEq`
on map keys, the dependent types and effect types above. The subset does not
re-check those: a refused function is not generated, so it is not labelled.

## Rewriting the common out cases

**A generic function made concrete.** One copy per type the code uses:

```lean
-- out: a type parameter
def lastOr {α} (xs : List α) (d : α) : α := xs.getLastD d
-- in
def lastOrNat (xs : List Nat) (d : Nat) : Nat := xs.getLastD d
```

A generic *library* function is fine: `xs.getLastD d` at `List Nat` is in.

**A function parameter turned into an inductive of the cases.** Name each
function the callers pass, and interpret the name:

```lean
-- out: f is a function
def applyAll (f : Nat → Nat) (xs : List Nat) : List Nat := xs.map f
def bump (xs : List Nat) := applyAll (· + 1) xs

-- in
inductive Adjust where
  | add (n : Nat)
  | scale (n : Nat)
def Adjust.run : Adjust → Nat → Nat
  | .add n, x => x + n
  | .scale n, x => x * n
def applyAll (a : Adjust) (xs : List Nat) : List Nat := xs.map (fun x => a.run x)
def bump (xs : List Nat) := applyAll (.add 1) xs
```

The same works for a function stored in a structure (a handler, a pricing
rule): store the `Adjust`, not the function. This is also what a state
machine's events usually want to be.

## What you see

`leanto list --subset <Module>` (no lowering, no proof: seconds) prints, for
each exported function, `in` or `out` with the location and the reason:

```
Billing.total in
Billing.applyAll out: Billing.lean:12:5: parameter f : Nat → Nat is a function (a function parameter): pass an inductive of the cases instead
Billing.bump out: Billing.lean:14:5: calls Billing.applyAll, which is outside the provable subset: ...
```

`gen --validate` adds, after its summary line, how the functions it did not
prove split: `outside the provable subset` with their reasons, and `in the
subset, not proved yet` with their first failing link. `leanto validate` and
`--require-proved`'s errors say the same per function. Labels in the
generated code are unchanged.

## Decisions (draft): how each was decided

Each decision below was taken from leanto's code (what lowering, the
denotation and the checkers do with the construct), not from what is proved
today.

1. **ByteArray: in.** Lowering reads it as `Array UInt8` (Lower/Basic.lean,
   `lowerTy`), with its own primitives (`ByteArray.foldl`, `size`,
   Lower/Prims.lean). It is a concrete value type like `Array UInt8`.
2. **Subarray: in a body, in (a library value used at a concrete type); in a
   signature or field, out.** Lowering refuses `for` over `arr[a:b]` with "not
   supported yet" (Lower/Do.lean): a gap, so in the subset. As a parameter or
   field it is a view whose host representation is not a value of the table.
3. **Mutual and nested inductives: in.** Lowering handles them
   (Lower/Expr.lean, `casesOn` "including nested/mutual inductives";
   Fixtures/Trees.lean, TreeRec.lean, DeepValues.lean), and structural
   recursion over them is ordinary Lean. Indexed families are out (lowering
   refuses them: "indexed inductive ... is not supported").
4. **Type aliases: transparent.** Lowering unfolds a `def` whose value is a
   type (Lower/Basic.lean, `lowerTy`, `defnInfo`); the check judges the
   unfolding, so `def Money := Int` is in and `abbrev Handler := Nat → Nat`
   is a function type.
5. **opaque, @[extern], @[implemented_by]: out.** Lowering's trust check
   refuses them in a function and everything it reaches (Lower/Basic.lean,
   `checkTrust`): Lean runs one thing, proofs see another, or nothing.
6. **A generic private helper used only at concrete types: out**
   (recommended; question 1). The IR keeps it generic (`FnDecl.typeParams`;
   lowering monomorphizes only at `Option` arguments, `_boxed`), so its proof
   would be a generic one; and "no type parameters in your code" is a rule a
   reader checks at a glance, where "private and only used at concrete types"
   needs every caller.
7. **Workflows: in.** `start`/`resume` return `Leanto.Step σ ρ α` at your
   concrete types, a plain data type (Leanto/Workflow.lean). The `Workflow`
   structure itself stores functions, but it is Lean-only (not exported).
8. **Monads: Id, Option, Except ε and StateM σ in; the rest out.** Lowering's
   do-notation knows `Id`, `Option` and `Except ε` (`detectMonad`); `StateM`
   is in by the brief, so state code leanto does not lower yet is a gap.
   Transformer stacks (`ExceptT ε (StateM σ)`, `ReaderT`) are out: a value of
   them is a function, and each has a direct rewrite (question 2).
9. **Added to the brief's IN list, from the code:** `Fin`, `Vector`,
   subtypes, `Nat53`/`Int53` (lowering's refinements, erased to their base
   type with the range kept as a hypothesis), `Ordering` (what `compare`
   returns), `ByteArray`, `Leanto.Step`; a named function or partial
   application as an in-place argument (`xs.map digitVal`: the same as
   `fun x => digitVal x`; Examples use it); a local `let f := fun ...` used
   only by calls (do-notation's own join points are such lets, so excluding
   them would exclude ordinary `do` code); proof arguments.
10. **Value-parameterized types (`structure Sized (n : Nat)`): out**, with
    indexed families: lowering refuses both ("type depends on a value").

## Open questions for the lead

1. A generic *private* helper only ever used at concrete types: out
   (recommended, for a rule users can read at a glance), or in (a gap: leanto
   could monomorphize it)?
2. `ExceptT ε (StateM σ)` is a common state-machine shape. Out (recommended
   for now: rewrite as `StateM σ (Except ε α)` or `σ → Except ε (α × σ)`), or
   in as a fifth monad?
3. `Subarray` in a signature: out (recommended), or in (as `Array` plus bounds)?
