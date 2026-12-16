# The provable subset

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
  promise to prove. It still compiles (if leanto translates it at all) and is
  labelled as before, tested against Lean's conformance vectors. The reason
  names the construct, where it is, and what to write instead. Two kinds:
  **by design** (generic code, functions as values, effects, `partial`), and
  **not supported yet** (constructs `gen` refuses today; they move in when
  leanto translates them).

Being in the subset is not a proof. No label changes because of it, and
`--require-proved` still refuses every function that is not proved end to
end; it only says which kind of reason each refusal has.

## The rules

A function is in the subset when its own signature and body follow the rules
below, **and every function and type of your code it uses is in the subset
too** (where clauses, `let rec`, helpers, the instances it uses, the types of
its values). An out callee takes its callers out, and the reason names the
chain and the root cause:

```
Shop.total out: calls Shop.helper → Shop.applyTwice, which is outside the provable subset:
  Shop.lean:12:1: parameter f is or holds a function (Nat → Nat) (function value): pass or store
  an inductive of the cases and a function that interprets it, or call the function by name
```

"Your code" is every declaration outside Lean's library (`Init`, `Std`,
`Lean`, `Lake`) and leanto's own (`Leanto`).

### In

**Types**, in parameters, results and your types' fields:

| | |
|---|---|
| numbers | `Nat`, `Int`, `UInt8`..`UInt64`, `Int8`..`Int64`, `Float` |
| scalars | `Bool`, `String`, `Char`, `Unit`, `Ordering` |
| refinements | `Fin n`, `Vector α n`, `{ x : α // p x }`, leanto's `Nat53`/`Int53` (the proof part is erased; a proved result carries the range as a hypothesis) |
| library containers | `Option`, `Except ε`, pairs, `List`, `Array`, `ByteArray`, `Std.HashMap`, `Std.TreeMap`, `Std.HashSet`, `Std.TreeSet`, leanto's `Step` and `Workflow` (workflows), each at types of this table |
| your types | structures and inductives with no parameters: enums, records, sums, recursive, mutual and nested (`children : List Tree`) |
| aliases | `abbrev Money := Int`, `def Cents := Nat`: judged by what they unfold to |
| proofs | arguments and fields that are proofs (`(h : i < xs.size)`) are erased and never count |

Any other library type in a signature or a field is out (`String.Iterator`,
`Substring`, `Std.Iter`); inside a body, library values of any type are in,
used at concrete types (below).

**Code**: `match`, `if`, `let`, `have`, `do` blocks with `let mut`, `for`
loops over lists, arrays and ranges, `return`, `break`, `continue`;
structural recursion and recursion Lean proves terminating (`termination_by`,
`decreasing_by`), mutual recursion included; library functions, generic ones
too, used at concrete types (`List.foldl`, `Std.HashMap.insert`,
`s.takeWhile Char.isDigit`); a lambda written in place as an argument
(`xs.map (fun x => x + 1)`, `xs.all (· > 0)`), or a named function or partial
application in the same place (`xs.map digitVal`, `xs.map (scale 3)`); a
local function (`let sq := fun x => x * x`) that is only called or passed in
place; your instances (`instance : BEq Shape`, `deriving BEq, Ord`) and named
instance values (`def ciBEq : BEq Char := ...`) at your types.

**Monads**: `Id` (`Id.run do`), `Option` and `Except ε`.

### Out, by design

| construct | why | instead |
|---|---|---|
| a type parameter (`{α : Type}`, an auto-bound `α`), in a function or in a private helper used only at one type | generic code: the proofs and the denotation are stated at concrete types, and the IR keeps a generic function generic | make it concrete: one copy per type you use |
| a type-class parameter (`[Ord α]`, `[inst : BEq Nat]`) | polymorphic over a class | make it concrete; call the instance you mean |
| a parameter of function type (`(f : Nat → Nat)`) | a function as a value | an inductive of the cases and a function that interprets it (below) |
| a function stored in data: a field `run : Nat → Nat`, a `List (Nat → Nat)`, a library call whose result holds a function (`foldl` with a function accumulator, `if` or `match` choosing a function) | a function as a value | the same |
| your own type with a type parameter (`structure Box (α : Type)`) | generic | concrete types |
| your own type with a value parameter or an index (`structure Sized (n : Nat)`, `inductive Vec : Nat → Type`) | a type that depends on a value (leanto refuses it) | a field holding the value, and a check |
| `USize`, `ISize` | the platform's width | `UInt64`, `Int64` |
| `Float32` | leanto's floats are binary64 (it refuses `Float32`) | `Float` |
| `IO`, `EIO`, `BaseIO`, `ST`, `EST`, `EStateM`, `IO.Ref`, `ST.Ref`, `Task`, `Thunk`, `FloatArray` | effects and runtime types (leanto refuses them) | keep effects in the host; pass their results in |
| `Subarray` in a signature or a field | a view into an array, not a value | the `Array` and the bounds |
| monads other than the three above: `ReaderT`, `ExceptT` (`ExceptT ε (StateM σ)` included), `OptionT`, `StateRefT`, the CPS transformers | a value of them is a function | pass the reader's value as a parameter; return `Except ε (α × σ)` |
| any other library type in a signature or a field | outside the table above | a type of the table |
| `partial def`, `opaque`, `unsafe`, `@[implemented_by]`, `@[extern]` | Lean proves nothing about them, or runs something other than what proofs see (leanto refuses them) | structural recursion, `termination_by`, or fuel |
| `sorry` and your own `axiom`s | (leanto refuses them) | prove it; define it |

### Out, not supported yet

`gen` refuses these today, with a located error; each is a gap in leanto,
and moves in when leanto translates it.

| construct | what gen says | instead, today |
|---|---|---|
| `while` and `repeat` loops | `` `for` over `Lean.Loop` is not supported yet `` | `for` over a range with a bound, or recursion with `termination_by` |
| `StateM σ` (`StateT σ Id`) do blocks | `unsupported expression` | a function `σ → α × σ` (or `σ → Except ε (α × σ)`) |
| `Subarray` in a body (`for x in xs[a:b]`) | `` `for` over a `Subarray` ... is not supported yet `` | `xs.extract a b`, or loop over the index range |

A `while` loop is feasible to prove: on Lean 4.36 `Lean.Loop.forIn` is
`repeatM`, not `partial`, and a counting `while` loop is proved equal to a
recursion with `termination_by` through `Lean.Loop.forIn_eq_of_monadTail`
and induction on the measure, with the standard axioms only
(docs/spikes/provable-subset/WhileLoop.lean). When lowering translates
`while`, it moves in; a `while` with no termination argument then stays
tested only, like any function whose proof is not found.

### What the check does not see

Some code is refused by `gen` outright whatever the subset says
(docs/limitations.md): hash-map iteration order (`HashMap.toList` used in
order), a non-value `BEq` on map keys, and other library functions leanto
does not translate. `leanto list --subset` reads the source only and does not
lower it, so it can answer `in` for such a function; the `@[leanto]` check
(`lake build`), `leanto gen` and `leanto dump-ir` report those, with their
location. `gen --validate` only ever classifies functions it translated.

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
rule): store the `Adjust`, not the function. It is also what a state
machine's events usually want to be.

**A `StateM` block turned into a function of the state.**

```lean
-- out (not supported yet)
def tick (k : Nat) : StateM Nat Nat := do
  let s ← get; set (s + k); return s
-- in
def tick (k : Nat) (s : Nat) : Nat × Nat := (s, s + k)
```

## What you see

`leanto list --subset <Module>` (reads the source only: a few seconds, no
lowering, no proof) prints each `@[leanto]` declaration, `in` or `out` with
the location and the reason, then the count of functions:

```
Shop.total in
Shop.applyAll out: Shop.lean:12:1: parameter f is or holds a function (Nat → Nat) (function value): ...
Shop.Line (type) in
41 of 42 exported functions in the provable subset; 1 out by design, 0 not supported yet
```

`gen --validate` prints, after its summary line, how the functions it did not
prove split:

```
leanto: 1 of 6 exported functions not proved end to end (TypeScript): 1 transcription
leanto: of the 1 not proved end to end (TypeScript): 1 outside the provable subset (1 USize/ISize), 0 in the subset, not proved yet (docs/provable-subset.md)
```

`--require-proved`'s error for each function keeps its first failing link and
adds `; in the subset, not proved yet` or `; outside the provable subset:
<reason>`:

```
Validate.lean:30:1: error: --require-proved: Fixtures.Validate.bumpUSize is not proved end to end (Python):
  backend: no proof of the Python backend yet; outside the provable subset: Validate.lean:30:1: the signature uses USize ...
```
 `leanto validate` adds the same clause under each
function whose translation is not proved. The labels in generated code are
unchanged.

The rule is the same in all six languages: it reads the Lean, not a backend.
What differs per language is only which in-subset functions are proved today
(the `backend` link: Python has no backend proof yet).

## Measured (2026-12-16)

`leanto list --subset`, counting `@[leanto]` functions (tagged types are
listed, not counted):

| module | functions | in | out |
|---|---|---|---|
| Examples | 102 | **102** | 0 |
| Fixtures (imports Examples) | 962 | **860** | 102 |

Every Examples function is in: none is generic, takes a function or stores
one (an older text scan said 0 of 121; the 121 is not reproduced here, as
the scan counted differently, but its 0 is confirmed). The Fixtures
functions out, by root cause (a cause in a callee or a type counted with it):

| root cause | functions | of them through a callee or type |
|---|---|---|
| function value (a function parameter, field, or list of functions) | 48 | 29 |
| `USize`/`ISize` | 19 | 0 |
| your own generic type | 17 | 17 |
| type parameter | 16 | 5 |
| a library type outside the table (`String.Legacy.Iterator`) | 2 | 2 |

None is out as not supported yet: those constructs fail the `@[leanto]` check
at build time, so no fixture that builds has them (Fixtures.SubsetOut turns
the check off to keep them).

## How the decisions were taken

Each decision was taken from leanto's code (what lowering, the trust check
and do-notation do with the construct), and checked by a fixture: every In
row is a function of Fixtures/SubsetIn.lean that `gen` translates in all six
languages, every Out row one of Fixtures/SubsetOut.lean (tests/subset/run.sh).

1. **ByteArray: in.** Lowering reads it as `Array UInt8` (Lower/Basic.lean,
   `lowerTy`), with primitives of its own (Lower/Prims.lean).
2. **Subarray: out.** In a signature by design (a view, not a value); in a
   body, not supported yet (Lower/Do.lean refuses `for` over it).
3. **Mutual and nested inductives: in.** Lowering handles them
   (Fixtures/Trees.lean, TreeRec.lean, DeepValues.lean); structural recursion
   over them is ordinary Lean. Indexed families and value-parameterized types
   are out: lowering refuses them ("type depends on a value").
4. **Type aliases: transparent**, as in lowering (`lowerTy` unfolds a `def`
   whose value is a type).
5. **opaque, @[extern], @[implemented_by]: out**, as lowering's trust check
   (Lower/Basic.lean, `checkTrust`).
6. **A generic private helper used only at concrete types: out** (the lead's
   answer, 2026-12-16): the IR keeps it generic (`FnDecl.typeParams`), and "no
   type parameters in your code" is a rule a reader checks at a glance. One
   line to change: the `type parameter` flag in Leanto/Subset.lean,
   `checkLocal`.
7. **Workflows: in.** `start`/`resume` return `Leanto.Step σ ρ α` at your
   types (Leanto/Workflow.lean); a `Workflow` value bundles two of your
   functions, which are checked as callees.
8. **Monads: Id, Option, Except ε in; StateM out (not supported yet);
   transformer stacks out by design.** Lowering's do-notation knows `Id`,
   `Option` and `Except ε` only (`detectMonad`); a `StateM` function fails the
   `@[leanto]` check (`unsupported expression`). `ExceptT ε (StateM σ)` is out
   (the lead's answer). Each is one entry of `outConsts`.
9. **`while` and `repeat`: out, not supported yet** (above): lowering refuses
   `for` over `Lean.Loop`; the proof is feasible (the spike).
10. **Added to the In table from the code:** `Fin`, `Vector`, subtypes,
    `Nat53`/`Int53` (lowering's refinements), `Ordering`, `ByteArray`,
    `Leanto.Step`/`Workflow`; in bodies, a named function or partial
    application as an in-place argument (`xs.map digitVal`, which Examples
    use) and a local `let f := fun ...` only called or passed (do-notation's
    own join points are such lets); `Decidable` and `String.Pos` values,
    which lowering reads as `Bool` and `Nat` (derived `DecidableEq` and
    string positions).

## How the check works

`Leanto/Subset.lean` reads the elaborated environment, not the lowered IR:
the rules are about source facts that lowering erases or rewrites (instance
arguments are dropped, generic functions monomorphized at `Option`,
functions eta-expanded, `IO` and `StateM` unfolded into functions). A body is
read as lowering reads it, from its unfold equation (`getUnfoldEqnFor?`), so
a recursive call is the function's own name. Each declaration gets its own
findings (signature, body, fields) and the user declarations it uses; *out*
is then the least fixed point over that graph, and each out function's reason
follows its first out dependency to the root cause. Library calls are judged
by their result: a call whose result type holds a function is a function
value; a library type's own internals (an iterator, a searcher) are not
looked into.
