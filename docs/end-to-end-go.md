# Proved end to end for Go: representations and the plan

The Go half of [end-to-end.md](end-to-end.md): how the values of generated Go
relate to the IR's (`Leanto.IR.Eval.Val`), what the Go tree mirrors, and which
differences are carried by a proved relation instead. The template is Rust's
(`Leanto/Backend/RustAst.lean`, `RustCheck.lean`, `Correctness/Target/Rust/`).

## The rule

Generated code is a mechanical translation of the IR. Inside a function body a
value is the IR's value in the host's spelling; an idiomatic form appears only
at the API boundary (exported signatures, codecs; `tests/abi` unchanged).

## Where Go's representations differ from the IR's, and the decision for each

| IR value (`Val`) | Go (runtime/go/rt/rt.go) | decision |
|---|---|---|
| `.nat n` | `rt.Nat{small, big}`: `small` when below 2^64, else `big` (words) | **relation**, proved: `GoNat.Ok ∧ val = n` (Correctness/Runtime/Go.lean). No Go value type is an unbounded number, so this cannot be mirrored; the relation and its invariant exist already (M4). |
| `.int i` | `rt.Int{small, big}` (sign in `small` when big) | **relation**, proved: `GoInt.Ok ∧ val = i` (Go.lean). |
| `.uint w n`, `.sint w i` | `uintW`, `intW` | **mirror**: Go's fixed-width types wrap as Lean's do (H-wrap, HostGoSpec.lean). |
| `.float x` | `float64` | **mirror**: binary64 both. |
| `.bool`, `.char`, `.unit` | `bool`, `rune`, `rt.Unit{}` | **mirror**. |
| `.str s` | `string` (UTF-8 bytes) | **mirror** by encoding: a Go string in generated code is always valid UTF-8 (`rt.CheckString` on entry), so it is `s.toUTF8`. |
| `.list xs`, `.array xs` | slice `[]T`, never written except a slice nothing else holds (Own/InPlace) | **mirror**: a slice denotes the sequence of its elements, `len` its length. No cons cells: `list_cons` is the runtime's `Cons`, a new slice. |
| `.opt o` | `rt.Option[T]{value, some}` | **mirror**: `some = false` is `none` (the `value` field is not read), else `some value`. |
| `.exc e` | `rt.Except[E, A]{err, value, ok}` | **mirror**, the same way. |
| `.prod a b` | `rt.Pair[A, B]{Fst, Snd}` | **mirror**. |
| `.rec_ T "" fs` (structure) | a Go struct, the fields in order | **mirror**. Go structs are values: a copy is the value. |
| `.rec_ T c fs` (inductive) | a sealed interface, one struct per constructor; an enum-like type a struct with an unexported tag | **mirror**: the dynamic type (or the tag) is the constructor, its fields the fields. |
| `.map h`, `.tmap h` | `rt.HashMap[K, V]`, `rt.TreeMap[K, V]` (persistent: an update makes a new version) | **mirror** of the IR's handle: a new map is a new value, an old value still means the map it was (the IR's heap gives each map a fresh handle). Link 4 for maps relates the version's entries to the heap's map. |
| `.fn ps r body env` | a Go function literal | **mirror**, with one condition: Go closures share the variables they capture (Go spec, "Function literals"), the IR's copy them. The checker refuses a function literal that captures a variable the enclosing body assigns (`assign`), so the two cannot be told apart; the semantics models a closure as the IR closure of its body (as Rust's does). |
| `.index` (loop counters) | `int` | **mirror**. |
| `Nat53`/`Int53` | `uint64`/`int64` | **mirror** (as `.nat`/`.int` within their bounds). |

So every compound value mirrors the IR; only `Nat` and `Int` need a relation,
and that relation is already proved for the arithmetic core.

## Where the old printer was not a translation of the IR, and what changes

The Go printer wrote a few constructs as something other than the IR they came
from. The tree is IR-shaped, so these go:

* **Record updates.** `{ s with f := v }` was printed as a copy and assignments
  (`s2 := s; s2.F = v`), hoisted out of the expression into statements before
  it under a fresh name (`withUpdates`, `findUpdate`); and a `let` of one as
  copy-then-assign. The IR is a constructor of every field; the tree is that
  composite literal (`T{A: s.A, F: v, …}`), so the generated code changes.
  The literal `{ s with }` copying every field was printed `s`: also a
  composite literal now.
* **Statement layout** stays the printer's: an `if` whose `then` never falls
  through is followed by its `else` (Go's early-return style), an empty `then`
  is a negated condition, a trailing `continue` is dropped, a `match` on a
  list, an `Option` or an `Except` is an `if` binding the fields it reads, a
  `match` on an inductive is a (type) `switch`, a `let` of an empty value is
  `var x T`. These are spellings of the same tree node, written by the printer
  and checked by the parse-back test (below), as Rust's `if xs.is_empty()` for a
  match on a list is.

## The pieces (as Rust's)

* `Leanto/Backend/GoAst.lean`: the tree (`GExpr`, `GStmt`, `GFn`), IR-shaped,
  each primitive node tagged with the IR primitive it implements and its
  spelling (`GoE` with argument holes), and the printer. The only body path:
  the backend builds a tree from the IR and prints it; there is no other body
  printer.
* `Leanto/Backend/GoCheck.lean`: `chkFn`, the structural check of a tree
  against an IR declaration.
* `Correctness/Target/Go/{Sem,ToIR,Check}.lean`: the tree's semantics (values
  are IR values, a primitive is `evalPrim` of its tag, control flow is Go's),
  and `go_eval_eq_ir`: a checked tree evaluates exactly as its IR declaration.
* `tests/go-ast`: the printed bodies parsed back with `go/parser` and compared
  with the trees' canonical forms; the conformance vectors through the trees'
  semantics (`leanto-ir-eval --go-ast`) and through the compiled Go (lane `go`).
* `Correctness/EndToEnd/Go.lean`: `go_end_to_end`, for the functions `goE2eOk`
  (Leanto/EndToEnd/Go.lean) accepts.

Status and coverage: [end-to-end.md](end-to-end.md), "Go".
