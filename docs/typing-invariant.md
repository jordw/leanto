# One typing invariant for the IR evaluator (2026-12-16)

Every backend's link 4 needs facts about the values the IR evaluator computes
that the IR's types imply: Rust's theorems take fixed-width operands in range
(`a < 2^w`), Ruby's `UIntN`/`IntN` operands, `Nat53`/`Int53` within
`2^53 - 1`; the map links need keys of the map's key type; TypeScript's checker
needs a value to have its type's kind (a `List` is `.list`, a `UInt8` is
`.uint 8`). Typed IR satisfies these, but until a theorem says so, "proved with
no hypothesis" hides them. This is that theorem's design and state.

## The definition

`HasTy E v t` (Correctness/Eval/Typing.lean): the evaluator's value `v` is a
value of the IR type `t`, the program's type declarations read from `E`
(`Leanto.IR.Typing.Env`).

| type | values |
|---|---|
| `nat`, `index` | `.nat n` |
| `bounded false` (`Nat53`) | `.nat n`, `n ≤ max53` |
| `int` | `.int i` |
| `bounded true` (`Int53`) | `.int i`, `i.natAbs ≤ max53` |
| `uint b` | `.uint b n`, `b ∈ {8,16,32,64}`, `n < 2^b` |
| `sint b` | `.sint b i`, `b ∈ {8,16,32,64}`, `-2^(b-1) ≤ i < 2^(b-1)` |
| `float`, `bool`, `char`, `unit` | `.float x`, `.bool b`, `.char c`, `.unit` |
| `string`, `strBuf` | `.str s` |
| `list t`, `array t` | `.list xs`, `.array xs`, each element of `t` |
| `option t`, `except e a`, `prod a b` | `.opt`, `.exc`, `.prod`, the parts at their types |
| `map k v`, `tmap k v` | `.map m`, `.tmap m`: each key (`Key.toVal`) of `k`, each value of `v` |
| `named n as` | `.rec_ n c fs`: `c` a constructor of `n` (any name for a structure), each declared field present in `fs` (by name, as `fieldOf` and `match` read them) at its declared type, `n`'s parameters replaced by `as` |
| `fn ts r` | `.fn ps r body env`: `ps`'s types are `ts`, and the check accepts `body` in a context its captured `env` has (`EnvTy`) |

`EnvTy E env Γ`: the environment has the context's locals in order, each a
value of its type or `.undef` (a `declare`d local before its assignment).
A type parameter (`.var`) has no case: the theorem is stated at `t.subst σ`.
Map well-formedness is not part of `HasTy`: it is `MapsOk`
(Correctness/Eval/MapsOk.lean, the Python session's); the invariant a call
keeps is both.

## The check (decidable, per function)

`Leanto.IR.Typing.checkFn E f` (Leanto/IR/Typing.lean): every expression has a
type, every primitive gets operands of its signature (`primSig`), every
statement keeps the context typed. It does not assume lowering is well typed:
a function it rejects, or one that calls one, is not counted. The evaluator's
own changes of a value's kind are rules where they happen, and only there:

* `coerce` (a `let`, a `var`, a call's arguments, a closure's arguments, a
  body's result): `Nat` to `UIntN`/`IntN`, `Int` to `IntN`, `List` to `Array`
  and back, by the declared type's outer constructor (`coerceOk`);
* a fixed-width primitive's numeral operands (`literalsAs`), and a numeral at
  an `index` operand (an index is a `.nat`) (`litOperand`);
* a list primitive reads either sequence kind (`seqOf`) and returns the kind of
  its first sequence (`seqVal`), as the evaluator's arms do.

Constructor fields, assignments, `match` binders and every other operand take
a value of exactly their type. Type parameters are rigid. `leanto typecheck
[--verbose] <Module>` reports it per exported function.

## The theorem (to prove)

For a program `P` and `E` built from the same modules, a function `f` such
that `checkFn E g` holds for every `g` reachable from `f`, a substitution `σ`
of `f`'s type parameters, and arguments with `HasTy E aᵢ (σ pᵢ)` and
`MapsOk aᵢ`: if `evalCall P f args` returns `v`, then `HasTy E v (σ ret)`; and
every primitive the evaluation evaluates is given operands `vs` with
`HasTy E vⱼ tⱼ`, where `tⱼ` are its signature's operand types (`Sig`, the
rule `primSig` used; every operand has a type, `panic`'s message a `String`,
a `list_get_bang`'s dictionary an `Inhabited a`), or is a numeral at a fixed
width's operand (`literalsAs` re-kinds it). The parts, each merged on its own:

* (a) every primitive keeps `HasTy`: operands of its operand types give a
  result of its result type;
* (b) `evalCall` keeps it, and its primitives' operands have their types.
  The induction's own statements are public lemmas, for a backend's checker
  proof that goes by induction on the same expression: `evalExpr_hasTy` (`e`
  infers `t` in `Γ`, `EnvTy E env Γ`, `e` evaluates to `v`: `HasTy E v t`),
  and the same for a block's result and for the environment after it;
  `evalCall_hasTy` follows from them;
* (c) the lemmas backends use: a `uint b` value's range, a `sint b` value's
  range, `Nat53`/`Int53` bounds, a `List`/`Array` value's kind, a map's keys
  of its key type.

## Measured (2026-12-16)

`leanto typecheck Fixtures` (Fixtures and Examples: 961 exported functions,
about 7 seconds): **861 of 961 (89.6%)** well typed; `Examples` alone 78 of
102.

The 100 not well typed, by cause:

| functions | cause | fix |
|---|---|---|
| 75 | a `List` where an `Array` is expected, or the reverse: `#[]`, `Array.replicate` and `Array.range` lower to `list_nil`, `list_replicate`, `list_range`, whose arms return `.list`; `coerce` repairs that only at a `let`, a call or a return, not in a constructor's field, an operand, or a pair inside a returned value | lowering: `array_empty` for `#[]`, an Array primitive (or a conversion) for a list result at an Array type |
| 11 | a `Nat` numeral at an `Int` operand (`int_le x 0`, `i53_lit`): `intOf` reads the `.nat` as it is | lowering: `int_of_nat (lit n)`, or an Int literal |
| 5 | a numeral at a fixed width where nothing converts it (a fold's initial value, `headD`'s default) | lowering: `uintN_of_nat (lit n)` |
| 3 | a generic `Inhabited` instance argument | the check (to do) |
| 6 | single cases: `option_none` with no expected type, a list literal of numerals at `List UInt64`, `option_map` of a non-option | |

No `match` binder is untyped: its type follows from the scrutinee's type and
the declarations, and the evaluator binds what `ctorOf` gives.
