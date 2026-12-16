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
A map at a map type is well formed (`Std.HashMap.Raw.WF`), as `MapsOk`
(Correctness/Eval/MapsOk.lean) also says: a closure a primitive applies gets
typed arguments, and its map operations need them well formed.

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

## The theorem (proved)

The check the pipeline runs is `Leanto.EndToEnd.typeOk p E f`: every function a
call of `f` can reach (`reach`) is in the program and passes `checkFn` against
`E` restricted to them (`typedEnv`). `leanto typecheck` counts with it.

* (a) `evalPrim_hasTy` (Correctness/Eval/TypingPrims.lean): operands of a
  signature's types (`ArgTy`: a value of the type, or a numeral at a fixed
  width's operand) give a result of its result type. Tree maps are refused by
  the check, and a map rule carries `keyTy` of its key type.
* (b) `evalCall_hasTy` (Correctness/Eval/TypingEval.lean): if `typeOk p E f`,
  `p.fns[f]? = some dec`, and the arguments are of `dec`'s parameter types at
  an instance `ρ`, a returned value is of `dec.ret` at `ρ`. One induction on the
  depth index (`evalTy`) over the eight evaluation functions; its steps are
  public: `evalExpr_hasTy`, `evalOperands_argTy` (the operands a primitive
  receives are `ArgTy` of its signature's instance), `execBlock_flowTy`,
  `execStmt_stmtTy` (`let`/`var`/`declare` extend the environment, assignments
  and a `match`'s binders keep it typed), `applyVal_hasTy`, `callFn_hasTy`. The
  hypotheses are `FnsOk E` (every function of `E` checks: `Env.fnsOk`) and
  `ProgOk E p` (the program runs those functions), both from `typeOk`.
* (c) Correctness/Eval/TypingFamilies.lean: `uint_range`, `sint_range`,
  `argTy_uint`/`argTy_sint`, `n53_bound`, `i53_bound`, the kind of each type
  (`list_kind`, `array_kind`, ...), `map_keys` and `map_key_lookup`.

Axioms: propext, Classical.choice, Quot.sound. The Typing* files check in
about 62 s.

## Measured (2026-12-16)

`leanto typecheck Fixtures` (Fixtures and Examples: 961 exported functions,
about 7 seconds): **861 of 961 (89.6%)** well typed at the design; after the
check grew the conditions the proof needs (tree maps refused, scalar and pair
map keys only, `Int{b}` literals in range, a call re-checked at its final
instantiation), 856 on the seq-kinds IR and 813 on the plain IR. The table
below is the design's.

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
