# Kani proofs of the Rust runtime's arithmetic islands

`tests/kani/` verifies the safe, dependency-free integer arithmetic of the Rust
runtime (`runtime/rs/rt.rs`, the `Nat53`/`Int53` section, lines 2382–2473) with
[Kani](https://model-checking.github.io/kani/) 0.68.0, a model checker (CBMC
underneath). A harness is a proof over its input range, or Kani reports a
counterexample and the run fails. It is not a test: no sampled input is claimed
to stand for the rest.

Run by `slow.yml`'s job `kani` (nightly, and `what=kani`/`all`), not by
`test.yml` or `bin/test`: it takes minutes, and the per-push check must stay
about a minute (CONTRIBUTING.md, "CI").

## The two lists

`run.sh` runs the harnesses in two lists, one name per line:

- **`proved.txt`** (19 harnesses): every one must verify. A failure, a timeout
  or a compile error fails the run.
- **`open.txt`** (10 harnesses): division and remainder, the Euclidean part of
  `Int` and `Nat` `/` and `%`. They are not proved yet (see "Open"). They run
  together under a budget (`run.sh 1800`: 30 minutes, as CI does). A
  counterexample fails the run; a harness with no verdict when the budget ends
  is reported as *not finished*, never as proved.

## What is proved

The harnesses are in `src/proofs.rs`. Each spec is Lean's meaning of the
operation, written from its definition and not from the code:

- `Nat` `+`, `*` are exact; `-` truncates at zero.
- `Int` `+`, `-`, `*`, `-x` are exact.
- `Nat53`/`Int53` results saturate at the bound: `Nat53.ofNat` caps at `2^53 − 1`,
  `Int53.ofInt` clamps to `±(2^53 − 1)` (`Leanto/Bounded.lean`).

Two families, each over every input the type admits:

| family | inputs | why |
|---|---|---|
| `in_range` | `Nat53` ≤ 2^53−1; `Int53` with `|x|` ≤ 2^53−1 | the type's invariant, the only assumption (the task's brief) |
| `any_input` | every `u64` / `i64` | the runtime documents that a host can pass values past the bound: each operation computes Lean's definition on the values as given, exactly, and saturates the result (`rt.rs`, the comment above `MAX53`) |

| harness | spec | list |
|---|---|---|
| `max53_is_two_to_the_53_minus_1` | `MAX53 = 2^53 − 1` | proved |
| `in_range::nat53_{add,sub,mul}` | `add_n53`, `sub_n53`, `mul_n53` on `Nat53` values | proved |
| `in_range::int53_{add,sub,mul,neg}` | `add_i53`, `sub_i53`, `mul_i53`, `neg_i53`: exact, then saturated | proved |
| `in_range::conv_n53_to_i53`, `in_range::conv_i53_to_n53` | `Nat53.toInt53`, `Int53.toNat53` (negatives are zero) | proved |
| `any_input::nat53_{add,sub,mul}`, `any_input::int53_{add,sub,mul,neg}` | the same over every `u64`/`i64`, saturated | proved |
| `any_input::conv_n53_to_i53`, `any_input::conv_i53_to_n53` | the conversions over every `u64`/`i64` | proved |
| `in_range::nat53_{div,mod,divmod_identity}`, `in_range::int53_{div,mod,divmod_identity}`, `any_input::nat53_{div,mod}`, `any_input::int53_{div,mod}` | `Nat`/`Int` `/` and `%` (Euclidean, Lean's `Int.ediv`/`emod`) | open |

The spec of a division is the Euclidean characterisation: for `b ≠ 0`, `a = b·q + r`
with `0 ≤ r < |b|`, and `a / 0 = 0`, `a % 0 = a`. A harness states `q` (or `r`) as a
*witness*: it assumes the constraints and asserts the operation returns it. They
determine `q` and `r`, so this is not a free choice; the witness arithmetic is
`checked_*`, so an overflow is never a solution.

The private helpers `sat53` and `satn53` are not harnessed on their own: the
public islands call them and each harness checks their result.

**Checked, not just run:** on a copy of `rt.rs` with a one-line bug (`sat53(a + b + 1)`
in `add_i53`; the saturating `satn53` removed from `mul_n53`), `any_input::int53_add`
and `in_range::nat53_mul` report `VERIFICATION:- FAILED`. So a passing harness is not
vacuous on these islands.

## Open: division and remainder

These ten harnesses (`open.txt`) are written, compile, and state the Euclidean
spec. Kani has not finished any of them within the budgets measured here:

| run (2026-12-12; times are how long each was watched, stopped by hand) | harness | outcome |
|---|---|---|
| CBMC, CaDiCaL (Kani's default), all harnesses in one `cargo kani` | `any_input::int53_mod` | no verdict after more than 25 minutes; stopped |
| CBMC, kissat (`--solver kissat`) | `in_range::nat53_div` | no verdict, stopped after roughly 15 minutes |
| CBMC, Z3 4.13.3 (`--solver z3`) | `in_range::nat53_div` | no verdict, stopped after roughly 17 minutes |
| forward form: `a = b·q + r` on the implementation's own outputs (CaDiCaL) | `in_range::nat53_div` variant | no verdict, stopped after roughly 25 minutes |

The cause is the arithmetic, not the harness: a division is proved equal to a
multiplication-based witness, which asks the solver to match a divider against a
multiplier. That is hard for bit-blasting at 53–128 bits. Bitwuzla and cvc5 are not in
the Kani bundle; the Debian Z3 is the only other solver tried.

Routes that could close it, none done here: (a) model the division by its Euclidean
law as a trusted host operation (Rust's `div_euclid` and `checked_div` are documented
to meet it) and prove only the island's logic over that model, labelled as such;
(b) a solver that handles wide multiplication and division well, if one can be
pinned; (c) prove the Euclidean law at a smaller generic width and transfer it, with
the transfer argued, not checked. (a) is the one that does not change the claim
type; it is a decision for the lead, not made here.

## Trusted, not verified

Kani's result is a claim about the Rust program as compiled by the nightly Kani
uses, under CBMC's model of Rust's integer semantics. Beyond that:

- **The specs** are hand-written from Lean's definitions (above); a wrong spec
  verifies a wrong function. The in-range assumption is the type's invariant; the
  Lean proof that a value is in range has no Rust counterpart.
- **`as` casts and `i128`/`u128` arithmetic** in the harnesses and the islands: the
  Rust reference's semantics, which CBMC models.

## Stays tested only

Of `rt.rs` (5,081 lines), Kani covers only the `Nat53`/`Int53` islands. The rest is
covered by the Rust lane (`bin/test --lang rs`: clippy and `cargo test`) and the
replayed conformance cases, not by Kani:

- **The `unsafe` deep-value machinery**: 25 `unsafe` sites, mostly the `Deep`/`Rec`
  stack-safety code and the raw-pointer type erasure (lines ~1040–2070, including
  the `unsafe fn` pointer table around 1545–1885), and the global
  `static DEEP: RefCell<Deep>` (line 1583). Its safety argument is informal.
- **The `bigint` feature**: `Nat`, `Int`, `n53_of_nat`, `i53_of_int`, the `IntN`
  helpers (`sint_of_int*`, `sint_pow*`, `sint_mul_by`) and everything built on
  `num-bigint`, `num-integer` and `num-traits`.
- **Codecs**: the JSON parser and encoder and the `LazyLock` codec statics
  (`CODEC`, lines ~3269–3442 and ~4625–4973).
- **Floats**: `float_of_bits`, `float_pow` and the `%f` formatting.
- **Strings and collections**: UTF-16 and byte-offset string operations, `List`,
  `Map` and the order of the trees.

## Why a harness crate, not a `#[cfg(kani)]` module in `rt.rs`

`tests/kani/` is a crate of its own, outside every workspace. Its `src/lib.rs`
includes `runtime/rs/rt.rs` by path (`#[path]`), so the harnesses check the file the
runtime ships, not a copy. The published crate is unchanged: `runtime/rs/` is not
touched, and `tests/packaging/crates.sh` checks that the crate is exactly `rt.rs`,
`LICENSE`, `README.md` and `Cargo.toml`. A `#[cfg(kani)]` module inside `rt.rs` would
have changed the file every generated crate copies with `--runtime file`, and so the
published bytes, to hold a verification-only item. The crate has no dependencies:
the islands use none, and `rt.rs` compiles without its `bigint` feature (declared
nowhere here, so the bigint-only code is off in these harnesses).

## Running it

Verified here on aarch64 Linux, in Docker (`rust:slim-trixie`, the Kani bundle in
a volume). The CI runner is x86_64 (ubuntu-24.04): that job has not run yet. The bundle
needs glibc 2.39 or newer.

```sh
cargo install --locked kani-verifier --version 0.68.0
cargo kani setup
tests/kani/run.sh 1800        # proved.txt (must verify), then open.txt under 1800 s
cd tests/kani && cargo kani --exact --harness proofs::in_range::int53_div   # one harness
```

`run.sh` exits non-zero on a failure, a proved harness that does not verify, or
a compile error. CI runs it on ubuntu-24.04 (`slow.yml`, job `kani`), caching Kani
and its bundle under the version. The harness code exists only under `cfg(kani)`,
so only `cargo kani` compiles it; `cargo build` in this directory checks the runtime
island compile only.

## Results

Recorded in docs/findings.md (2026-12-12), from the runs described above.
