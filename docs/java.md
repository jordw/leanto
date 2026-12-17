[← README](../README.md)

# Using leanto from Java

The generated code is plain Java 21 (records, sealed interfaces, `switch`
patterns). You compile it with your code and call it in your app's process.
It needs no jar: leanto writes its runtime, `leanto/Rt.java`, with the code.
Every `@[leanto]` function is proved to return what the Lean returns before
anything is written ([guide](guide.md#generate-leanto-gen)).

## Generate it

```sh
leanto gen MyApp.Domain --to java --out src/main/java
leanto gen MyApp.Domain --to java --out src/main/java --package com.acme
```

| Option | Meaning |
|---|---|
| `--package a.b` | prefix of the Java package: `com.acme.myapp` |
| `--no-codecs` | leave out the JSON encoders and decoders |
| `--proofs <Modules...>`, `--require-spec[=one\|any\|all]`, `--check`, `--explored <records...>` | put each function's contract in its comment; the same in every language, see [proofs.md](proofs.md) |

`--to` and `--out` can repeat to generate several languages in one run.

Files written, for `MyApp.Domain` with `--package com.acme`:

```
src/main/java/com/acme/myapp/Domain.java   public final class Domain: types, functions, JSON codecs
src/main/java/leanto/Rt.java               the runtime, package leanto
src/main/java/.leanto-files                what leanto wrote, so a rerun removes stale files
```

The class is named after the last part of the module; the package is
`--package` followed by the other parts in lower case, or `gen` if there are
none (`Billing` is `gen.Billing`). Types are nested in the class
(`Domain.Invoice`) and functions are `static` methods. Leanto never
overwrites a file it did not write: it stops and lists them. Change the Lean
and regenerate; do not edit generated files.

## How Lean types appear

| Lean | Java |
|---|---|
| `Nat`, `Int` | `BigInteger` |
| `UInt8`..`UInt64` | `long` (`Long` in a generic position); a `UInt64` holds its bits, so read it with `Long.toUnsignedString` and make it with `Long.parseUnsignedLong` |
| `Char` | `int`, its code point (`Integer` when boxed) |
| `String`, `Bool` | `String`, `boolean` |
| structure | `record`; fields read as `x.unitCents()` |
| enum-like inductive | `enum Tier { BASIC, SILVER, GOLD }` |
| other inductive | a `sealed interface` with one nested `record` per constructor: `Phase.Accepting("x")`; use `switch` with record patterns |
| `Option α` | the value or `null`; `Rt.Some<α>` (field `val`) when `α` can itself be `null` |
| `α × β` | `Rt.Pair<A, B>` (`first()`, `second()`) |
| `List α` | `Rt.List<A>`, a linked list (`null` is empty; `head()`, `tail()`; `Iterable`; `Rt.List.of(a, b)`, `copyOf(collection)`) |
| `Array α` | `Rt.Array<A>`, an immutable `java.util.List` (`Rt.Array.of`, `copyOf`) |
| `Leanto.Map`, `Leanto.Set` | `Rt.Map<K, V>` (`null` is empty), `Rt.Set<A>`: balanced trees |

`Nat` and `Int` are `BigInteger`, so `3 - 5 = 0`, division by zero and big
values behave as in Lean. `UIntN` wrap as in Lean. A type parameter becomes
a type parameter (`Except<E, A>`); `Except` is an ordinary generated sealed
interface with records `Ok` and `Error`, each with `a()`. Functions never
modify their arguments, and a record is immutable.

## Calling it

Functions are `static` and `camelCase`: `Cart.subtotal(items)`,
`Billing.runSummary(run)`. A constant is a method of no arguments. Helpers
are private.

```java
import gen.Cart;
import java.math.BigInteger;
import leanto.Rt;

var items = Rt.List.of(new Cart.LineItem("a", BigInteger.valueOf(250), BigInteger.valueOf(3)));
BigInteger total = Cart.subtotal(items);   // 750
```

What other code passes in is not trusted: a public method checks its
arguments (a `null` is refused), and a record checks its fields when it is
made, and throws `IllegalArgumentException` naming the place. So a negative
`Nat` or a `UInt8` field of 256 is refused instead of computing something
Lean cannot. A real caller is
[apps/billing/check/Conformance.java](../apps/billing/check/Conformance.java).

## JSON

Unless `--no-codecs`, the class also has `encodeT(T a)` (a `String`) and
`decodeT(String text)` (an `Except<String, T>`) for each type that its
function signatures use, as Lean's own `Leanto.EncodeJson` writes it.
`Nat`, `Int` and `UIntN` are decimal strings, a `Char` is a one-character
string, a structure is an object, a union an object with `"tag"`, an
`Option` is `null` or the value, a pair is an array, a map is an array of
`[key, value]` in key order.

```java
switch (Billing.decodeAccount(row)) {
  case Billing.Except.Ok<String, Billing.Account> ok -> use(ok.a());
  case Billing.Except.Error<String, Billing.Account> e -> throw new IllegalStateException(e.a());
}
```

A decode error says where in the text it is and why. A workflow also gets
`workflowStart`, `workflowNext` and `workflowTrace`
([workflows.md](workflows.md)).

## Checks the project runs

`Small/java/check.sh` generates the code and compiles it, with the runtime,
by `javac --release 21 -Xlint:all -Werror`: every warning is an error. It
then runs it against Lean's own answers for the runtime's operations and for
sample programs. The billing and refund apps run conformance programs on the
generated Java.
