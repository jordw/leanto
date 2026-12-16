**TypeScript**, before:
```ts
/** `firstMultiple` inside generated code (Lean: `Fixtures.MinimalCore.firstMultiple`) */
function firstMultiple$(k: bigint, xs: rt.List<bigint>): rt.Option<bigint> {
  return rt.listFind((x: bigint): boolean => rt.natMod(x, k) === 0n, xs);
}
```
after:
```ts
/** Lean: `Fixtures.MinimalCore.firstMultiple.find_spec` (Init/Data/List/Basic.lean:1598) */
function firstMultiple_find_spec(k: bigint, a: rt.List<bigint>): rt.Option<bigint> {
  let iRest: rt.List<bigint> = a;
  while (true) {
    if (rt.listDone(iRest, 0n)) {
      return rt.none();
    } else {
      const head: bigint = rt.listAt(iRest, 0n);
      if (rt.natMod(head, k) === 0n) {
        return rt.some(head);
      } else {
        iRest = rt.listDrop(iRest, 1n);
        continue;
      }
    }
  }
}
```
```ts
/** `firstMultiple` inside generated code (Lean: `Fixtures.MinimalCore.firstMultiple`) */
function firstMultiple$(k: bigint, xs: rt.List<bigint>): rt.Option<bigint> {
  return firstMultiple_find_spec(k, xs);
}
```
**Ruby**, before:
```ruby
    # Lean: `Fixtures.MinimalCore.firstMultiple` (Fixtures/MinimalCore.lean:22)
    def first_multiple(k, xs)
      ::Leanto::Rt.nat!(k, "k")
      ::Leanto::Rt.nats!(xs, "xs")
      ::Leanto::Rt.opt_out(::Fixtures::MinimalCore::LeanImpl.first_multiple(k, ::Leanto::Rt.list_in(xs)))
    rescue SystemStackError => e
      raise ::Leanto::Rt.too_deep(e, "first_multiple")
    end
```
after:
```ruby
      # Lean: `Fixtures.MinimalCore.firstMultiple.find_spec` (Init/Data/List/Basic.lean:1598)
      def first_multiple_find_spec(k, a)
        i_rest = a
        while true
          if i_rest.nil?
            return ::Leanto::Rt::NONE
          else
            head = i_rest.head
            if ::Leanto::Rt.nat_mod(head, k) == 0
              return ::Leanto::Rt::Some.new(head)
            else
              i_rest = i_rest.tail
              next
            end
          end
        end
      end
```
```ruby
      # Lean: `Fixtures.MinimalCore.firstMultiple` (Fixtures/MinimalCore.lean:22)
      def first_multiple(k, xs)
        first_multiple_find_spec(k, xs)
      end
```
**Python**, before:
```python
def _first_multiple_internal(k: int, xs: rt.List[int]) -> rt.Some[int] | None:
    """`first_multiple` inside generated code (its lists are cons cells, its options tagged)."""
    def _f(x: int) -> bool:
        return rt.nat_mod(x, k) == 0
    return rt.list_find(_f, xs)
```
after:
```python
def _first_multiple_find_spec(k: int, a: rt.List[int]) -> rt.Some[int] | None:
    """Lean: `Fixtures.MinimalCore.firstMultiple.find_spec` (Init/Data/List/Basic.lean:1598)."""
    i_rest: rt.List[int] = a
    while True:
        if isinstance(i_rest, rt.Nil):
            return None
        else:
            head = i_rest.head
            if rt.nat_mod(head, k) == 0:
                return rt.Some(head)
            else:
                i_rest = i_rest.tail
                continue
```
```python
def _first_multiple_internal(k: int, xs: rt.List[int]) -> rt.Some[int] | None:
    """`first_multiple` inside generated code (its lists are cons cells, its options tagged)."""
    return _first_multiple_find_spec(k, xs)
```
**Java**, before:
```java
  /** Lean: `Fixtures.MinimalCore.firstMultiple` (Fixtures/MinimalCore.lean:22), without the checks of its public entry (generated code calls this) */
  private static Optional<BigInteger> firstMultipleUnchecked(BigInteger k, List<BigInteger> xs) {
    return Rt.find(xs, (BigInteger x) -> Rt.natMod(x, k).equals(BigInteger.ZERO));
  }
```
after:
```java
  /** Lean: `Fixtures.MinimalCore.firstMultiple.find_spec` (Init/Data/List/Basic.lean:1598) */
  private static Optional<BigInteger> firstMultipleFind_spec(BigInteger k, List<BigInteger> a) {
    int i = 0;
    while (true) {
      if (i >= a.size()) {
        return Optional.empty();
      } else {
        BigInteger head = a.get(i);
        if (Rt.natMod(head, k).equals(BigInteger.ZERO)) {
          return Optional.of(head);
        } else {
          i = i + 1;
        }
      }
    }
  }
```
```java
  /** Lean: `Fixtures.MinimalCore.firstMultiple` (Fixtures/MinimalCore.lean:22), without the checks of its public entry (generated code calls this) */
  private static Optional<BigInteger> firstMultipleUnchecked(BigInteger k, List<BigInteger> xs) {
    return firstMultipleFind_spec(k, xs);
  }
```
**Go**, before:
```go
// FirstMultiple is Lean's `Fixtures.MinimalCore.firstMultiple` (Fixtures/MinimalCore.lean:22).
func FirstMultiple(k rt.Nat, xs []rt.Nat) rt.Option[rt.Nat] {
	return rt.Find(xs, func(x rt.Nat) bool {
		return x.Mod(k).IsZero()
	})
}
```
after:
```go
// firstMultipleFindSpec is Lean's `Fixtures.MinimalCore.firstMultiple.find_spec` (Init/Data/List/Basic.lean:1598).
func firstMultipleFindSpec(k rt.Nat, a []rt.Nat) rt.Option[rt.Nat] {
	i := 0
	for {
		if i >= len(a) {
			return rt.None[rt.Nat]()
		}
		head := a[i]
		if head.Mod(k).IsZero() {
			return rt.Some(head)
		}
		i = i + 1
	}
}
```
```go
// FirstMultiple is Lean's `Fixtures.MinimalCore.firstMultiple` (Fixtures/MinimalCore.lean:22).
func FirstMultiple(k rt.Nat, xs []rt.Nat) rt.Option[rt.Nat] {
	return firstMultipleFindSpec(k, xs)
}
```
**Rust**, before:
```rust
/// Lean: `Fixtures.MinimalCore.firstMultiple` (Fixtures/MinimalCore.lean:22)
pub fn first_multiple(k: Nat, xs: List<Nat>) -> Option<Nat> {
    xs.find(|x| x % &k == 0)
}
```
after:
```rust
/// Lean: `Fixtures.MinimalCore.firstMultiple.find_spec` (Init/Data/List/Basic.lean:1598)
pub(crate) fn first_multiple_find_spec(k: Nat, a: List<Nat>) -> Option<Nat> {
    let mut i = 0;
    loop {
        if i >= a.len() {
            return None;
        } else {
            let head = a[i].clone();
            if &head % &k == 0 {
                return Some(head);
            } else {
                i += 1;
                continue;
            }
        }
    }
}
```
```rust
/// Lean: `Fixtures.MinimalCore.firstMultiple` (Fixtures/MinimalCore.lean:22)
pub fn first_multiple(k: Nat, xs: List<Nat>) -> Option<Nat> {
    first_multiple_find_spec(k, xs)
}
```
