import Correctness.Runtime.TSHash

/-!
# `runtime/ts/runtime.ts`: `panicUnless`, `unreachable`, `badTag`, `consumeArg`, `consumeRet`

These return their value unchanged or do not return. Host effects are modelled as data:
`console.error` as a log, a `throw` as `Except.error`, the development-mode `WeakSet` as a
list of values already consumed.
-/

namespace Correctness.Runtime.TSString

/- source: runtime/ts/runtime.ts
export function panicUnless<A>(ok: boolean, msg: string, v: A): A {
  if (!ok) (globalThis as { console?: { error(m: string): void } }).console?.error(msg);
  return v;
}
-/
/-- -- model: `console.error(msg)` appends `msg` to a log. -/
def panicUnless {A : Type} (ok : Bool) (msg : String) (v : A) : A × List String :=
  (v, if ok then [] else [msg])

/-- The value is the accessor's own; the message is printed exactly when `ok` fails. -/
theorem panicUnless_spec {A : Type} (ok : Bool) (msg : String) (v : A) :
    (panicUnless ok msg v).1 = v ∧ ((panicUnless ok msg v).2 = [msg] ↔ ok = false) := by
  cases ok <;> simp [panicUnless]

/- source: runtime/ts/runtime.ts
export function unreachable(): never {
  throw new Error("leanto: unreachable code was reached");
}
-/
def unreachable {A : Type} : Except String A := .error "leanto: unreachable code was reached"

theorem unreachable_throws {A : Type} : ∀ a : A, (unreachable : Except String A) ≠ .ok a := by
  intro a h; cases h

/- source: runtime/ts/runtime.ts
export function badTag(type: string, v: unknown, arg?: string): never {
  const tag = typeof v === "object" && v !== null && Object.hasOwn(v, "tag") ? (v as { tag: unknown }).tag : v;
  throw new TypeError(`leanto: ${arg === undefined ? "" : arg + ": "}not a ${type}: ${showArg(tag)} is not one of its constructors`);
}
-/
/-- Always throws (the message is built from `showArg`, not modelled). -/
def badTag {A : Type} (msg : String) : Except String A := .error msg

theorem badTag_throws {A : Type} (msg : String) : ∀ a : A, (badTag msg : Except String A) ≠ .ok a := by
  intro a h; cases h

/- source: runtime/ts/runtime.ts
export function consumeArg<T>(v: T, what: string): T {
  if (dev() && typeof v === "object" && v !== null) {
    if (consumed().has(v)) throw new ConsumedError(what);
    consumed().add(v);
    if (Array.isArray(v)) return v.slice() as T;
  }
  return v;
}
-/
/-- -- model: `consumed` is the list of objects passed before; `isObj` says `v` is an object. The
result is the argument itself or (for an array) a copy with the same contents: the same value;
and an object passed twice throws. -/
def consumeArg {T : Type} [BEq T] (dev isObj : Bool) (consumed : List T) (v : T) :
    Except String (T × List T) :=
  if dev && isObj then
    if consumed.contains v then .error "ConsumedError" else .ok (v, v :: consumed)
  else .ok (v, consumed)

theorem consumeArg_value {T : Type} [BEq T] (dev isObj : Bool) (consumed : List T) (v : T)
    (r : T × List T) (h : consumeArg dev isObj consumed v = .ok r) : r.1 = v := by
  unfold consumeArg at h
  split at h
  · split at h
    · cases h
    · cases h; rfl
  · cases h; rfl

/-- Outside development mode `consumeArg` is the identity. -/
theorem consumeArg_prod {T : Type} [BEq T] (isObj : Bool) (consumed : List T) (v : T) :
    consumeArg false isObj consumed v = .ok (v, consumed) := by
  simp [consumeArg]

/- source: runtime/ts/runtime.ts
export function consumeRet<T>(r: T, ...held: unknown[]): T {
  if (dev()) {
    if (typeof r === "object" && r !== null) consumed().delete(r);
    for (const h of held) if (typeof h === "object" && h !== null) consumed().delete(h);
  }
  return r;
}
-/
/-- The result is `r`: only the consumed set changes. -/
def consumeRet {T : Type} (r : T) (consumed' : List T) : T × List T := (r, consumed')

theorem consumeRet_value {T : Type} (r : T) (c : List T) : (consumeRet r c).1 = r := rfl

end Correctness.Runtime.TSString
