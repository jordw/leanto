// What the functions of a program gave isn't asked about again: `made` leaves a mark on it, a private field, which is in no copy of it, in no
// JSON and in no comparison; `asked` finds it. (A constructor that returns an object has the fields of its class put on that object.) And it
// freezes it, with all that is in it: what was true of it stays true, and a host that changes it is told so by JavaScript.
class Given { constructor(v: object) { return v; } }
/** What the host froze can't have the mark: the types of those, and the ones that `freeze` went through. */
const types = new WeakMap<object, string>(), gone = new WeakSet<object>();
class Made extends Given {
  #type = "";
  /** Whether anything has a mark. */
  static any = false;
  static mark(v: object, type: string): void {
    Made.any = true;
    Made.freeze(v);
    if (#type in v) v.#type = type;
    else types.set(v, type);
  }
  static is(v: object, type: string): boolean { return #type in v ? v.#type === type : types.get(v) === type; }
  static freeze(v: object): void {
    const todo = [v];
    for (let x = todo.pop(); x !== undefined; x = todo.pop()) {
      // (what has the mark is frozen)
      if (#type in x) continue;
      if (Object.isExtensible(x)) {
        new Made(x);
      } else {
        // frozen by the host, and perhaps not what is in it
        if (gone.has(x)) continue;
        gone.add(x);
      }
      if (Array.isArray(x)) {
        for (const y of x) if (typeof y === "object" && y !== null) todo.push(y);
      } else {
        for (const k in x) {
          const y = (x as Record<string, unknown>)[k];
          if (typeof y === "object" && y !== null) todo.push(y);
        }
      }
      Object.freeze(x);
    }
  }
}
/** `v`; each of `parts` is the way to a part of it, `""`, `"0.state"` or `"ok/state"` (of an `ok` alone), and that part's type. */
export function made<T>(v: T, ...parts: readonly (readonly [string, string])[]): T {
  for (const [path, type] of parts) {
    let x: any = v;
    if (path !== "") for (const step of path.split(".")) {
      const i = step.indexOf("/");
      x = i < 0 || x?.tag === step.slice(0, i) ? x?.[step.slice(i + 1)] : undefined;
    }
    if (typeof x === "object" && x !== null) {
      Made.mark(x, type);
    }
  }
  return v;
}
/** Whether `v` is of a type: `made` said so, or `is` does. */
export function asked(type: string, v: unknown, is: (v: any) => boolean): boolean {
  return Made.any && typeof v === "object" && v !== null && Made.is(v, type) || is(v);
}

export function refused(place: string, want: string, v: unknown): never {
  let got: string = typeof v;
  if (v === null) {
    got = "null";
  } else if (typeof v === "string") {
    got = `string: ${JSON.stringify(v.slice(0, 80))}`;
  } else if (typeof v === "object") {
    got = Array.isArray(v) ? "an array" : "an object";
    try {
      const text = JSON.stringify(v, (_, x) => typeof x === "bigint" ? `${x}n` : x === undefined ? "undefined" : x);
      got += `: ${text.length > 80 ? `${text.slice(0, 80)}…` : text}`;
    } catch {
      // (it has no JSON)
    }
  } else if (v !== undefined) {
    got += `: ${String(v).slice(0, 80)}`;
  }
  throw new TypeError(`${place}: expected ${want}, got ${got}`);
}
