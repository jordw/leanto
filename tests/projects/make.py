"""Writes a Lake project of random models for tests/projects/run.sh: for each seed three models, `P<seed>A`, `P<seed>B` and `P<seed>C`, where
the later ones hold the earlier ones' types in theirs and call their functions. What each function gives is in `report : Nat -> String`.

  python make.py <dir> <path to leanto> <first seed> <how many>
"""
import os, random, sys

FIELDS = ["n", "size", "value", "items", "first", "rest", "f", "x", "tags", "left", "right", "name", "kind", "key", "data", "e", "a", "index", "result", "type_"]
TYPES = ["Item", "Book", "Shelf", "Order", "Line", "Entry", "Node", "Pair2", "State", "Event", "Result", "Tree", "E", "Error2", "Value", "Page"]
CTORS = ["bad", "worse", "open_", "closed", "empty", "some_", "other", "ok_", "left", "right", "paid", "held"]
FNS = ["total", "size", "f", "score", "check", "count", "get", "put", "value", "update", "merge", "find", "e", "a", "step", "first", "report2", "map2"]
KEYS = ["Nat", "String"]


class Decl:
    def __init__(self, model, name, kind, params, ctors):
        self.model, self.name, self.kind, self.params, self.ctors = model, name, kind, params, ctors

    full = property(lambda d: f"{d.model}.{d.name}")


def lean(t):
    h, *a = t
    if h == "ref":
        return f"({a[0].full}{''.join(' ' + lean(x) for x in a[1:])})" if len(a) > 1 else a[0].full
    if h == "par":
        return a[0]
    if h == "Prod":
        return f"({lean(a[0])} × {lean(a[1])})"
    h = {"Map": "Leanto.Map"}.get(h, h)
    return f"({h}{''.join(' ' + lean(x) for x in a)})" if a else h


def subst(t, m):
    h, *a = t
    if h == "par":
        return m[a[0]]
    return (h, *[subst(x, m) if isinstance(x, tuple) else x for x in a])


class Gen:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.seed, self.decls, self.made, self.k = seed, [], [], 0

    def var(self, base):
        self.k += 1
        return f"{base}{self.k}"

    def type(self, depth, params=(), models=None):
        r = self.r
        if params and r.random() < 0.4:
            return ("par", r.choice(params))
        if depth == 0 or r.random() < 0.3:
            own = [d for d in self.decls if not d.params]
            if own and r.random() < 0.55:
                return ("ref", r.choice(own))
            return (r.choice(["Nat", "Nat", "Int", "String", "String", "Bool", "Char", "UInt8", "UInt32", "UInt64"]),)
        k = r.choice(["List", "List", "Array", "Option", "Option", "Prod", "Except", "Map", "Map", "gen", "gen"])
        sub = lambda: self.type(depth - 1, params)
        if k == "gen":
            gs = [d for d in self.decls if d.params]
            if gs:
                d = r.choice(gs)
                return ("ref", d, *[sub() for _ in d.params])
            k = "List"
        if k == "Map":
            return ("Map", (r.choice(KEYS),), sub())
        if k == "Prod":
            return ("Prod", sub(), sub())
        if k == "Except":
            es = [("String",), ("Nat",)] + [("ref", d) for d in self.decls if not d.params]
            return ("Except", r.choice(es), sub())
        return (k, sub())

    # a value of the type, from the Nat `n`
    def make(self, t, n):
        h, *a = t
        r = self.r
        if h == "Nat": return f"({n} + {r.randrange(5)})"
        if h == "Int": return f"(Int.ofNat {n} - {r.randrange(6)})"
        if h == "String": return f'(s!"{r.choice(["k", "é", "a b", "😀"])}{{{n}}}")'
        if h == "Bool": return f"({n} % 2 == {r.randrange(2)})"
        if h == "Char": return f"(if {n} % 2 == 0 then 'x' else 'é')"
        if h.startswith("UInt"): return f"({h}.ofNat ({n} * {r.randrange(1, 90)}))"
        i = self.var("i")
        if h in ("List", "Array"):
            return f"((List.range ({n} % {r.randrange(2, 5)})).map fun {i} => {self.make(a[0], i)})" + (".toArray" if h == "Array" else "")
        if h == "Option": return f"(if {n} % 3 == 0 then none else some {self.make(a[0], n)})"
        if h == "Prod": return f"({self.make(a[0], n)}, {self.make(a[1], n)})"
        if h == "Except": return f"(if {n} % 3 == 1 then .error {self.make(a[0], n)} else .ok {self.make(a[1], n)} : {lean(t)})"
        if h == "Map":
            m = self.var("m")
            return f"((List.range ({n} % 4)).foldl (fun ({m} : {lean(t)}) {i} => {m}.insert {self.make(a[0], i)} {self.make(a[1], i)}) {{}})"
        d, args = a[0], a[1:]
        if not d.params: return f"({d.model}.mk{d.name} {n})"
        return self.build(d, args, n)

    def build(self, d, args, n):
        m = dict(zip(d.params, args))
        ty = lean(("ref", d, *args))
        one = lambda c, fs: f"({d.full}.{c}{''.join(' ' + self.make(subst(t, m), n) for _, t in fs)} : {ty})"
        if d.kind == "struct":
            return f"({{ {', '.join(f'{f} := {self.make(subst(t, m), n)}' for f, t in d.ctors[0][1])} }} : {ty})"
        out = one(*d.ctors[-1])
        for i, (c, fs) in enumerate(d.ctors[:-1]):
            out = f"(if {n} % {len(d.ctors)} == {i} then {one(c, fs)} else {out})"
        return out

    # a number that says something of each part of `x`
    def size(self, t, x):
        h, *a = t
        if h == "Nat": return x
        if h == "Int": return f"({x} + 9).toNat"
        if h == "String": return f"{x}.length"
        if h == "Bool": return f"(if {x} then 1 else 2)"
        if h in ("Char", "UInt8", "UInt32", "UInt64"): return f"{x}.toNat"
        v, s = self.var("v"), self.var("s")
        if h in ("List", "Array"): return f"({x}.foldl (fun ({s} : Nat) ({v} : {lean(a[0])}) => {s} * 3 + {self.size(a[0], v)}) 1)"
        if h == "Option": return f"(match {x} with | none => 5 | some {v} => {self.size(a[0], v)} + 1)"
        if h == "Prod": return f"({self.size(a[0], x + '.1')} + 2 * {self.size(a[1], x + '.2')})"
        if h == "Except":
            w = self.var("w")
            return f"(match {x} with | .error {v} => {self.size(a[0], v)} + 7 | .ok {w} => {self.size(a[1], w)})"
        if h == "Map":
            return f"({x}.toList.foldl (fun ({s} : Nat) ({v} : {lean(a[0])} × {lean(a[1])}) => {s} * 3 + {self.size(a[0], v + '.1')} + {self.size(a[1], v + '.2')}) 1)"
        d, args = a[0], a[1:]
        if not d.params: return f"({d.model}.sizeOf{d.name} {x})"
        return self.parts(d, args, x)

    def parts(self, d, args, x):
        m = dict(zip(d.params, args))
        if d.kind == "struct":
            return "(" + " + ".join(self.size(subst(t, m), f"{x}.{f}") for f, t in d.ctors[0][1]) + ")"
        arms = []
        for i, (c, fs) in enumerate(d.ctors):
            vs = [self.var("p") for _ in fs]
            arms.append(f"| .{c}{''.join(' ' + v for v in vs)} => {' + '.join([str(i + 1)] + [self.size(subst(t, m), v) for v, (_, t) in zip(vs, fs)])}")
        return f"(match {x} with {' '.join(arms)})"

    def decl(self, model, taken):
        r = self.r
        # (now and then the name of another model's type)
        name = r.choice([t for t in TYPES if t not in taken and (r.random() < 0.2 or not any(d.name == t for d in self.decls))] or ["Last"])
        taken.add(name)
        params = r.choice([(), (), (), ("α",), ("α", "β")])
        kind = r.choice(["struct", "struct", "struct", "union", "enum", "chain"])
        if kind in ("enum", "chain"): params = ()
        def fields(lo, hi):
            return [(f, self.type(r.randrange(1, 4), params)) for f in r.sample(FIELDS, r.randrange(lo, hi))]
        if kind == "struct": ctors = [("mk", fields(1, 5))]
        elif kind == "enum": ctors = [(c, []) for c in r.sample(CTORS, r.randrange(2, 5))]
        elif kind == "union": ctors = [(c, fields(0, 3)) for c in r.sample(CTORS, r.randrange(2, 4))]
        else: ctors = [("stop", []), ("more", fields(1, 2))]
        used = {p for p in params if any(uses(t, p) for _, fs in ctors for _, t in fs)}
        params = tuple(p for p in params if p in used)
        d = Decl(model, name, kind, params, ctors)
        ps = "".join(f" ({p} : Type)" for p in params)
        if kind == "struct":
            s = f"@[leanto] structure {name}{ps} where\n" + "".join(f"  {f} : {lean(t)}\n" for f, t in ctors[0][1])
        else:
            rest = f" (again : {name})" if kind == "chain" else ""
            s = f"@[leanto] inductive {name}{ps} where\n" + "".join(
                f"  | {c}{''.join(f' ({f} : {lean(t)})' for f, t in fs)}{rest if c == 'more' else ''}\n" for c, fs in ctors)
        if not params:
            x = "@[leanto] "
            if kind == "chain":
                t = ctors[1][1][0][1]
                s += (f"def chain{name} : Nat → {name}\n  | 0 => .stop\n  | n + 1 => .more {self.make(t, 'n')} (chain{name} n)\n"
                      f"{x}def mk{name} (n : Nat) : {name} := chain{name} (n % 4)\n"
                      f"{x}def sizeOf{name} : {name} → Nat\n  | .stop => 1\n  | .more v r => {self.size(t, 'v')} + 2 * sizeOf{name} r\n")
            else:
                s += (f"{x}def mk{name} (n : Nat) : {name} := {self.build(d, [], 'n')}\n"
                      f"{x}def sizeOf{name} (x : {name}) : Nat := {self.parts(d, [], 'x')}\n")
        else:
            # (a file has the types that its functions mention, and no others)
            args = [("Nat",)] * len(params)
            s += f"@[leanto] def sizeOf{name} (x : {lean(('ref', d, *args))}) : Nat := {self.parts(d, args, 'x')}\n"
        self.decls.append(d)
        return s

    # an exported function, and how `report` calls it
    def fn(self, model, taken):
        r = self.r
        name = r.choice([f for f in FNS if f not in taken] or ["last"])
        taken.add(name)
        ps = [(p, self.type(r.randrange(0, 4))) for p in r.sample(["x", "y", "n", "xs", "f", "value", "m", "b"], r.randrange(1, 4))]
        call = "".join(" " + self.make(t, "n") for _, t in ps)
        sig = "".join(f" ({p} : {lean(t)})" for p, t in ps)
        # the parameters, each as a number
        num = " + ".join(self.size(t, p) for p, t in ps)
        how = r.choice(["size", "make", "make", "keep", "through", "through", "callback"])
        if how == "through" and not self.made: how = "make"
        if how == "size": res, body = ("Nat",), num
        elif how == "keep":
            p, res = r.choice(ps); body = f"if {num} % 2 == 0 then {p} else {self.make(res, 'k')}"
            body = f"let k := {num} % 11\n  " + body
        elif how == "make":
            res = self.type(r.randrange(1, 4)); body = f"let k := ({num}) % 11\n  {self.make(res, 'k')}"
        elif how == "callback":
            a = r.choice([("Nat",), ("String",), ("Int",), ("Char",), ("UInt8",)])
            res = ("List", ("Nat",)); sig += f" (g : {lean(a)} → Nat)"
            body = f"let k := ({num}) % 5\n  (List.range k).map fun i => g {self.make(a, 'i')}"
            call += f" (fun v => {self.size(a, 'v')} + n)"
        else:
            f, fps, fres = r.choice(self.made)
            mine = {lean(t): p for p, t in ps}
            res = r.choice([fres, ("Option", fres), ("List", fres), ("Except", ("String",), fres)])
            c = f"({f}{''.join(' ' + (mine.get(lean(t)) or self.make(t, 'k')) for _, t in fps)})"
            w = {"Option": f"some {c}", "List": f"[{c}, {c}]", "Except": f'if k == 0 then .error "none" else .ok {c}'}
            # (`k` is read, or a parameter that nothing else reads would be one that nothing reads)
            body = f"let k := ({num}) % 11\n  if k == 5 then {self.make(res, 'k')} else " + (c if res == fres else w[res[0]])
        if how != "callback": self.made.append((f"{model}.{name}", ps, res))
        # (as `report` has it: the call, and a number of what it gives, `r`)
        return f"@[leanto] def {name}{sig} : {lean(res)} :=\n  {body}\n", (f"{model}.{name}{call}", lambda r: self.size(res, r))

    def model(self, letter, earlier):
        model = f"P{self.seed}{letter}"
        taken, fns, lines, told = set(), set(), [], []
        for _ in range(self.r.randrange(1, 4)): lines.append(self.decl(model, taken))
        for _ in range(self.r.randrange(1, 4)):
            s, c = self.fn(model, fns); lines.append(s); told.append(c)
        imports = "import Leanto\n" + "".join(f"import {m}.Api\n" for m in earlier)
        report = "@[leanto] def report (n : Nat) : String :=\n  s!\"" + " ".join("{" + say(f"r{i}") + "}" for i, (_, say) in enumerate(told)) + '"\n'
        lets = "".join(f"  let r{i} := {c}\n" for i, (c, _) in enumerate(told))
        report = report.replace(":=\n", ":=\n" + lets, 1)
        return model, f"{imports}\nnamespace {model}\n\n" + "\n".join(lines) + "\n" + report + f"\nend {model}\n"


def uses(t, p):
    return t == ("par", p) or any(uses(x, p) for x in t[1:] if isinstance(x, tuple))


def lakefile(out, leanto, libs):
    with open(f"{out}/lakefile.toml", "w") as f:
        f.write(f'name = "projects"\n\n[[require]]\nname = "leanto"\npath = "{leanto}"\n')
        for n in libs: f.write(f'\n[[lean_lib]]\nname = "{n}"\nglobs = ["{n}.+"]\n')


def main():
    out, leanto = sys.argv[1], sys.argv[2]
    # (the models are there already: they are only given a lakefile)
    if len(sys.argv) == 3: return lakefile(out, leanto, sorted(d for d in os.listdir(out) if os.path.exists(f"{out}/{d}/Api.lean")))
    first, count = int(sys.argv[3]), int(sys.argv[4])
    libs = []
    for seed in range(first, first + count):
        g, names = Gen(seed), []
        for letter in "ABC":
            name, text = g.model(letter, names)
            names.append(name); libs.append(name)
            os.makedirs(f"{out}/{name}", exist_ok=True)
            open(f"{out}/{name}/Api.lean", "w").write(text)
    lakefile(out, leanto, libs)


main()
