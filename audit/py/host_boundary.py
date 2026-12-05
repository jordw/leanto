"""What host code can do to generated Python values, all of it accepted by
pyright --strict unless noted (see audit/py/REPORT.md, F8, F10, F14).
    python3 audit/py/host_boundary.py"""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from gen.probe import host as h

# 1. A `dict` is a `Mapping`: the structure keeps the host's dict, so the
#    "immutable" Lean value changes when the host changes its dict later.
d = {"a": 1}
reg = h.mk_reg(d, "me")
before = h.reg_get(reg, "a")
d["a"] = 99
print(f"1. reg_get(reg, 'a') before/after the host mutates its dict: {before} / {h.reg_get(reg, 'a')} (Lean: 1 / 1)")
# a decoded value holds plain dicts too
r2 = h.reg_codec.decode('{"m":[["a","1"]],"owner":"x"}')
print(f"   decoded Reg.m is a {type(r2.m).__name__} (mutable: {hasattr(r2.m, '__setitem__')})")

# 2. A value outside an enum: no error, the function returns None (typed int).
print(f"2. color_code('blue') = {h.color_code('blue')!r}  # type: ignore needed; returns None, not an int")  # type: ignore[arg-type]

# 3. A union value of another class: same.
print(f"3. area(Item(...)) = {h.area(h.Item(name='x', qty=1))!r}")  # type: ignore[arg-type]

# 4. Nat fields accept negative ints: Lean's `0 - 1 = 0` invariant is gone.
print(f"4. dec(Item(name='a', qty=-5)) = {h.dec(h.Item(name='a', qty=-5))} (a Nat is never negative in Lean; pyright accepts this)")

# 5. bool is an int: True passes as a Nat (pyright accepts it too).
print(f"5. dec(Item(name='a', qty=True)) = {h.dec(h.Item(name='a', qty=True))}")

# 6. Strings with lone surrogates (e.g. from os.fsdecode / surrogateescape):
s = b"caf\xe9".decode("utf-8", "surrogateescape")
try:
    out = h.item_codec.encode(h.Item(name=s, qty=1))
    print(f"6. encode Item with a lone surrogate: wrote {out!r}; decode of that text -> ", end="")
    try:
        h.item_codec.decode(out); print("ok")
    except Exception as e:
        print(f"{type(e).__name__}: {e}")
except Exception as e:
    print(f"6. encode: {type(e).__name__}: {e}")

# 7. Frozen dataclasses: attribute assignment is blocked, object.__setattr__ is not.
it = h.Item(name="a", qty=1)
try:
    it.qty = 2  # type: ignore[misc]
except Exception as e:
    print(f"7. it.qty = 2 -> {type(e).__name__}")
