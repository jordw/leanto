"""Fixtures/PyOnly.lean: shapes only the Python backend is tested on so far
(audit/py, 2026-12-05). Expected values are the module's `#guard`s."""

from pyonly.fixtures import py_only as P


def test_type_parameter_named_like_a_class() -> None:
    # audit/py F4: `{α}` and `structure A` both printed as `A`
    assert P.pair_with_a("s", 3) == ("s", P.A(x=3))
    assert P.box_tag(P.box_a("abc")) == 10


def test_host_dicts_are_copied_at_the_boundary() -> None:
    # audit/py F8: a host dict kept as is inside an immutable value changed
    # with it; Lean: regGet (mkReg {a ↦ 1} "me") "a" = 1
    d = {"a": 1}
    reg = P.mk_reg(d, "me")
    d["a"] = 99
    assert P.reg_get(reg, "a") == 1
    d2 = {"a": 1}
    reg2 = P.Reg(m=d2, owner="host")  # built by host code
    d2["a"] = 99
    assert P.reg_get(reg2, "a") == 1
    assert P.mk_reg(reg.m, "x").m is reg.m  # a map leanto made is not copied
    # decoders return read-only maps
    r3 = P.reg_codec.decode('{"m":[["a","1"]],"owner":"x"}')
    assert not hasattr(r3.m, "__setitem__")
    assert P.reg_get(r3, "a") == 1


def test_enum_constants_in_a_list_literal() -> None:
    # audit/py F9 (pyright --strict over tests/py/pyonly is the real check)
    assert P.kw_codes() == (0, 1, 2, 3)


def test_a_value_outside_the_type_raises() -> None:
    # audit/py F10: a complete match had no `case _`, so a value host code
    # made outside the type fell through and the function returned None
    import pytest

    from gen.fixtures import spike as X

    # (now an argument check names it before the match: rt.InvalidValueError,
    # a TypeError and a ValueError)
    with pytest.raises(TypeError, match=r"kw_code\(kw\): 'blue' is not a Kw"):
        P.kw_code("blue")  # type: ignore[arg-type]
    with pytest.raises(TypeError, match=r"area\(shape\): A\(x=1\) is not a Shape \(ShapeCircle or ShapeRect or ShapeEmpty\)"):
        X.area(P.A(x=1))  # type: ignore[arg-type]


def test_package_module_imported_under_an_alias() -> None:
    # audit/py F3: Lean `#guard bothLabels 3 = "child3/pkg3"`
    from pyonly.fixtures.py_only.pkg import child

    assert child.both_labels(3) == "child3/pkg3"
