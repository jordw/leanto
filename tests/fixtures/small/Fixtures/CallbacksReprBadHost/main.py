from typing import Any

from genpy.tests.fixtures.small.fixtures.callbacks_repr import via_char, via_int, via_nat, via_str, via_u16, via_u32, via_u64, via_u8


def bad(name: str, run: Any) -> None:
    # A host that returns a value outside the callback's type. Generated code must stop with an error; returning is the bug.
    try:
        r = run()
        print(f"WRONG {name}: returned {type(r).__name__} {r!r}")
    except Exception:
        print(f"ok {name}: error")


bad("u8 256", lambda: via_u8(lambda x: 256, 0))
bad("u8 negative", lambda: via_u8(lambda x: -1, 0))
bad("u8 a float", lambda: via_u8(lambda x: 1.0, 0))
bad("u8 a bool", lambda: via_u8(lambda x: True, 0))
bad("u16 65536", lambda: via_u16(lambda x: 65536, 0))
bad("u16 negative", lambda: via_u16(lambda x: -1, 0))
bad("u32 2^32", lambda: via_u32(lambda x: 4294967296, 0))
bad("u32 negative", lambda: via_u32(lambda x: -1, 0))
bad("u64 2^64", lambda: via_u64(lambda x: 2**64, 0))
bad("u64 negative", lambda: via_u64(lambda x: -1, 0))
bad("u64 a float", lambda: via_u64(lambda x: 1.0, 0))
bad("int a bool", lambda: via_int(lambda x: True, 0))
bad("nat a bool", lambda: via_nat(lambda x: False, 0))
bad("char a lone surrogate", lambda: via_char(lambda x: 0xD800, 97))
bad("char beyond Unicode", lambda: via_char(lambda x: 0x110000, 97))
bad("char negative", lambda: via_char(lambda x: -1, 97))
bad("char a string", lambda: via_char(lambda x: "a", 97))
bad("string a lone low surrogate", lambda: via_str(lambda x: "\udc00", ""))
bad("string a reversed pair", lambda: via_str(lambda x: "\ude00\ud83d", ""))
bad("string bytes", lambda: via_str(lambda x: b"a", ""))
