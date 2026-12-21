from genpy.tests.fixtures.small.fixtures.callbacks_repr import via_nat, via_int, via_u8, via_u16, via_u32, via_u64, via_char, via_str, via_bool


# the same lines as Answers.lean: a character is its code point, a string its length and code points

def cps(s: str) -> str:
    return f"{len(s)}:{','.join(str(ord(c)) for c in s)}"


def showNat(x: int) -> str:
    return str(x)


def showInt(x: int) -> str:
    return str(x)


def showU8(x: int) -> str:
    return str(x)


def showU16(x: int) -> str:
    return str(x)


def showU32(x: int) -> str:
    return str(x)


def showU64(x: int) -> str:
    return str(x)


def showChar(x: int) -> str:
    return str(x)


def showStr(x: str) -> str:
    return cps(x)


def showBool(x: bool) -> str:
    return "true" if x else "false"


def main() -> None:
    print("viaNat id " + showNat(0) + " -> " + showNat(via_nat(lambda x: x, 0)))
    print("viaNat id " + showNat(18446744073709551615) + " -> " + showNat(via_nat(lambda x: x, 18446744073709551615)))
    print("viaNat id " + showNat(9007199254740993) + " -> " + showNat(via_nat(lambda x: x, 9007199254740993)))
    print("viaNat k " + showNat(1) + " -> " + showNat(via_nat(lambda x: 18446744073709551615, 1)))
    print("viaInt id " + showInt(0) + " -> " + showInt(via_int(lambda x: x, 0)))
    print("viaInt id " + showInt(-1) + " -> " + showInt(via_int(lambda x: x, -1)))
    print("viaInt id " + showInt(-9223372036854775808) + " -> " + showInt(via_int(lambda x: x, -9223372036854775808)))
    print("viaInt id " + showInt(9223372036854775807) + " -> " + showInt(via_int(lambda x: x, 9223372036854775807)))
    print("viaInt k " + showInt(0) + " -> " + showInt(via_int(lambda x: -5, 0)))
    print("viaInt k " + showInt(-3) + " -> " + showInt(via_int(lambda x: -9223372036854775808, -3)))
    print("viaU8 id " + showU8(0) + " -> " + showU8(via_u8(lambda x: x, 0)))
    print("viaU8 id " + showU8(255) + " -> " + showU8(via_u8(lambda x: x, 255)))
    print("viaU8 k " + showU8(1) + " -> " + showU8(via_u8(lambda x: 255, 1)))
    print("viaU16 id " + showU16(0) + " -> " + showU16(via_u16(lambda x: x, 0)))
    print("viaU16 id " + showU16(65535) + " -> " + showU16(via_u16(lambda x: x, 65535)))
    print("viaU16 k " + showU16(1) + " -> " + showU16(via_u16(lambda x: 65535, 1)))
    print("viaU32 id " + showU32(0) + " -> " + showU32(via_u32(lambda x: x, 0)))
    print("viaU32 id " + showU32(4294967295) + " -> " + showU32(via_u32(lambda x: x, 4294967295)))
    print("viaU32 k " + showU32(1) + " -> " + showU32(via_u32(lambda x: 4294967295, 1)))
    print("viaU64 id " + showU64(0) + " -> " + showU64(via_u64(lambda x: x, 0)))
    print("viaU64 id " + showU64(9223372036854775808) + " -> " + showU64(via_u64(lambda x: x, 9223372036854775808)))
    print("viaU64 id " + showU64(18446744073709551615) + " -> " + showU64(via_u64(lambda x: x, 18446744073709551615)))
    print("viaU64 k " + showU64(0) + " -> " + showU64(via_u64(lambda x: 18446744073709551615, 0)))
    print("viaU64 k " + showU64(18446744073709551615) + " -> " + showU64(via_u64(lambda x: 0, 18446744073709551615)))
    print("viaChar id " + showChar(97) + " -> " + showChar(via_char(lambda x: x, 97)))
    print("viaChar id " + showChar(55295) + " -> " + showChar(via_char(lambda x: x, 55295)))
    print("viaChar id " + showChar(57344) + " -> " + showChar(via_char(lambda x: x, 57344)))
    print("viaChar id " + showChar(65535) + " -> " + showChar(via_char(lambda x: x, 65535)))
    print("viaChar id " + showChar(65536) + " -> " + showChar(via_char(lambda x: x, 65536)))
    print("viaChar id " + showChar(128512) + " -> " + showChar(via_char(lambda x: x, 128512)))
    print("viaChar id " + showChar(1114111) + " -> " + showChar(via_char(lambda x: x, 1114111)))
    print("viaChar k " + showChar(97) + " -> " + showChar(via_char(lambda x: 128512, 97)))
    print("viaChar k " + showChar(128512) + " -> " + showChar(via_char(lambda x: 97, 128512)))
    print("viaChar k " + showChar(128512) + " -> " + showChar(via_char(lambda x: 1114111, 128512)))
    print("viaStr id " + showStr("") + " -> " + showStr(via_str(lambda x: x, "")))
    print("viaStr id " + showStr("\U000000e9") + " -> " + showStr(via_str(lambda x: x, "\U000000e9")))
    print("viaStr id " + showStr("\U0001f600\U00000078") + " -> " + showStr(via_str(lambda x: x, "\U0001f600\U00000078")))
    print("viaStr id " + showStr("\U00000061\U00000000\U00000062") + " -> " + showStr(via_str(lambda x: x, "\U00000061\U00000000\U00000062")))
    print("viaStr id " + showStr("\U000000ff\U0001f600\U0000ffff") + " -> " + showStr(via_str(lambda x: x, "\U000000ff\U0001f600\U0000ffff")))
    print("viaStr k " + showStr("\U00000061\U00000062\U00000063") + " -> " + showStr(via_str(lambda x: "", "\U00000061\U00000062\U00000063")))
    print("viaStr k " + showStr("") + " -> " + showStr(via_str(lambda x: "\U0001f600", "")))
    print("viaStr k " + showStr("\U0001f600") + " -> " + showStr(via_str(lambda x: "\U00000061\U00000062\U00000063", "\U0001f600")))
    print("viaBool id " + showBool(True) + " -> " + showBool(via_bool(lambda x: x, True)))
    print("viaBool id " + showBool(False) + " -> " + showBool(via_bool(lambda x: x, False)))
    print("viaBool k " + showBool(True) + " -> " + showBool(via_bool(lambda x: False, True)))
    print("viaBool k " + showBool(False) + " -> " + showBool(via_bool(lambda x: True, False)))


if __name__ == "__main__":
    main()
