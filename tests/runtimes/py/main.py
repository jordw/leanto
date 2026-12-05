"""A host program using two separately generated packages (cart_gen:
Examples.Cart, semver_gen: Examples.Semver; both `leanto gen --to py
--runtime package`) and the one runtime package they import, leanto_rt,
installed with pip from the repository's tag. Reads Lean's results
(Cases.lean) on stdin and prints them recomputed."""

import sys

import leanto_rt as rt
from cart_gen.examples.cart import line_item_codec, subtotal
from semver_gen.examples.semver import Version, satisfies, version_parse, version_to_string


def parsed(s: str) -> Version:
    v = version_parse(s)
    assert v is not None, s
    return v


def main() -> None:
    codec = rt.list_codec(line_item_codec)
    items = codec.decode("[]")
    for line in sys.stdin.read().splitlines():
        f = line.split("\t")
        match f[0]:
            case "items":
                items = codec.decode(f[1])
                print(f"items\t{codec.encode(items)}")
            case "subtotal":
                print(f"subtotal\t{subtotal(items)}")
            case "version":
                print(f"version\t{f[1]}\t{version_to_string(parsed(f[1]))}")
            case "satisfies":
                print(f"satisfies\t{f[1]}\t{f[2]}\t{str(satisfies(f[1], parsed(f[2]))).lower()}")
            case _:
                raise ValueError(f"unknown line: {line}")


main()
