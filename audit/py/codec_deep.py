"""JSON codecs at depth: valid deep values, and hostile deeply nested JSON.
    python3 audit/py/codec_deep.py"""
import sys, json
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from gen import leanto_rt as rt
from gen.probe import deep as d

def chain_json(n):  # Chain is `{"tag":"cons","h":"0","t":...}`
    return '{"tag":"cons","h":"0","t":' * n + '{"tag":"nil"}' + "}" * n

for n in [900, 5000, 20000]:
    try:
        c = d.chain_codec.decode(chain_json(n))
        print(f"decode Chain depth {n}: ok")
        print(f"  encode it back: {len(d.chain_codec.encode(c))} chars")
    except BaseException as e:
        print(f"decode/encode Chain depth {n}: {type(e).__name__}: {str(e)[:100]}")

# hostile input: deeply nested arrays where a List Nat is expected
for n in [10_000, 200_000]:
    try:
        rt.list_codec(rt.nat_codec).decode("[" * n + "]" * n)
    except rt.DecodeError as e:
        print(f"[[[...]]] depth {n} as List Nat: DecodeError ({str(e)[:80]})")
    except BaseException as e:
        print(f"[[[...]]] depth {n} as List Nat: {type(e).__name__} escapes (not a DecodeError): {str(e)[:80]}")
