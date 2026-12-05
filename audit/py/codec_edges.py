"""JSON codec edge cases (hostile or large input).
    python3 audit/py/codec_edges.py"""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from gen import leanto_rt as rt
from gen.probe import host as h

def attempt(label, f):
    try:
        print(f"{label}: ok -> {str(f())[:80]}")
    except rt.DecodeError as e:
        print(f"{label}: DecodeError: {str(e)[:100]}")
    except BaseException as e:
        print(f"{label}: {type(e).__name__} (not a DecodeError): {str(e)[:100]}")

big = "9" * 5000
attempt("decode Nat of 5000 digits (valid per §3.5)", lambda: rt.nat_codec.decode(f'"{big}"') % 7)
attempt("decode Int of -5000 digits", lambda: rt.int_codec.decode(f'"-{big}"') % 7)
attempt("encode Nat 10**5000", lambda: rt.nat_codec.encode(10**5000)[:10])
attempt("decode UInt64 of 5000 digits", lambda: rt.uint_codec(64).decode(f'"{big}"'))
attempt("decode Item with qty of 5000 digits", lambda: h.item_codec.decode(f'{{"name":"a","qty":"{big}"}}'))
attempt("decode Nat53 from a JSON number of 5000 digits", lambda: rt.n53_codec.decode(big))
attempt("decode [[[...]]] 100k deep as List Nat", lambda: rt.list_codec(rt.nat_codec).decode("[" * 100000 + "]" * 100000))
attempt("duplicate object key (last wins, as JSON.parse)", lambda: h.item_codec.decode('{"name":"a","qty":"1","qty":"2"}'))
attempt("duplicate map key", lambda: h.reg_codec.decode('{"m":[["a","1"],["a","2"]],"owner":"x"}'))
attempt("bytes with invalid UTF-8", lambda: rt.string_codec.decode(b'"\xff"'))
attempt("NaN", lambda: rt.n53_codec.decode("NaN"))
attempt("Nat53 1e300", lambda: rt.n53_codec.decode("1e300"))
attempt("Nat53 -0.0", lambda: rt.n53_codec.decode("-0.0"))
attempt("Nat53 1.0", lambda: rt.n53_codec.decode("1.0"))
attempt("Nat '0x10'", lambda: rt.nat_codec.decode('"0x10"'))
attempt("Nat '٣' (Arabic-Indic digit)", lambda: rt.nat_codec.decode('"٣"'))
attempt("Char astral via surrogate-pair escape", lambda: rt.char_codec.decode('"\\ud83d\\ude00"'))
attempt("String lone surrogate escape", lambda: rt.string_codec.decode('"\\ud800"'))
attempt("Except with both keys", lambda: rt.except_codec(rt.nat_codec, rt.nat_codec).decode('{"ok":"1","error":"2"}'))
attempt("Option(Option Nat) {some:null}", lambda: rt.boxed_option_codec(rt.option_codec(rt.nat_codec)).decode('{"some":null}'))
attempt("enum 'blue'", lambda: h.color_codec.decode('"blue"'))
attempt("union with tag 'toString'", lambda: h.shape_codec.decode('{"tag":"toString"}'))
