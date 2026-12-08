"""The differential fuzzer's Python driver (port of tests/ts/fuzz.ts; see
tests/fuzz/README.md): reads cases (one JSON object per line: id, probe,
input) from a file and prints one result per line: the probe's output
encoded by the generated codec, `reject` when the input does not decode (a
DecodeError), or `crash` for anything else. bin/fuzz compares the results
with Lean's. Not a test file (pytest collects *_test.py only)."""

import sys
from collections.abc import Callable

from gen import leanto_rt as rt
from gen.fixtures import fuzz as F


def probe[I, O](in_c: rt.Codec[I], f: Callable[[I], O], out_c: rt.Codec[O]) -> Callable[[str], Callable[[], str]]:
    def decode(text: str) -> Callable[[], str]:
        x = in_c.decode(text)
        return lambda: out_c.encode(f(x))
    return decode


PROBES: dict[str, Callable[[str], Callable[[], str]]] = {
    "natProbe": probe(F.nat_in_codec, F.nat_probe, F.nat_out_codec),
    "intProbe": probe(F.int_in_codec, F.int_probe, F.int_out_codec),
    "uintProbe": probe(F.u_in_codec, F.uint_probe, F.u_out_codec),
    "sintProbe": probe(F.s_in_codec, F.sint_probe, F.s_out_codec),
    "optProbe": probe(F.opt_in_codec, F.opt_probe, F.opt_out_codec),
    "charProbe": probe(F.char_in_codec, F.char_probe, F.char_out_codec),
    "strProbe": probe(F.str_in_codec, F.str_probe, F.str_out_codec),
    "strsProbe": probe(F.op_in_codec, F.strs_probe, F.text_codec),
    "posProbe": probe(F.op_in_codec, F.pos_probe, F.text_codec),
    "casesProbe": probe(F.op_in_codec, F.cases_probe, F.text_codec),
    "listProbe": probe(F.list_in_codec, F.list_probe, F.list_out_codec),
    "mapProbe": probe(F.map_in_codec, F.map_probe, F.map_out_codec),
    "aliasProbe": probe(F.alias_in_codec, F.alias_probe, F.mach_codec),
    "echoRec": probe(F.rec_codec, F.echo_rec, F.rec_codec),
    "echoTree": probe(F.tree_in_codec, F.echo_tree, F.tree_in_codec),
    "treeSummary": probe(F.tree_in_codec, F.tree_summary, F.tree_stats_codec),
    "floatProbe": probe(F.float_in_codec, F.float_probe, F.float_out_codec),
}


def err_text(e: BaseException) -> str:
    return f"{type(e).__name__}: {e}"[:2000]


def run_case(c: F.FuzzCase) -> F.FuzzResult:
    p = PROBES.get(c.probe)
    if p is None:
        return F.FuzzResult(c.id, "crash", f"no probe {c.probe}")
    try:
        run = p(c.input)
    except rt.DecodeError as e:
        return F.FuzzResult(c.id, "reject", err_text(e))
    except BaseException as e:  # a RecursionError is a crash to report
        return F.FuzzResult(c.id, "crash", "decoding: " + err_text(e))
    try:
        return F.FuzzResult(c.id, "ok", run())
    except BaseException as e:
        return F.FuzzResult(c.id, "crash", err_text(e))


def main(path: str) -> None:
    with open(path, encoding="utf-8", newline="\n") as f:
        for line in f.read().split("\n"):
            if line:
                r = run_case(F.fuzz_case_codec.decode(line))
                sys.stdout.write(F.fuzz_result_codec.encode(r) + "\n")
                sys.stdout.flush()


if __name__ == "__main__":
    main(sys.argv[1])
