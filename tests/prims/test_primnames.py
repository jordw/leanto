"""Tests for tests/prims/primnames.py's reader (run in lane build).

The reader finds `Prim`'s constructors by reading its source. A constructor
line carrying a trailing comment (`| foo -- comment`) must still be seen: a
primitive the reader misses is a primitive no check looks for, so a new one
with no runtime symbol would pass. The wrapper constructors that take the
family as data (`Prim.float (op : FloatPrim)`, `Prim.uint bits op`) are not
fixed-name primitives and must not be counted, but any other constructor
must be seen however it is laid out: two on one line (`| nat_gcdx |
zz_new_op`), or taking arguments (`| zz_new_op (n : Nat)`).

Also tests check.py's `printed_by_ctor`: an arm matching only literal
arguments does not print an op for general calls.
"""

import importlib.util
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import primnames  # noqa: E402

SYNTHETIC = '''
inductive FloatPrim where
  | add -- binary addition
  | neg -- unary negation
  /-- absolute value -/
  | abs
  | of_bits
deriving BEq

inductive TmapPrim where
  | get -- a lookup
  | size
deriving BEq

inductive Prim where
  | nat_add -- the addition primitive
  | nat_sub
  -- a comment line of its own
  | float (op : FloatPrim) -- wrapped, not a fixed name
  | tmap (op : TmapPrim)
  | uint (bits : Nat) (op : String)
  | sint (bits : Nat) (op : String)
  | «&lam» -- a name Lean needs guillemets for
  | map_empty
deriving BEq, DecidableEq
'''


class PrimNamesTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.old = primnames.PRIM_LEAN
        primnames.PRIM_LEAN = Path(self.tmp.name) / "Prim.lean"
        primnames.PRIM_LEAN.write_text(SYNTHETIC)

    def tearDown(self):
        primnames.PRIM_LEAN = self.old
        self.tmp.cleanup()

    def test_commented_constructor_lines_are_seen(self):
        self.assertEqual(
            primnames.prim_names(),
            {"float_add", "float_neg", "float_abs", "float_of_bits",
             "tmap_get", "tmap_size", "nat_add", "nat_sub", "&lam", "map_empty"},
        )

    def test_two_constructors_on_one_line_are_seen(self):
        primnames.PRIM_LEAN.write_text(SYNTHETIC.replace(
            "  | nat_sub\n", "  | nat_gcdx | zz_new_op\n"))
        self.assertEqual(
            primnames.prim_names(),
            {"float_add", "float_neg", "float_abs", "float_of_bits",
             "tmap_get", "tmap_size", "nat_add", "nat_gcdx", "zz_new_op",
             "&lam", "map_empty"},
        )

    def test_constructor_with_arguments_is_seen(self):
        primnames.PRIM_LEAN.write_text(SYNTHETIC.replace(
            "  | map_empty\n", "  | map_empty\n  | zz_new_op (n : Nat)\n"))
        names = primnames.prim_names()
        self.assertIn("zz_new_op", names)
        # the family wrappers are still not fixed names
        for w in ("float", "tmap", "uint", "sint"):
            self.assertNotIn(w, names)


def _load_check():
    spec = importlib.util.spec_from_file_location(
        "primcheck", Path(__file__).with_name("check.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


class PrintedByCtorTest(unittest.TestCase):
    region = """
  | .zz_new_op, [.lit (.nat k)] => return (toString k, 20)
  | .nat_add, [a, b] => return (s!"{a}+{b}", 14)
  | .n53_lit, [.lit (.nat k)] => return (toString k, 20)
"""

    @classmethod
    def setUpClass(cls):
        cls.check = _load_check()

    def test_literal_only_arm_does_not_print(self):
        self.assertFalse(self.check.printed_by_ctor(self.region, "zz_new_op"))
        self.assertFalse(
            self.check.printed(self.region, self.check.rewrites(self.region), "zz_new_op"))

    def test_general_arm_prints(self):
        self.assertTrue(self.check.printed_by_ctor(self.region, "nat_add"))

    def test_literal_by_construction_op_prints(self):
        # n53_lit is emitted only with a literal argument (check.py LITERAL_ONLY_OK)
        rw = self.check.rewrites(self.region)
        self.assertTrue(self.check.printed(self.region, rw, "n53_lit"))


if __name__ == "__main__":
    unittest.main()
