"""Tests for tests/prims/primnames.py's reader (run in lane build).

The reader finds `Prim`'s constructors by reading its source. A constructor
line carrying a trailing comment (`| foo -- comment`) must still be seen: a
primitive the reader misses is a primitive no check looks for, so a new one
with no runtime symbol would pass. Constructors that take arguments
(`Prim.float (op : FloatPrim)`, `Prim.uint bits op`) are not fixed-name
primitives and must not be counted.
"""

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


if __name__ == "__main__":
    unittest.main()
