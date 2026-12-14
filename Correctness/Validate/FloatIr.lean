-- Typed transcription of Fixtures.Float's plain IR (leanto dump-ir --lean Fixtures.Float).
-- Generated: do not edit. Each `_ir` has its function's Lean signature; a refused
-- function has no definition, and the line above it says why.
-- transcribed: 35, refused: 0
import Fixtures.Float

-- The printer names every `if` hypothesis and match variable, used or not.
set_option linter.unusedVariables false

def Fixtures.Float.nan_ir : _root_.Float :=
  (_root_.Float.ofBits (9221120237041090560 : _root_.UInt64))

def Fixtures.Float.inf_ir : _root_.Float :=
  (_root_.Float.ofBits (9218868437227405312 : _root_.UInt64))

def Fixtures.Float.negInf_ir : _root_.Float :=
  (_root_.Float.neg ((_root_.Float.ofBits (9218868437227405312 : _root_.UInt64))))

def Fixtures.Float.add_ir (a : _root_.Float) (b : _root_.Float) : _root_.Float :=
  (_root_.Float.add (a) (b))

def Fixtures.Float.sub_ir (a : _root_.Float) (b : _root_.Float) : _root_.Float :=
  (_root_.Float.sub (a) (b))

def Fixtures.Float.mul_ir (a : _root_.Float) (b : _root_.Float) : _root_.Float :=
  (_root_.Float.mul (a) (b))

def Fixtures.Float.div_ir (a : _root_.Float) (b : _root_.Float) : _root_.Float :=
  (_root_.Float.div (a) (b))

def Fixtures.Float.neg_ir (x : _root_.Float) : _root_.Float :=
  (_root_.Float.neg (x))

def Fixtures.Float.abs_ir (x : _root_.Float) : _root_.Float :=
  (_root_.Float.abs (x))

def Fixtures.Float.minf_ir (a : _root_.Float) (b : _root_.Float) : _root_.Float :=
  (_root_.Float.minimum (a) (b))

def Fixtures.Float.maxf_ir (a : _root_.Float) (b : _root_.Float) : _root_.Float :=
  (_root_.Float.maximum (a) (b))

def Fixtures.Float.sqrt_ir (x : _root_.Float) : _root_.Float :=
  (_root_.Float.sqrt (x))

def Fixtures.Float.pow_ir (a : _root_.Float) (b : _root_.Float) : _root_.Float :=
  (_root_.Float.pow (a) (b))

def Fixtures.Float.pow2_ir (n : _root_.Nat) : _root_.Float :=
  (_root_.Float.pow ((_root_.Float.ofScientific (20) (true) (1))) ((_root_.Float.ofNat (n))))

def Fixtures.Float.floor_ir (x : _root_.Float) : _root_.Float :=
  (_root_.Float.floor (x))

def Fixtures.Float.ceil_ir (x : _root_.Float) : _root_.Float :=
  (_root_.Float.ceil (x))

def Fixtures.Float.round_ir (x : _root_.Float) : _root_.Float :=
  (_root_.Float.round (x))

def Fixtures.Float.isNaN_ir (x : _root_.Float) : _root_.Bool :=
  (_root_.Float.isNaN (x))

def Fixtures.Float.isInf_ir (x : _root_.Float) : _root_.Bool :=
  (_root_.Float.isInf (x))

def Fixtures.Float.isFinite_ir (x : _root_.Float) : _root_.Bool :=
  (_root_.Float.isFinite (x))

def Fixtures.Float.toU8_ir (x : _root_.Float) : _root_.UInt8 :=
  (_root_.Float.toUInt8 (x))

def Fixtures.Float.toU16_ir (x : _root_.Float) : _root_.UInt16 :=
  (_root_.Float.toUInt16 (x))

def Fixtures.Float.toU32_ir (x : _root_.Float) : _root_.UInt32 :=
  (_root_.Float.toUInt32 (x))

def Fixtures.Float.toU64_ir (x : _root_.Float) : _root_.UInt64 :=
  (_root_.Float.toUInt64 (x))

def Fixtures.Float.ofNat_ir (n : _root_.Nat) : _root_.Float :=
  (_root_.Float.ofNat (n))

def Fixtures.Float.ofNatBits_ir (n : _root_.Nat) : _root_.UInt64 :=
  (_root_.Float.toBits ((_root_.Float.ofNat (n))))

def Fixtures.Float.ofInt_ir (n : _root_.Int) : _root_.Float :=
  (_root_.Float.ofInt (n))

def Fixtures.Float.ofScientificBits_ir (m : _root_.Nat) (s : _root_.Nat) (e : _root_.Nat) : _root_.UInt64 :=
  (_root_.Float.toBits ((_root_.Float.ofScientific (m) ((decide (s = 1))) (e))))

def Fixtures.Float.toStr_ir (x : _root_.Float) : _root_.String :=
  (_root_.Float.toString (x))

def Fixtures.Float.bits_ir (x : _root_.Float) : _root_.UInt64 :=
  (_root_.Float.toBits (x))

def Fixtures.Float.fromBits_ir (b : _root_.UInt64) : _root_.Float :=
  (_root_.Float.ofBits (b))

def Fixtures.Float.eq_ir (a : _root_.Float) (b : _root_.Float) : _root_.Bool :=
  (_root_.Float.beq (a) (b))

def Fixtures.Float.ne_ir (a : _root_.Float) (b : _root_.Float) : _root_.Bool :=
  (_root_.Bool.not ((_root_.Float.beq (a) (b))))

def Fixtures.Float.lt_ir (a : _root_.Float) (b : _root_.Float) : _root_.Bool :=
  (decide (a < b))

def Fixtures.Float.le_ir (a : _root_.Float) (b : _root_.Float) : _root_.Bool :=
  (decide (a ≤ b))

