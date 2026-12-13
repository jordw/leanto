-- Typed transcription of Fixtures.Numbers's plain IR (leanto dump-ir --lean Fixtures.Numbers).
-- Generated: do not edit. Each `_ir` has its function's Lean signature; a refused
-- function has no definition, and the line above it says why.
-- transcribed: 12, refused: 0
import Fixtures.Numbers

-- The printer names every `if` hypothesis and match variable, used or not.
set_option linter.unusedVariables false

def Fixtures.Numbers.divMod_ir (a : _root_.Int) (b : _root_.Int) : (_root_.Int × _root_.Int) :=
  (_root_.Prod.mk ((_root_.Int.ediv (a) (b))) ((_root_.Int.emod (a) (b))))

def Fixtures.Numbers.intOps_ir (a : _root_.Int) (b : _root_.Int) : _root_.Int :=
  (_root_.Int.sub ((_root_.Int.add ((_root_.Int.neg (a))) ((_root_.Int.mul (b) ((_root_.Int.ofNat (2))))))) ((_root_.Int.sub (a) (b))))

def Fixtures.Numbers.clampToNat_ir (a : _root_.Int) : _root_.Nat :=
  (_root_.Int.toNat (a))

def Fixtures.Numbers.absDiff_ir (a : _root_.Nat) (b : _root_.Nat) : _root_.Nat :=
  (_root_.Int.natAbs ((_root_.Int.sub ((_root_.Int.ofNat (a))) ((_root_.Int.ofNat (b))))))

def Fixtures.Numbers.isNeg_ir (a : _root_.Int) : _root_.Bool :=
  (decide (a < (_root_.Int.ofNat (0))))

def Fixtures.Numbers.sign_ir (x : _root_.Int) : _root_.Int :=
  (if h0 : 0 ≤ x then ((let a : _root_.Nat := (_root_.Int.toNat (x)); (if h1 : a = 0 then ((_root_.Int.ofNat (0))) else ((_root_.Int.ofNat (1)))))) else ((_root_.Int.neg ((_root_.Int.ofNat (1))))))

def Fixtures.Numbers.wrap64_ir (a : _root_.UInt64) (b : _root_.UInt64) : _root_.UInt64 :=
  (_root_.UInt64.add ((_root_.UInt64.mul (a) (b))) (1))

def Fixtures.Numbers.wrap8_ir (a : _root_.UInt8) (b : _root_.UInt8) : _root_.UInt8 :=
  (_root_.UInt8.sub (a) (b))

def Fixtures.Numbers.mix_ir (a : _root_.UInt32) : _root_.UInt32 :=
  (_root_.UInt32.xor ((_root_.UInt32.shiftLeft (a) (5))) ((_root_.UInt32.land ((_root_.UInt32.shiftRight (a) (3))) (65535))))

def Fixtures.Numbers.u8ToNat_ir (a : _root_.UInt8) : _root_.Nat :=
  ((_root_.UInt8.toNat (a)) + 1)

def Fixtures.Numbers.natToU16_ir (n : _root_.Nat) : _root_.UInt16 :=
  (_root_.UInt16.ofNat (n))

def Fixtures.Numbers.udiv_ir (a : _root_.UInt32) (b : _root_.UInt32) : (_root_.UInt32 × _root_.UInt32) :=
  (_root_.Prod.mk ((_root_.UInt32.div (a) (b))) ((_root_.UInt32.mod (a) (b))))

