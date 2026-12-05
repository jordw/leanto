import Leanto
namespace Probe.Conv
@[leanto] def c1 (x : UInt8) : UInt32 := x.toUInt32
@[leanto] def c2 (x : UInt64) : UInt8 := x.toUInt8
@[leanto] def c3 (x : Nat) : UInt64 := x.toUInt64
@[leanto] def c4 (x : UInt32) : Nat := x.toNat
@[leanto] def report : List String :=
  [toString (c1 200).toNat, toString (c2 300).toNat, toString (c3 (2^64 + 5)).toNat, toString (c4 7)]
end Probe.Conv
