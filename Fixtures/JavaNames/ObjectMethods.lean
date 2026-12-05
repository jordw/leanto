import Leanto

/-! Functions named like `java.lang.Object`'s methods: static methods in
Java, which cannot hide the instance methods (`hashCode()`, `wait(long)`). -/

namespace Fixtures.JavaNames.ObjectMethods

@[leanto] def hashCode : Nat := 42
@[leanto] def toString : String := "x"
@[leanto] def getClass : Nat := 1
@[leanto] def notify : Nat := 2
@[leanto] def notifyAll : Nat := 3
@[leanto] def wait (ms : UInt64) : UInt64 := ms + 1
@[leanto] def equals (s : String) : Bool := s == "x"
@[leanto] def clone : Nat := 4
@[leanto] def finalize : Nat := 5

@[leanto] def useAll (ms : UInt64) : Nat :=
  hashCode + toString.length + getClass + notify + notifyAll + (wait ms).toNat +
    (if equals "x" then 1 else 0) + clone + finalize

end Fixtures.JavaNames.ObjectMethods
