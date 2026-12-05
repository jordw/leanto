import Leanto
/-! Identifier collisions in the Go backend. -/
namespace Probe.Names

-- a helper (not @[leanto], so unexported in Go) named `init`
def init (n : Nat) : Nat := n + 100
@[leanto] def useInit (n : Nat) : Nat := init n

-- exported functions whose Go names collide
@[leanto] def fooBar (n : Nat) : Nat := n + 1
@[leanto] def foo_bar (n : Nat) : Nat := n + 2

#eval (useInit 1, fooBar 0, foo_bar 0)
end Probe.Names
