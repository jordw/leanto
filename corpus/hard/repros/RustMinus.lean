import Leanto

/-! Repro: `t - half t` lowers to Rust as `&t - half(t)`: the borrow of `t` on the left
is still alive when `t` is moved into `half` on the right, so rustc rejects it
(E0505: cannot move out of `t` because it is borrowed). -/

namespace RustMinus

def half (x : Nat) : Nat := x / 2

@[leanto] def spare (t : Nat) : Nat := t - half t

end RustMinus
