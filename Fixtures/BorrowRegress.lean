import Leanto
import Std.Data.HashMap

/-! Candidates for the Rust `E0505` class (a borrow that outlives a move of
the same value in generated code), generated in the rs lane both by value and
with `--borrow-params` (tests/lanes/build.sh, tests/lanes/rs.sh): Rust's
borrow checker must accept each function under both ABIs. The functions are
plain Lean, so they would run in the five other languages too. -/

namespace Fixtures.BorrowRegress

@[leanto] structure Pool where
  items : Array Nat
  log : List Nat

abbrev M := Std.HashMap Nat Nat

/-- A mutating receiver (in-place `&mut`) and a move of the same value in one
statement: `h.insert k v` updates `h` and `h` is then moved out. -/
@[leanto] def recv_mut_then_move (h : M) (k v : Nat) : M × M :=
  (h.insert k v, h)

/-- An array pushed in place and then moved out in the same tuple. -/
@[leanto] def arr_inplace_then_move (xs : Array Nat) (x : Nat) : Array Nat × Array Nat :=
  (xs.push x, xs)

/-- A `String` appended in place (receiver) and its other end used again. -/
@[leanto] def str_inplace_and_reuse (a b c : String) : String :=
  a ++ b ++ c

/-- A closure over a value the same statement passes by value. -/
@[leanto] def closure_capture_and_arg (xs : List Nat) (cap : Nat) : Nat :=
  (xs.filter (fun x => x > cap)).length + cap

/-- A loop that reads a borrowed parameter and moves a rebuilt value. -/
@[leanto] def loop_borrow_param_and_move (pool : Pool) (n : Nat) : Pool :=
  (List.range n).foldl (fun p i => { p with log := i :: p.log }) pool

/-- A parameter captured by an in-place closure and also passed by value
inside it: `readsOnlyB` treats a closure capture (`inLam`) as never moved,
which must not let the parameter be emitted `&T` if it is actually passed
by value. -/
@[leanto] def consume_pool (pool : Pool) : Nat :=
  pool.items.size

@[leanto] def capture_and_move_out (pool : Pool) (xs : List Nat) : Nat :=
  xs.foldl (fun acc _ => consume_pool pool + acc) 0

end Fixtures.BorrowRegress
