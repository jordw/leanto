import Leanto.Backend.Go.GoRtInt
/-!
# Numbers read from their digits, as num.go does it
-/
namespace Leanto.Backend.Go.Rt
open RuntimeGo HostGo Leanto.Verification
open Check.Read (X)
attribute [local congr] c_bind c_map

theorem at_natFromString : rt.find? (·.name == "NatFromString") = some (go_rt_function "NatFromString") := by rfl
theorem at_intFromString : rt.find? (·.name == "IntFromString") = some (go_rt_function "IntFromString") := by rfl
theorem not_here : rt.find? (·.name == "new big.Int") = none := by rfl
attribute [local irreducible] rt rtConsts words
set_option maxRecDepth 4000
variable {h : Nat → List V → Option V} {more : Nat → Nat}
theorem new_big : news.lookup "new big.Int" = some "big.Int" := by rfl
theorem zero_big {H : Heap} : zero "big.Int" H = some (.big 0 false, H) := by rfl
macro "digs" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| runs [not_here, not_const, new_big, zero_big, get0, set0, bigM, memory, builtin, $ts,*])

theorem natFromString_is {H : Heap} {s : List Char} {m : Nat} (hs : decimal s = some m) : Gives (rtMod h more) H "NatFromString" [.s s] (natV (natOwned m)) := by
  refine ⟨H ++ [usedN m], ⟨_, rfl⟩, 100, fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ := up hn
  have e : signed s = some (m : Int) := decimal_signed hs
  have o := fun j (hj : 50 ≤ j) => owned (h := h) (more := more) (n := n + j) (H := H ++ [.big m false]) (a := H.length) (Int.natCast_nonneg m) get0 (by omega)
  rw [set0] at o
  have p : ¬ (m : Int).sign < 0 := by have := Int.sign_nonneg_iff.2 (Int.natCast_nonneg m); omega
  rw [call_is at_natFromString rfl]
  digs [at_natOwned, e, o, p, typed_nat]
theorem intFromString_is {H : Heap} {s : List Char} {i : Int} (e : signed s = some i) : Gives (rtMod h more) H "IntFromString" [.s s] (intV (intOwned i)) := by
  refine ⟨H ++ [usedI i], ⟨_, rfl⟩, 100, fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ := up hn
  have o := fun j (hj : 60 ≤ j) => intOwned_is (h := h) (more := more) (n := n + j) (H := H ++ [.big i false]) (a := H.length) get0 (by omega)
  rw [set0] at o
  rw [call_is at_intFromString rfl]
  digs [at_intOwned, e, o, typed_int]
end Leanto.Backend.Go.Rt
