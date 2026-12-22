import Leanto.Backend.TypeScript.Runtime
import Leanto.Backend.TypeScript.ModelStep
/-!
# The functions of rt.ts give what the model of generated code says

`jop` (Leanto/Verification/JS.lean) says what an operation gives, and is proved to agree with Lean. Here, the code in
rt.ts gives the same. TS.lean has the arithmetic.
-/
namespace Leanto.Backend.TypeScript
open Correctness.Runtime

/-- rt.ts as a module: it imports nothing. -/
abbrev rtModule : Module := ⟨rt, []⟩

theorem ev_condT {M ρ c a b w} (h : Evals M ρ c (.bool true)) (h' : Evals M ρ a w) : Evals M ρ (.cond c a b) w := ev_cond h h'
theorem ev_condF {M ρ c a b w} (h : Evals M ρ c (.bool false)) (h' : Evals M ρ b w) : Evals M ρ (.cond c a b) w := ev_cond h h'
theorem runs_ifT {M ρ c a b ss w} (h : Evals M ρ c (.bool true)) (h' : Runs M ρ a (.ret w)) : Runs M ρ (.ifS c a b :: ss) (.ret w) :=
  runs_if_ret h h'
/-- An `if` without an `else`, whose test fails. -/
theorem runs_ifF {M ρ c a ss r} (h : Evals M ρ c (.bool false)) (h' : Runs M ρ ss r) : Runs M ρ (.ifS c a none :: ss) r :=
  runs_if_next h runs_nil (by simpa [Env.pop] using h')

/-- An operator at values that are known, by what is known of them. -/
macro "op_value" : tactic => `(tactic| first
  | (simp only [binop, String.reduceEq, reduceIte, *]; rfl)
  | (simp [binop, *]; done))
/-- The value of an expression, a part at a time; of `c ? a : b`, the side that the hypotheses choose. -/
syntax "ev" : tactic
macro_rules | `(tactic| ev) => `(tactic| first
  | exact ev_id rfl | exact ev_big | exact ev_bool | exact ev_null
  | (refine ev_condT ?_ ?_; (· ev); (· ev))
  | (refine ev_condF ?_ ?_; (· ev); (· ev))
  | (apply ev_neg; ev)
  | (apply ev_op; (· ev); (· ev); (· op_value); (· decide); (· decide)))
/-- The run of some statements that return. -/
syntax "steps" : tactic
macro_rules | `(tactic| steps) => `(tactic| first
  | (apply runs_ret; ev)
  | (refine runs_ifT ?_ ?_; (· ev); (· steps))
  | (refine runs_ifF ?_ ?_; (· ev); (· steps))
  | (apply runs_const; (· ev); (· steps)))
/-- A call of a function of rt.ts. -/
macro "run_rt" : tactic => `(tactic| (refine calls rfl rfl rfl ?_; dsimp only [List.zip, List.zipWith]; steps))

theorem natSub_rt (a b : Int) : Calls rtModule "natSub" [.big a, .big b] (.big (TS.natSub a b)) := by
  by_cases h : b < a <;> simp only [TS.natSub, gt_iff_lt, h, ite_true, ite_false] <;> run_rt
theorem natDiv_rt (a b : Int) : Calls rtModule "natDiv" [.big a, .big b] (.big (TS.natDiv a b)) := by
  by_cases h : b = 0 <;> simp only [TS.natDiv, h, ite_true, ite_false] <;> run_rt
theorem natMod_rt (a b : Int) : Calls rtModule "natMod" [.big a, .big b] (.big (TS.natMod a b)) := by
  by_cases h : b = 0 <;> simp only [TS.natMod, h, ite_true, ite_false] <;> run_rt
theorem intToNat_rt (a : Int) : Calls rtModule "intToNat" [.big a] (.big (TS.intToNat a)) := by
  by_cases h : a < 0 <;> simp only [TS.intToNat, h, ite_true, ite_false] <;> run_rt
theorem intDiv_rt (a b : Int) : Calls rtModule "intDiv" [.big a, .big b] (.big (TS.intDiv a b)) := by
  by_cases h : b = 0 <;> by_cases h1 : 0 ≤ a.tmod b <;> by_cases h2 : 0 < b <;>
    simp only [TS.intDiv, h, h1, h2, ite_true, ite_false] <;> run_rt
theorem intMod_rt (a b : Int) : Calls rtModule "intMod" [.big a, .big b] (.big (TS.intMod a b)) := by
  by_cases h : b = 0 <;> by_cases h1 : 0 ≤ a.tmod b <;> by_cases h2 : 0 < b <;>
    simp only [TS.intMod, h, h1, h2, ite_true, ite_false] <;> run_rt

end Leanto.Backend.TypeScript
