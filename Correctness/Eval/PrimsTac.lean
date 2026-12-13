import Correctness.Eval.Prims

/-!
# The arm tactic (proposals/proofs-0.8.md, M1)

`arm_go` closes a `GoodAt` goal for one primitive arm after the arm has been
reduced to its `do` block (`unfold evalPrimArms; dsimp only`): binds of
`GoodAt` pieces, `match`/`if` splits, the fuel-free helpers (`solve_equiv`), the
closure calls (`hG`) and the higher-order helpers (`mapM`, `foldlM`, the
merges, the searches).
-/

namespace Correctness.Eval

open Leanto.IR Leanto.IR.Eval

/-- `GoodAt` for a `forIn` over a list whose body is `GoodAt` at every element. -/
theorem goodAt_forIn_list {α β : Type} {F : Nat → α → β → EvalM (ForInStep β)} {n : Nat}
    (hF : ∀ a b, GoodAt (fun j => F j a b) n) :
    ∀ (xs : List α) (init : β), GoodAt (fun j => forIn xs init (F j)) n
  | [], init => by
    simp only [List.forIn_nil]
    exact goodAt_const (equiv_pure init) n
  | a :: xs, init => by
    simp only [List.forIn_cons]
    refine goodAt_bind (hF a init) (fun st => ?_)
    cases st with
    | done b => exact goodAt_const (equiv_pure b) n
    | yield b => exact goodAt_forIn_list hF xs b

/-- The index loop of `list_map_idx` (`evalPrimArms.go`): `GoodAt` when the closure
calls are, for the closure `f` the arm binds. -/
theorem goodAt_mapIdxGo {G : Nat → Val → List Val → EvalM Val} {n : Nat}
    (hG : ∀ f xs, GoodAt (fun j => G j f xs) n) (f : Val) :
    ∀ (i : Nat) (xs : List Val), GoodAt (fun j => evalPrimArms.go (G j) f i xs) n
  | _, [] => by
    simp only [evalPrimArms.go]
    exact goodAt_const (equiv_pure _) n
  | i, x :: rest => by
    simp only [evalPrimArms.go]
    refine goodAt_bind (hG f [.nat i, x]) (fun v => ?_)
    refine goodAt_bind (goodAt_mapIdxGo hG f (i + 1) rest) (fun vs => ?_)
    exact goodAt_const (equiv_pure _) n

/-- The arm tactic (see the module comment). `h` is the closure hypothesis. -/
macro "arm_go " h:ident : tactic => `(tactic| repeat' first
  | (apply goodAt_const; solve_equiv; done)
  | exact $h _ _
  | exact goodAt_decideAll $h _ _
  | exact goodAt_mergeM' $h _ _ _
  | exact goodAt_mapIdxGo $h _ _ _
  | refine goodAt_searchFwd' _ _ (fun _ => ?_)
  | refine goodAt_searchRev _ _ (fun _ => ?_)
  | refine goodAt_forIn_list (fun _ _ => ?_) _ _
  | exact goodAt_mergeSortM' $h _ _
  | refine goodAt_foldlM (fun _ _ => ?_) _ _
  | refine goodAt_foldrM (fun _ _ => ?_) _ _
  | refine goodAt_mapM (fun _ => ?_) _
  | refine goodAt_bind ?_ (fun _ => ?_)
  | split)

end Correctness.Eval
