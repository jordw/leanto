import Examples.Paxos
open Examples.Paxos
/-! Throwaway check: a tiny core language with a big-step meaning, and the original pickValue proved
by one rule per construct. Lambda-free: the fold over an inline lambda is a specialised function. -/
namespace Spike
inductive V where
  | nat (n : Nat) | str (s : String) | con (tag : Nat) (args : List V)
inductive E where
  | var (x : String) | con (tag : Nat) (args : List E) | call (f : String) (args : List E)
  | lt (a b : E) | eq (a b : E)
  | case (e : E) (arms : List (List String × E))
abbrev Prog := String → Option (List String × E)
abbrev Env := List (String × V)
def b2v (b : Bool) : V := .con b.toNat []
mutual
inductive Ev (P : Prog) : Env → E → V → Prop where
  | var {ρ x v} : ρ.lookup x = some v → Ev P ρ (.var x) v
  | con {ρ t es vs} : Evs P ρ es vs → Ev P ρ (.con t es) (.con t vs)
  | call {ρ f es vs ps b v} : Evs P ρ es vs → P f = some (ps, b) → Ev P (ps.zip vs) b v → Ev P ρ (.call f es) v
  | lt {ρ a b m n} : Ev P ρ a (.nat m) → Ev P ρ b (.nat n) → Ev P ρ (.lt a b) (b2v (decide (m < n)))
  | eq {ρ a b m n} : Ev P ρ a (.nat m) → Ev P ρ b (.nat n) → Ev P ρ (.eq a b) (b2v (decide (m = n)))
  | case {ρ e t vs arms xs b v} : Ev P ρ e (.con t vs) → arms[t]? = some (xs, b) →
      Ev P (xs.zip vs ++ ρ) b v → Ev P ρ (.case e arms) v
inductive Evs (P : Prog) : Env → List E → List V → Prop where
  | nil {ρ} : Evs P ρ [] []
  | cons {ρ e es v vs} : Ev P ρ e v → Evs P ρ es vs → Evs P ρ (e :: es) (v :: vs)
end
def eB (b : Ballot) : V := .con 0 [.nat b.round, .nat b.node]
def eP (p : Ballot × Value) : V := .con 0 [eB p.1, .str p.2]
def eO : Option (Ballot × Value) → V | none => .con 0 [] | some p => .con 1 [eP p]
def eI (p : NodeId × Option (Ballot × Value)) : V := .con 0 [.nat p.1, eO p.2]
def eL : List (NodeId × Option (Ballot × Value)) → V | [] => .con 0 [] | x :: xs => .con 1 [eI x, eL xs]
open E
def P : Prog
  | "pick" => some (["own", "ps"], .case (.call "fold" [.con 0 [], .var "ps"])
      [([], .var "own"), (["p"], .case (.var "p") [(["b", "v"], .var "v")])])
  | "fold" => some (["best", "ps"], .case (.var "ps") [([], .var "best"),
      (["x", "xs"], .case (.var "x") [(["i", "acc"], .call "fold" [
        .case (.var "best") [([], .var "acc"), (["b"], .case (.var "acc") [([], .con 1 [.var "b"]),
          (["a"], .case (.call "lt" [.case (.var "b") [(["q", "r"], .var "q")], .case (.var "a") [(["q", "r"], .var "q")]])
            [([], .con 1 [.var "b"]), ([], .con 1 [.var "a"])])])], .var "xs"])])])
  | "lt" => some (["a", "b"], .case (.var "a") [(["ar", "an"], .case (.var "b") [(["br", "bn"],
      .case (.lt (.var "ar") (.var "br")) [([], .case (.eq (.var "ar") (.var "br")) [([], .con 0 []),
        ([], .lt (.var "an") (.var "bn"))]), ([], .con 1 [])])])])
  | _ => none


/-- A branch on a Lean Bool: the only rule that needs a case split. -/
theorem Ev.ite {P ρ e e0 e1 v} {c : Bool} (h : Ev P ρ e (b2v c))
    (h0 : c = false → Ev P ρ e0 v) (h1 : c = true → Ev P ρ e1 v) :
    Ev P ρ (.case e [([], e0), ([], e1)]) v := by
  cases c
  · exact .case h rfl (h0 rfl)
  · exact .case h rfl (h1 rfl)

/-- One rule per construct, tried in order; nothing here looks at the shape of the Lean source. -/
macro "run" : tactic => `(tactic| repeat' (first
  | exact Evs.nil | apply Evs.cons | exact Ev.var rfl
  | exact Ev.lt (Ev.var rfl) (Ev.var rfl) | exact Ev.eq (Ev.var rfl) (Ev.var rfl)
  | apply Ev.con | apply Ev.case (Ev.var rfl) rfl))

theorem lt_ok {ρ ea eb} (a b : Ballot) (ha : Ev P ρ ea (eB a)) (hb : Ev P ρ eb (eB b)) :
    Ev P ρ (.call "lt" [ea, eb]) (b2v (a.lt b)) := by
  refine .call (.cons ha (.cons hb .nil)) rfl ?_
  run
  refine Ev.ite (.lt (.var rfl) (.var rfl)) (fun h => ?_) (fun h => ?_)
  · refine Ev.ite (.eq (.var rfl) (.var rfl)) (fun h' => ?_) (fun h' => ?_)
    · have : a.lt b = false := by simp_all [Ballot.lt]
      rw [this]; run
    · have : a.lt b = decide (a.node < b.node) := by simp_all [Ballot.lt]
      rw [this]; run
  · have : a.lt b = true := by simp_all [Ballot.lt]
    rw [this]; run

theorem pick_ok (own : Value) (ps : List (NodeId × Option (Ballot × Value))) :
    Ev P [("own", .str own), ("ps", eL ps)] (.call "pick" [.var "own", .var "ps"])
      (.str (pickValue own ps)) := by
  -- the fold, by induction on the list, for the source's own inline lambda
  have fold : ∀ (ps : List (NodeId × Option (Ballot × Value))) (best : Option (Ballot × Value)) ρ e1 e2,
      Ev P ρ e1 (eO best) → Ev P ρ e2 (eL ps) →
      Ev P ρ (.call "fold" [e1, e2]) (eO (ps.foldl (init := best) fun best (_, acc) =>
        match best, acc with
        | none, a => a
        | some b, some a => if b.1.lt a.1 then some a else some b
        | some b, none => some b)) := by
    intro ps
    induction ps with
    | nil => intro best ρ e1 e2 h1 h2; refine .call (.cons h1 (.cons h2 .nil)) rfl ?_; run
    | cons x xs ih =>
      intro best ρ e1 e2 h1 h2
      refine .call (.cons h1 (.cons h2 .nil)) rfl ?_
      obtain ⟨i, acc⟩ := x
      refine .case (.var rfl) rfl (.case (.var rfl) rfl (ih _ _ _ _ ?_ (.var rfl)))
      rcases best with _ | ⟨b, bv⟩ <;> rcases acc with _ | ⟨a, av⟩
      · run
      · run
      · run
      · refine .case (.var rfl) rfl (.case (.var rfl) rfl ?_)
        refine Ev.ite (lt_ok b a (by run) (by run)) (fun h => ?_) (fun h => ?_) <;>
          (simp only [h]; run)
  refine .call (.cons (.var rfl) (.cons (.var rfl) .nil)) rfl ?_
  have h := fold ps none [("own", .str own), ("ps", eL ps)] (.con 0 []) (.var "ps") (.con .nil) (.var rfl)
  unfold pickValue
  dsimp only
  generalize List.foldl _ none ps = r at h ⊢
  rcases r with _ | ⟨b, v⟩
  · exact .case h rfl (.var rfl)
  · exact .case h rfl (.case (.var rfl) rfl (.var rfl))

#print axioms pick_ok
end Spike
