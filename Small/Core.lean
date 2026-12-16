/-!
# The small core (trial)

A first-order language with a big-step meaning. No function values, no
assignment, no loops. `Ev P ρ e v`: in program `P` and environment `ρ`, `e`
evaluates (and so terminates) to `v`.
-/
namespace Small
noncomputable section

/-- A value: a number, a string, or a constructor by its index. -/
inductive V where
  | nat (n : Nat) | str (s : String) | con (tag : Nat) (args : List V)

/-- How a Lean type's values are core values. -/
class Enc (α : Type) where
  enc : α → V
export Enc (enc)

instance : Enc Nat := ⟨.nat⟩
instance : Enc String := ⟨.str⟩
instance : Enc Bool := ⟨fun b => Bool.casesOn b (.con 0 []) (.con 1 [])⟩
instance {α} [Enc α] : Enc (Option α) := ⟨fun o => Option.casesOn o (.con 0 []) (fun a => .con 1 [enc a])⟩
instance {α β} [Enc α] [Enc β] : Enc (α × β) := ⟨fun p => Prod.casesOn p fun a b => .con 0 [enc a, enc b]⟩
instance {α} [Enc α] : Enc (List α) :=
  ⟨fun xs => List.rec (.con 0 []) (fun x _ r => .con 1 [enc x, r]) xs⟩

inductive E where
  | var (x : String)
  | lit (v : V)
  | let_ (x : String) (e b : E)
  | con (tag : Nat) (args : List E)
  | call (f : String) (args : List E)
  | natLt (a b : E) | natEq (a b : E) | natAdd (a b : E) | natMul (a b : E)
  | case (e : E) (arms : List (List String × E))

instance : Inhabited E := ⟨.lit (.nat 0)⟩

abbrev Prog := List (String × List String × E)
abbrev Env := List (String × V)

mutual
inductive Ev (P : Prog) : Env → E → V → Prop where
  | var {ρ x v} : ρ.lookup x = some v → Ev P ρ (.var x) v
  | lit {ρ v} : Ev P ρ (.lit v) v
  | let_ {ρ x e b v w} : Ev P ρ e v → Ev P ((x, v) :: ρ) b w → Ev P ρ (.let_ x e b) w
  | con {ρ t es vs} : Evs P ρ es vs → Ev P ρ (.con t es) (.con t vs)
  | call {ρ f es vs ps b v} : Evs P ρ es vs → P.lookup f = some (ps, b) → ps.length = vs.length →
      Ev P (ps.zip vs) b v → Ev P ρ (.call f es) v
  | natLt {ρ a b} {m n : Nat} : Ev P ρ a (enc m) → Ev P ρ b (enc n) → Ev P ρ (.natLt a b) (enc (decide (m < n)))
  | natEq {ρ a b} {m n : Nat} : Ev P ρ a (enc m) → Ev P ρ b (enc n) → Ev P ρ (.natEq a b) (enc (decide (m = n)))
  | natAdd {ρ a b} {m n : Nat} : Ev P ρ a (enc m) → Ev P ρ b (enc n) → Ev P ρ (.natAdd a b) (enc (m + n))
  | natMul {ρ a b} {m n : Nat} : Ev P ρ a (enc m) → Ev P ρ b (enc n) → Ev P ρ (.natMul a b) (enc (m * n))
  | case {ρ e t vs arms xs b v} : Ev P ρ e (.con t vs) → arms[t]? = some (xs, b) → xs.length = vs.length →
      Ev P (xs.zip vs ++ ρ) b v → Ev P ρ (.case e arms) v
inductive Evs (P : Prog) : Env → List E → List V → Prop where
  | nil {ρ} : Evs P ρ [] []
  | cons {ρ e es v vs} : Ev P ρ e v → Evs P ρ es vs → Evs P ρ (e :: es) (v :: vs)
end

/-- `if c then x else y`, from the Bool the condition decides. -/
theorem Ev.ite {P ρ t e0 e1} {α : Type} [Enc α] {c : Prop} [inst : Decidable c] {x y : α}
    (h : Ev P ρ t (enc (decide c))) (h1 : Ev P ρ e1 (enc x)) (h0 : Ev P ρ e0 (enc y)) :
    Ev P ρ (.case t [([], e0), ([], e1)]) (enc (if c then x else y)) := by
  by_cases hc : c
  · rw [ite_eq_left hc]; rw [decide_eq_true hc] at h; exact .case h rfl rfl h1
  · rw [ite_eq_right hc]; rw [decide_eq_false hc] at h; exact .case h rfl rfl h0

/-- The condition `b = true` of a Bool is the Bool. -/
theorem Ev.eqTrue {P ρ t} {b : Bool} [Decidable (b = true)] (h : Ev P ρ t (enc b)) :
    Ev P ρ t (enc (decide (b = true))) := by
  have : decide (b = true) = b := by cases b <;> simp
  rw [this]; exact h

end
end Small
