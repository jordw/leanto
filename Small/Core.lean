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
  | nat (n : Nat) | str (s : String) | con (tag : Nat) (args : List V) | arr (xs : List V)
  deriving Inhabited

/-- How a Lean type's values are core values. -/
class Enc (α : Type) where
  enc : α → V
export Enc (enc)

instance : Enc Nat := ⟨.nat⟩
instance : Enc UInt64 := ⟨fun x => .nat x.toNat⟩
instance : Enc String := ⟨.str⟩
instance : Enc Bool := ⟨fun b => Bool.casesOn b (.con 0 []) (.con 1 [])⟩
instance {α} [Enc α] : Enc (Option α) := ⟨fun o => Option.casesOn o (.con 0 []) (fun a => .con 1 [enc a])⟩
instance {α β} [Enc α] [Enc β] : Enc (α × β) := ⟨fun p => Prod.casesOn p fun a b => .con 0 [enc a, enc b]⟩
instance {α} [Enc α] : Enc (List α) :=
  ⟨fun xs => List.rec (.con 0 []) (fun x _ r => .con 1 [enc x, r]) xs⟩
instance {α} [Enc α] : Enc (Array α) := ⟨fun xs => .arr (xs.toList.map enc)⟩

/-- The operations a language provides. -/
inductive Op where
  | natAdd | natSub | natMul | natDiv | natMod | natLt | natLe | natEq
  | strEq | strAppend | natRepr
  | u64OfNat | u64Add | u64Mul | u64Shr | u64ToNat
  | arrEmpty | arrSize | arrGet | arrSet | arrPush
  deriving Repr, DecidableEq, Inhabited

def vBool (b : Bool) : V := enc b

/-- What each operation returns; on other arguments, nothing. -/
def Op.run : Op → List V → Option V
  | .natAdd, [.nat a, .nat b] => some (.nat (a + b))
  | .natSub, [.nat a, .nat b] => some (.nat (a - b))
  | .natMul, [.nat a, .nat b] => some (.nat (a * b))
  | .natDiv, [.nat a, .nat b] => some (.nat (a / b))
  | .natMod, [.nat a, .nat b] => some (.nat (a % b))
  | .natLt, [.nat a, .nat b] => some (vBool (decide (a < b)))
  | .natLe, [.nat a, .nat b] => some (vBool (decide (a ≤ b)))
  | .natEq, [.nat a, .nat b] => some (vBool (decide (a = b)))
  | .strEq, [.str a, .str b] => some (vBool (decide (a = b)))
  | .strAppend, [.str a, .str b] => some (.str (a ++ b))
  | .natRepr, [.nat a] => some (.str (toString a))
  | .u64OfNat, [.nat a] => some (.nat (a % 2 ^ 64))
  | .u64Add, [.nat a, .nat b] => some (.nat ((a + b) % 2 ^ 64))
  | .u64Mul, [.nat a, .nat b] => some (.nat (a * b % 2 ^ 64))
  | .u64Shr, [.nat a, .nat b] => some (.nat (a >>> (b % 64)))
  | .u64ToNat, [.nat a] => some (.nat a)
  | .arrEmpty, [] => some (.arr [])
  | .arrSize, [.arr xs] => some (.nat xs.length)
  | .arrGet, [.arr xs, .nat i] => xs[i]?
  | .arrSet, [.arr xs, .nat i, x] => if i < xs.length then some (.arr (xs.set i x)) else none
  | .arrPush, [.arr xs, x] => some (.arr (xs ++ [x]))
  | _, _ => none

inductive E where
  | var (x : String)
  | lit (v : V)
  | let_ (x : String) (e b : E)
  | con (tag : Nat) (args : List E)
  | call (f : String) (args : List E)
  | prim (op : Op) (args : List E)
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
  | prim {ρ op es vs v} : Evs P ρ es vs → op.run vs = some v → Ev P ρ (.prim op es) v
  | case {ρ e t vs arms xs b v} : Ev P ρ e (.con t vs) → arms[t]? = some (xs, b) → xs.length = vs.length →
      Ev P (xs.zip vs ++ ρ) b v → Ev P ρ (.case e arms) v
inductive Evs (P : Prog) : Env → List E → List V → Prop where
  | nil {ρ} : Evs P ρ [] []
  | cons {ρ e es v vs} : Ev P ρ e v → Evs P ρ es vs → Evs P ρ (e :: es) (v :: vs)
end

/-! ## One rule per operation: what it returns is what Lean's function returns -/

theorem Op.natAdd_ok (a b : Nat) : Op.natAdd.run [enc a, enc b] = some (enc (a + b)) := rfl
theorem Op.natSub_ok (a b : Nat) : Op.natSub.run [enc a, enc b] = some (enc (a - b)) := rfl
theorem Op.natMul_ok (a b : Nat) : Op.natMul.run [enc a, enc b] = some (enc (a * b)) := rfl
theorem Op.natDiv_ok (a b : Nat) : Op.natDiv.run [enc a, enc b] = some (enc (a / b)) := rfl
theorem Op.natMod_ok (a b : Nat) : Op.natMod.run [enc a, enc b] = some (enc (a % b)) := rfl
theorem Op.natLt_ok (a b : Nat) [i : Decidable (a < b)] : Op.natLt.run [enc a, enc b] = some (enc (decide (a < b))) := by
  rw [Subsingleton.elim i (Nat.decLt a b)]; rfl
theorem Op.natLe_ok (a b : Nat) [i : Decidable (a ≤ b)] : Op.natLe.run [enc a, enc b] = some (enc (decide (a ≤ b))) := by
  rw [Subsingleton.elim i (Nat.decLe a b)]; rfl
theorem Op.natEq_ok (a b : Nat) [i : Decidable (a = b)] : Op.natEq.run [enc a, enc b] = some (enc (decide (a = b))) := by
  rw [Subsingleton.elim i (instDecidableEqNat a b)]; rfl
theorem Op.strEq_ok (a b : String) [i : Decidable (a = b)] : Op.strEq.run [enc a, enc b] = some (enc (decide (a = b))) := by
  rw [Subsingleton.elim i (instDecidableEqString a b)]; rfl
theorem Op.strAppend_ok (a b : String) : Op.strAppend.run [enc a, enc b] = some (enc (a ++ b)) := rfl
theorem Op.natRepr_ok (a : Nat) : Op.natRepr.run [enc a] = some (enc (toString a)) := rfl
theorem Op.u64OfNat_ok (a : Nat) : Op.u64OfNat.run [enc a] = some (enc (UInt64.ofNat a)) := by
  simp [Op.run, enc]
theorem Op.u64Add_ok (a b : UInt64) : Op.u64Add.run [enc a, enc b] = some (enc (a + b)) := by
  simp [Op.run, enc]
theorem Op.u64Mul_ok (a b : UInt64) : Op.u64Mul.run [enc a, enc b] = some (enc (a * b)) := by
  simp [Op.run, enc]
theorem Op.u64Shr_ok (a b : UInt64) : Op.u64Shr.run [enc a, enc b] = some (enc (a >>> b)) := by
  simp [Op.run, enc]
theorem Op.u64ToNat_ok (a : UInt64) : Op.u64ToNat.run [enc a] = some (enc a.toNat) := rfl

theorem Op.arrEmpty_ok {α} [Enc α] : Op.arrEmpty.run [] = some (enc (#[] : Array α)) := rfl
theorem Op.arrSize_ok {α} [Enc α] (xs : Array α) : Op.arrSize.run [enc xs] = some (enc xs.size) := by
  simp [Op.run, enc]
theorem Op.arrGet_ok {α} [Enc α] (xs : Array α) (i : Nat) (h : i < xs.size) :
    Op.arrGet.run [enc xs, enc i] = some (enc xs[i]) := by
  simp [Op.run, enc, h]
theorem Op.arrSet_ok {α} [Enc α] (xs : Array α) (i : Nat) (x : α) (h : i < xs.size) :
    Op.arrSet.run [enc xs, enc i, enc x] = some (enc (xs.set i x h)) := by
  simp [Op.run, enc, h]
theorem Op.arrPush_ok {α} [Enc α] (xs : Array α) (x : α) :
    Op.arrPush.run [enc xs, enc x] = some (enc (xs.push x)) := by
  simp [Op.run, enc]

/-- `if h : c then x else y`. -/
theorem Ev.dite {P ρ t e0 e1} {α : Type} [Enc α] {c : Prop} [inst : Decidable c] {x : c → α} {y : ¬c → α}
    (h : Ev P ρ t (enc (decide c))) (h1 : ∀ hc, Ev P ρ e1 (enc (x hc))) (h0 : ∀ hc, Ev P ρ e0 (enc (y hc))) :
    Ev P ρ (.case t [([], e0), ([], e1)]) (enc (if hc : c then x hc else y hc)) := by
  by_cases hc : c
  · rw [dif_pos hc]; rw [decide_eq_true hc] at h; exact .case h rfl rfl (h1 hc)
  · rw [dif_neg hc]; rw [decide_eq_false hc] at h; exact .case h rfl rfl (h0 hc)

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
