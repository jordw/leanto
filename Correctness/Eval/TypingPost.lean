import Correctness.Eval.Typing
import Correctness.Eval.Monad

/-!
# What an action returns (`Post`), for `HasTy`

`Post m Q`: whatever `m` returns, from any program and state, satisfies `Q`.
The rules here take it through the evaluator's monad (`pure`, bind, faults,
`if`) and the operand readers (`natOf`, `seqOf`, ...), and give the fixed
widths' ranges (`uops`, `sops`, `uintOfNat`, `wrapSigned`). Every proof is a
term or a short `refine` chain over explicit lemmas: no search tactic, so the
per-primitive files stay cheap to check (Correctness/Eval/TypingPrims*.lean).
-/

namespace Correctness.Eval.Typing

open Leanto.IR Leanto.IR.Eval Leanto.IR.Typing Correctness.Eval

/-- Whatever `m` returns satisfies `Q`. -/
def Post (L : Program → Prop) {α : Type} (m : EvalM α) (Q : α → Prop) : Prop :=
  ∀ p, L p → ∀ s a s', runM m p s = .ok (a, s') → Q a

variable {L : Program → Prop}

theorem post_pure {α : Type} {a : α} {Q : α → Prop} (h : Q a) : Post L (pure a) Q := by
  intro p _ s a' s' hr; cases hr; exact h

theorem post_bind {α β : Type} {m : EvalM α} {f : α → EvalM β} {P : α → Prop} {Q : β → Prop}
    (hm : Post L m P) (hf : ∀ a, P a → Post L (f a) Q) : Post L (m >>= f) Q := by
  intro p hp s b s2 hr
  unfold runM at hr
  rw [bind_run_eq] at hr
  cases h1 : (m.run p).run s with
  | error e => rw [h1] at hr; cases hr
  | ok r => rw [h1] at hr; exact hf r.1 (hm p hp s r.1 r.2 h1) p hp r.2 b s2 hr

/-- A bind whose continuation satisfies `Q` whatever the first action returned. -/
theorem post_bind_any {α β : Type} {m : EvalM α} {f : α → EvalM β} {Q : β → Prop}
    (hf : ∀ a, Post L (f a) Q) : Post L (m >>= f) Q :=
  post_bind (P := fun _ => True) (fun _ _ _ _ _ _ => trivial) (fun a _ => hf a)

theorem post_throw {α : Type} {Q : α → Prop} (e : Fault) : Post L (throw e : EvalM α) Q := by
  intro p _ s a s' hr; cases hr

theorem post_failWith {α : Type} {Q : α → Prop} (msg : String) : Post L (failWith msg : EvalM α) Q :=
  post_throw _

theorem post_refuse {α : Type} {Q : α → Prop} (what reason : String) :
    Post L (refuse what reason : EvalM α) Q :=
  post_throw _

theorem post_mono {α : Type} {m : EvalM α} {P Q : α → Prop} (h : Post L m P) (hPQ : ∀ a, P a → Q a) :
    Post L m Q :=
  fun p hp s a s' hr => hPQ a (h p hp s a s' hr)

theorem post_ite {α : Type} {c : Prop} [Decidable c] {x y : EvalM α} {Q : α → Prop}
    (hx : Post L x Q) (hy : Post L y Q) : Post L (if c then x else y) Q := by
  split
  · exact hx
  · exact hy

/-- Two lists related pointwise (a type and a value each): what a
primitive's operands are, against its signature. -/
inductive All2 (R : Ty → Val → Prop) : List Ty → List Val → Prop where
  | nil : All2 R [] []
  | cons {t : Ty} {v : Val} {ts : List Ty} {vs : List Val} : R t v → All2 R ts vs → All2 R (t :: ts) (v :: vs)

theorem All2.cons_inv {R : Ty → Val → Prop} {t : Ty} {ts : List Ty} {vs : List Val}
    (h : All2 R (t :: ts) vs) : ∃ v vs', vs = v :: vs' ∧ R t v ∧ All2 R ts vs' := by
  cases h with
  | cons hv h => exact ⟨_, _, rfl, hv, h⟩

theorem All2.nil_inv {R : Ty → Val → Prop} {vs : List Val} (h : All2 R [] vs) : vs = [] := by
  cases h; rfl

/-! ## The operand readers -/

theorem post_natOf (v : Val) : Post L (natOf v) (fun n => v = .nat n) := by
  unfold natOf; split
  · exact post_pure rfl
  · exact post_failWith _

theorem post_boolOf (v : Val) : Post L (boolOf v) (fun b => v = .bool b) := by
  unfold boolOf; split
  · exact post_pure rfl
  · exact post_failWith _

theorem post_optOf (v : Val) : Post L (optOf v) (fun o => v = .opt o) := by
  unfold optOf; split
  · exact post_pure rfl
  · exact post_failWith _

/-- `seqOf`: the elements of a `.list`, or of an `.array` (and that it is one). -/
theorem post_seqOf (v : Val) :
    Post L (seqOf v) (fun r => (v = .list r.1 ∧ r.2 = false) ∨ (v = .array r.1.toArray ∧ r.2 = true)) := by
  unfold seqOf; split
  · exact post_pure (.inl ⟨rfl, rfl⟩)
  · exact post_pure (.inr ⟨by simp, rfl⟩)
  · exact post_failWith _

theorem post_listOf (v : Val) :
    Post L (listOf v) (fun l => v = .list l ∨ v = .array l.toArray) := by
  unfold listOf; split
  · exact post_pure (.inl rfl)
  · exact post_pure (.inr (by simp))
  · exact post_failWith _

theorem post_arrayOf (v : Val) :
    Post L (arrayOf v) (fun a => v = .array a ∨ v = .list a.toList) := by
  unfold arrayOf; split
  · exact post_pure (.inl rfl)
  · exact post_pure (.inr (by simp))
  · exact post_failWith _

/-! ## Fixed widths: every value an operation returns is in range -/

/-- Every `Nat` a table of `UIntN` operations returns is below `2^b`. -/
structure URanged (b : Nat) (o : UOps) : Prop where
  ofNat : ∀ x, o.ofNat x < 2 ^ b
  add : ∀ x y, o.add x y < 2 ^ b
  sub : ∀ x y, o.sub x y < 2 ^ b
  mul : ∀ x y, o.mul x y < 2 ^ b
  div : ∀ x y, o.div x y < 2 ^ b
  mod : ∀ x y, o.mod x y < 2 ^ b
  land : ∀ x y, o.land x y < 2 ^ b
  lor : ∀ x y, o.lor x y < 2 ^ b
  xor : ∀ x y, o.xor x y < 2 ^ b
  shl : ∀ x y, o.shl x y < 2 ^ b
  shr : ∀ x y, o.shr x y < 2 ^ b
  cpl : ∀ x, o.cpl x < 2 ^ b

theorem mkUOps_ranged {α : Type} {b : Nat} (ofNat : Nat → α) (toNat : α → Nat)
    (add sub mul div mod land lor xor shl shr : α → α → α) (cpl : α → α) (lt le : α → α → Bool)
    (h : ∀ a, toNat a < 2 ^ b) :
    URanged b (mkUOps ofNat toNat add sub mul div mod land lor xor shl shr cpl lt le) :=
  ⟨fun _ => h _, fun _ _ => h _, fun _ _ => h _, fun _ _ => h _, fun _ _ => h _, fun _ _ => h _,
   fun _ _ => h _, fun _ _ => h _, fun _ _ => h _, fun _ _ => h _, fun _ _ => h _, fun _ => h _⟩

theorem uops_ranged {b : Nat} {o : UOps} (h : uops b = some o) : isWidth b = true ∧ URanged b o := by
  unfold uops at h
  split at h
  · cases h; exact ⟨rfl, mkUOps_ranged _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ UInt8.toNat_lt⟩
  · cases h; exact ⟨rfl, mkUOps_ranged _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ UInt16.toNat_lt⟩
  · cases h; exact ⟨rfl, mkUOps_ranged _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ UInt32.toNat_lt⟩
  · cases h; exact ⟨rfl, mkUOps_ranged _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ UInt64.toNat_lt⟩
  · cases h

/-- Every `Int` a table of `IntN` operations returns is in range. -/
structure SRanged (b : Nat) (o : SOps) : Prop where
  ofInt : ∀ x, SIntIn b (o.ofInt x)
  add : ∀ x y, SIntIn b (o.add x y)
  sub : ∀ x y, SIntIn b (o.sub x y)
  mul : ∀ x y, SIntIn b (o.mul x y)
  div : ∀ x y, SIntIn b (o.div x y)
  mod : ∀ x y, SIntIn b (o.mod x y)
  land : ∀ x y, SIntIn b (o.land x y)
  lor : ∀ x y, SIntIn b (o.lor x y)
  xor : ∀ x y, SIntIn b (o.xor x y)
  shl : ∀ x y, SIntIn b (o.shl x y)
  shr : ∀ x y, SIntIn b (o.shr x y)
  neg : ∀ x, SIntIn b (o.neg x)
  abs : ∀ x, SIntIn b (o.abs x)
  cpl : ∀ x, SIntIn b (o.cpl x)
  pow : ∀ x n, SIntIn b (o.pow x n)

theorem mkSOps_ranged {α : Type} {b : Nat} (ofInt : Int → α) (toInt : α → Int)
    (add sub mul div mod land lor xor shl shr : α → α → α) (neg abs cpl : α → α)
    (pow : α → Nat → α) (lt le : α → α → Bool) (toNatClamp toUIntNat : α → Nat)
    (h : ∀ a, SIntIn b (toInt a)) :
    SRanged b (mkSOps ofInt toInt add sub mul div mod land lor xor shl shr neg abs cpl pow lt le
      toNatClamp toUIntNat) :=
  ⟨fun _ => h _, fun _ _ => h _, fun _ _ => h _, fun _ _ => h _, fun _ _ => h _, fun _ _ => h _,
   fun _ _ => h _, fun _ _ => h _, fun _ _ => h _, fun _ _ => h _, fun _ _ => h _, fun _ => h _,
   fun _ => h _, fun _ => h _, fun _ _ => h _⟩

theorem sops_ranged {b : Nat} {o : SOps} (h : sops b = some o) : isWidth b = true ∧ SRanged b o := by
  unfold sops at h
  split at h
  · cases h
    exact ⟨rfl, mkSOps_ranged _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      fun a => ⟨Int8.le_toInt a, Int8.toInt_lt a⟩⟩
  · cases h
    exact ⟨rfl, mkSOps_ranged _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      fun a => ⟨Int16.le_toInt a, Int16.toInt_lt a⟩⟩
  · cases h
    exact ⟨rfl, mkSOps_ranged _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      fun a => ⟨Int32.le_toInt a, Int32.toInt_lt a⟩⟩
  · cases h
    exact ⟨rfl, mkSOps_ranged _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      fun a => ⟨Int64.le_toInt a, Int64.toInt_lt a⟩⟩
  · cases h

theorem wrapSigned_ranged {b : Nat} {i j : Int} (h : wrapSigned b i = some j) :
    isWidth b = true ∧ SIntIn b j := by
  unfold wrapSigned at h
  cases hs : sops b with
  | none => rw [hs] at h; cases h
  | some o =>
    rw [hs] at h
    cases h
    exact ⟨(sops_ranged hs).1, (sops_ranged hs).2.ofInt i⟩

/-- `0` and `1` are in every width's range. -/
theorem sIntIn_zero {b : Nat} (hb : isWidth b = true) : SIntIn b 0 := by
  unfold isWidth at hb
  simp only [Bool.or_eq_true, beq_iff_eq] at hb
  rcases hb with ((rfl | rfl) | rfl) | rfl <;> exact ⟨by decide, by decide⟩

theorem sIntIn_one {b : Nat} (hb : isWidth b = true) : SIntIn b 1 := by
  unfold isWidth at hb
  simp only [Bool.or_eq_true, beq_iff_eq] at hb
  rcases hb with ((rfl | rfl) | rfl) | rfl <;> exact ⟨by decide, by decide⟩

variable {E : Typing.Env}

theorem post_uintOfNat (b n : Nat) : Post L (uintOfNat b n) (fun v => HasTy E v (.uint b)) := by
  unfold uintOfNat
  split
  · exact post_pure (.uint 8 _ rfl (UInt8.toNat_lt _))
  · exact post_pure (.uint 16 _ rfl (UInt16.toNat_lt _))
  · exact post_pure (.uint 32 _ rfl (UInt32.toNat_lt _))
  · exact post_pure (.uint 64 _ rfl (UInt64.toNat_lt _))
  · exact post_refuse _ _

theorem post_sintBitcast (b w n : Nat) :
    Post L (evalPrimArms.sintBitcast b w n) (fun v => HasTy E v (.sint w)) := by
  unfold evalPrimArms.sintBitcast
  split
  · exact post_refuse _ _
  · split
    · rename_i j h
      exact post_pure (.sint w j (wrapSigned_ranged h).1 (wrapSigned_ranged h).2)
    · exact post_refuse _ _

theorem post_sintTo (b w : Nat) (i : Int) :
    Post L (evalPrimArms.sintTo b w i) (fun v => HasTy E v (.sint w)) := by
  unfold evalPrimArms.sintTo
  split
  · rename_i j h
    exact post_pure (.sint w j (wrapSigned_ranged h).1 (wrapSigned_ranged h).2)
  · exact post_refuse _ _

end Correctness.Eval.Typing
