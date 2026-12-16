import Correctness.Eval.TypingPost

/-!
# Fixed-width primitives keep `HasTy`

`evalPrimArms.uintPrim` and `sintPrim` (the `where` helpers of
`evalPrimArms`, Leanto/IR/EvalPrim.lean) return a value of the type the
check's signature names (`uSig`, `sSig`, Leanto/IR/Typing.lean), whatever their
operands: every `UIntN`/`IntN` value they build is in range (`uops_ranged`,
`sops_ranged`). So does `evalPrimArms` at `.uint`/`.sint`, which runs them
after re-kinding numeral operands (`literalsAs`).
-/

namespace Correctness.Eval.Typing

open Leanto.IR Leanto.IR.Eval Leanto.IR.Typing Correctness.Eval

variable {L : Program → Prop} {E : Typing.Env}

theorem sIntIn_ite {b : Nat} (hb : isWidth b = true) (c : Bool) :
    SIntIn b (if c then 1 else 0) := by
  cases c
  · exact sIntIn_zero hb
  · exact sIntIn_one hb

theorem uSig_w {b : Nat} {o : String} (hw : isWidth b = true) : uSig b o = uSigW b o := by
  unfold uSig; rw [hw]; rfl

theorem sSig_w {b : Nat} {o : String} (hw : isWidth b = true) : sSig b o = sSigW b o := by
  unfold sSig; rw [hw]; rfl

theorem post_uintPrim {b : Nat} {o : String} {ts : List Ty} {r : Ty} (h : uSig b o = some (ts, r))
    (args : List Val) : Post L (evalPrimArms.uintPrim b o args) (fun v => HasTy E v r) := by
  unfold evalPrimArms.uintPrim
  cases hu : uops b with
  | none => exact post_refuse _ _
  | some u =>
    have ⟨hw, hr⟩ := uops_ranged hu
    rw [uSig_w hw] at h
    dsimp only
    split
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.uint _ _ hw (hr.add _ _))
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.uint _ _ hw (hr.sub _ _))
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.uint _ _ hw (hr.mul _ _))
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.uint _ _ hw (hr.div _ _))
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.uint _ _ hw (hr.mod _ _))
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.uint _ _ hw (hr.land _ _))
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.uint _ _ hw (hr.lor _ _))
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.uint _ _ hw (hr.xor _ _))
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.uint _ _ hw (hr.shl _ _))
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.uint _ _ hw (hr.shr _ _))
    · cases h; exact post_bind_any fun _ => post_pure (.uint _ _ hw (hr.cpl _))
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.bool _)
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.bool _)
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.bool _)
    · cases h; exact post_bind_any fun _ => post_pure (.nat _)
    · cases h; exact post_bind_any fun _ => post_uintOfNat _ _
    · cases h; exact post_bind_any fun _ => post_sintBitcast _ _ _
    · cases h; exact post_bind_any fun _ => post_sintBitcast _ _ _
    · cases h; exact post_bind_any fun _ => post_sintBitcast _ _ _
    · cases h; exact post_bind_any fun _ => post_sintBitcast _ _ _
    · exact post_refuse _ _

theorem post_sintPrim {b : Nat} {o : String} {ts : List Ty} {r : Ty} (h : sSig b o = some (ts, r))
    (args : List Val) : Post L (evalPrimArms.sintPrim b o args) (fun v => HasTy E v r) := by
  unfold evalPrimArms.sintPrim
  cases hu : sops b with
  | none => exact post_refuse _ _
  | some u =>
    have ⟨hw, hr⟩ := sops_ranged hu
    rw [sSig_w hw] at h
    dsimp only
    split
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.sint _ _ hw (hr.add _ _))
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.sint _ _ hw (hr.sub _ _))
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.sint _ _ hw (hr.mul _ _))
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.sint _ _ hw (hr.div _ _))
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.sint _ _ hw (hr.mod _ _))
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.sint _ _ hw (hr.land _ _))
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.sint _ _ hw (hr.lor _ _))
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.sint _ _ hw (hr.xor _ _))
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.sint _ _ hw (hr.shl _ _))
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.sint _ _ hw (hr.shr _ _))
    · cases h; exact post_bind_any fun _ => post_pure (.sint _ _ hw (hr.neg _))
    · cases h; exact post_bind_any fun _ => post_pure (.sint _ _ hw (hr.abs _))
    · cases h; exact post_bind_any fun _ => post_pure (.sint _ _ hw (hr.cpl _))
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.sint _ _ hw (hr.pow _ _))
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.bool _)
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.bool _)
    · cases h; exact post_bind_any fun _ => post_bind_any fun _ => post_pure (.bool _)
    · cases h; exact post_bind_any fun _ => post_pure (.int _)
    · cases h; exact post_bind_any fun _ => post_pure (.nat _)
    · cases h; exact post_bind_any fun _ => post_pure (.sint _ _ hw (hr.ofInt _))
    · cases h; exact post_bind_any fun _ => post_pure (.sint _ _ hw (hr.ofInt _))
    · cases h; exact post_bind_any fun c => post_pure (.sint _ _ hw (sIntIn_ite hw c))
    · cases h; exact post_bind_any fun _ => post_pure (.sint _ _ hw (hr.ofInt _))
    · cases h; exact post_bind_any fun _ => post_uintOfNat _ _
    · cases h; exact post_bind_any fun _ => post_sintTo _ _ _
    · cases h; exact post_bind_any fun _ => post_sintTo _ _ _
    · cases h; exact post_bind_any fun _ => post_sintTo _ _ _
    · cases h; exact post_bind_any fun _ => post_sintTo _ _ _
    · exact post_refuse _ _

/-- A `UIntN` primitive keeps `HasTy`, whatever its operands. -/
theorem arm_uint_ty {b : Nat} {o : String} {ts : List Ty} {r : Ty} (h : uSig b o = some (ts, r))
    (ap : Val → List Val → EvalM Val) (args : List Val) :
    Post L (evalPrimArms ap (.uint b o) args) (fun v => HasTy E v r) :=
  post_uintPrim h _

/-- An `IntN` primitive keeps `HasTy`, whatever its operands. -/
theorem arm_sint_ty {b : Nat} {o : String} {ts : List Ty} {r : Ty} (h : sSig b o = some (ts, r))
    (ap : Val → List Val → EvalM Val) (args : List Val) :
    Post L (evalPrimArms ap (.sint b o) args) (fun v => HasTy E v r) :=
  post_sintPrim h _

/-! ## Primitives with a fixed signature -/

theorem hasTy_list_map {α : Type} {t : Ty} {f : α → Val} (hf : ∀ a, HasTy E (f a) t) (l : List α) :
    HasTy E (.list (l.map f)) (.list t) :=
  .list fun x hx => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
    exact hf a

theorem hasTy_array_map {α : Type} {t : Ty} {f : α → Val} (hf : ∀ a, HasTy E (f a) t) (l : List α) :
    HasTy E (.array (l.map f).toArray) (.array t) :=
  .array fun x hx => by
    rw [List.toList_toArray] at hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
    exact hf a

theorem hasTy_opt_map {α : Type} {t : Ty} {f : α → Val} (hf : ∀ a, HasTy E (f a) t) (o : Option α) :
    HasTy E (.opt (o.map f)) (.option t) := by
  cases o
  · exact .none
  · exact .some (hf _)

/-- A value a fixed-signature arm builds has the signature's type. -/
macro "hty_leaf" : tactic => `(tactic| first
  | exact .nat _ | exact .index _ | exact .int _ | exact .bool _ | exact .str _ | exact .char _
  | exact .float _
  | exact .n53 _ (Leanto.Nat53.le _) | exact .i53 _ (Leanto.Int53.le _)
  | exact .uint 8 _ rfl (UInt8.toNat_lt _) | exact .uint 16 _ rfl (UInt16.toNat_lt _)
  | exact .uint 32 _ rfl (UInt32.toNat_lt _) | exact .uint 64 _ rfl (UInt64.toNat_lt _)
  | exact .sint 8 _ rfl ⟨Int8.le_toInt _, Int8.toInt_lt _⟩
  | exact .sint 16 _ rfl ⟨Int16.le_toInt _, Int16.toInt_lt _⟩
  | exact .sint 32 _ rfl ⟨Int32.le_toInt _, Int32.toInt_lt _⟩
  | exact .sint 64 _ rfl ⟨Int64.le_toInt _, Int64.toInt_lt _⟩
  | exact hasTy_list_map (fun _ => .char _) _ | exact hasTy_list_map (fun _ => .str _) _
  | exact hasTy_list_map (fun _ => .nat _) _
  | exact hasTy_array_map (fun _ => .uint 8 _ rfl (UInt8.toNat_lt _)) _
  | exact hasTy_opt_map (fun _ => .nat _) _)

/-- `Post` of a `do` block whose every result is a leaf (`hty_leaf`). -/
macro "post_go" : tactic => `(tactic| repeat (first
  | refine post_bind_any fun _ => ?_
  | exact post_pure (by hty_leaf)
  | split
  | exact post_failWith _
  | exact post_refuse _ _))


/-- `Nat53.toInt53`: the value of a `Nat53` operand is an `Int53` (the one
fixed-signature arm that needs its operand's type). -/
theorem fx_n53_to_i53 (ap : Val → List Val → EvalM Val) (a0 : Val) (h : HasTy E a0 (.bounded false)) :
    Post L (evalPrimArms ap .n53_to_i53 [a0]) (fun v => HasTy E v (.bounded true)) :=
  post_bind (post_natOf a0) fun n hn => by
    subst hn
    cases h with
    | n53 _ hle => exact post_pure (.i53 _ hle)

theorem fx_bool_and (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .bool_and [a0, a1]) (fun v => HasTy E v (.bool)) := by post_go

theorem fx_bool_or (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .bool_or [a0, a1]) (fun v => HasTy E v (.bool)) := by post_go

theorem fx_bool_eq (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .bool_eq [a0, a1]) (fun v => HasTy E v (.bool)) := by post_go

theorem fx_bool_not (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap .bool_not [a0]) (fun v => HasTy E v (.bool)) := by post_go

theorem fx_nat_add (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .nat_add [a0, a1]) (fun v => HasTy E v (.nat)) := by post_go

theorem fx_nat_sub (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .nat_sub [a0, a1]) (fun v => HasTy E v (.nat)) := by post_go

theorem fx_nat_mul (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .nat_mul [a0, a1]) (fun v => HasTy E v (.nat)) := by post_go

theorem fx_nat_div (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .nat_div [a0, a1]) (fun v => HasTy E v (.nat)) := by post_go

theorem fx_nat_mod (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .nat_mod [a0, a1]) (fun v => HasTy E v (.nat)) := by post_go

theorem fx_nat_pow (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .nat_pow [a0, a1]) (fun v => HasTy E v (.nat)) := by post_go

theorem fx_nat_land (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .nat_land [a0, a1]) (fun v => HasTy E v (.nat)) := by post_go

theorem fx_nat_lor (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .nat_lor [a0, a1]) (fun v => HasTy E v (.nat)) := by post_go

theorem fx_nat_xor (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .nat_xor [a0, a1]) (fun v => HasTy E v (.nat)) := by post_go

theorem fx_nat_shl (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .nat_shl [a0, a1]) (fun v => HasTy E v (.nat)) := by post_go

theorem fx_nat_shr (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .nat_shr [a0, a1]) (fun v => HasTy E v (.nat)) := by post_go

theorem fx_nat_max (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .nat_max [a0, a1]) (fun v => HasTy E v (.nat)) := by post_go

theorem fx_nat_min (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .nat_min [a0, a1]) (fun v => HasTy E v (.nat)) := by post_go

theorem fx_nat_eq (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .nat_eq [a0, a1]) (fun v => HasTy E v (.bool)) := by post_go

theorem fx_nat_lt (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .nat_lt [a0, a1]) (fun v => HasTy E v (.bool)) := by post_go

theorem fx_nat_le (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .nat_le [a0, a1]) (fun v => HasTy E v (.bool)) := by post_go

theorem fx_nat_repr (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap .nat_repr [a0]) (fun v => HasTy E v (.string)) := by post_go

theorem fx_int_add (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .int_add [a0, a1]) (fun v => HasTy E v (.int)) := by post_go

theorem fx_int_sub (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .int_sub [a0, a1]) (fun v => HasTy E v (.int)) := by post_go

theorem fx_int_mul (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .int_mul [a0, a1]) (fun v => HasTy E v (.int)) := by post_go

theorem fx_int_div (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .int_div [a0, a1]) (fun v => HasTy E v (.int)) := by post_go

theorem fx_int_mod (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .int_mod [a0, a1]) (fun v => HasTy E v (.int)) := by post_go

theorem fx_int_eq (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .int_eq [a0, a1]) (fun v => HasTy E v (.bool)) := by post_go

theorem fx_int_lt (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .int_lt [a0, a1]) (fun v => HasTy E v (.bool)) := by post_go

theorem fx_int_le (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .int_le [a0, a1]) (fun v => HasTy E v (.bool)) := by post_go

theorem fx_int_neg (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap .int_neg [a0]) (fun v => HasTy E v (.int)) := by post_go

theorem fx_int_of_nat (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap .int_of_nat [a0]) (fun v => HasTy E v (.int)) := by post_go

theorem fx_int_to_nat (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap .int_to_nat [a0]) (fun v => HasTy E v (.nat)) := by post_go

theorem fx_int_nat_abs (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap .int_nat_abs [a0]) (fun v => HasTy E v (.nat)) := by post_go

theorem fx_int_repr (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap .int_repr [a0]) (fun v => HasTy E v (.string)) := by post_go

theorem fx_n53_lit (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap .n53_lit [a0]) (fun v => HasTy E v (.bounded false)) := by post_go

theorem fx_n53_of_nat (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap .n53_of_nat [a0]) (fun v => HasTy E v (.bounded false)) := by post_go

theorem fx_n53_to_nat (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap .n53_to_nat [a0]) (fun v => HasTy E v (.nat)) := by post_go

theorem fx_n53_add (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .n53_add [a0, a1]) (fun v => HasTy E v (.bounded false)) := by post_go

theorem fx_n53_sub (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .n53_sub [a0, a1]) (fun v => HasTy E v (.bounded false)) := by post_go

theorem fx_n53_mul (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .n53_mul [a0, a1]) (fun v => HasTy E v (.bounded false)) := by post_go

theorem fx_n53_div (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .n53_div [a0, a1]) (fun v => HasTy E v (.bounded false)) := by post_go

theorem fx_n53_mod (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .n53_mod [a0, a1]) (fun v => HasTy E v (.bounded false)) := by post_go

theorem fx_n53_min (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .n53_min [a0, a1]) (fun v => HasTy E v (.bounded false)) := by post_go

theorem fx_n53_max (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .n53_max [a0, a1]) (fun v => HasTy E v (.bounded false)) := by post_go

theorem fx_n53_eq (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .n53_eq [a0, a1]) (fun v => HasTy E v (.bool)) := by post_go

theorem fx_n53_lt (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .n53_lt [a0, a1]) (fun v => HasTy E v (.bool)) := by post_go

theorem fx_n53_le (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .n53_le [a0, a1]) (fun v => HasTy E v (.bool)) := by post_go

theorem fx_i53_lit (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap .i53_lit [a0]) (fun v => HasTy E v (.bounded true)) := by post_go

theorem fx_i53_of_int (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap .i53_of_int [a0]) (fun v => HasTy E v (.bounded true)) := by post_go

theorem fx_i53_of_nat (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap .i53_of_nat [a0]) (fun v => HasTy E v (.bounded true)) := by post_go

theorem fx_i53_to_int (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap .i53_to_int [a0]) (fun v => HasTy E v (.int)) := by post_go

theorem fx_i53_to_n53 (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap .i53_to_n53 [a0]) (fun v => HasTy E v (.bounded false)) := by post_go

theorem fx_i53_neg (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap .i53_neg [a0]) (fun v => HasTy E v (.bounded true)) := by post_go

theorem fx_i53_add (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .i53_add [a0, a1]) (fun v => HasTy E v (.bounded true)) := by post_go

theorem fx_i53_sub (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .i53_sub [a0, a1]) (fun v => HasTy E v (.bounded true)) := by post_go

theorem fx_i53_mul (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .i53_mul [a0, a1]) (fun v => HasTy E v (.bounded true)) := by post_go

theorem fx_i53_div (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .i53_div [a0, a1]) (fun v => HasTy E v (.bounded true)) := by post_go

theorem fx_i53_mod (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .i53_mod [a0, a1]) (fun v => HasTy E v (.bounded true)) := by post_go

theorem fx_i53_min (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .i53_min [a0, a1]) (fun v => HasTy E v (.bounded true)) := by post_go

theorem fx_i53_max (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .i53_max [a0, a1]) (fun v => HasTy E v (.bounded true)) := by post_go

theorem fx_i53_eq (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .i53_eq [a0, a1]) (fun v => HasTy E v (.bool)) := by post_go

theorem fx_i53_lt (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .i53_lt [a0, a1]) (fun v => HasTy E v (.bool)) := by post_go

theorem fx_i53_le (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .i53_le [a0, a1]) (fun v => HasTy E v (.bool)) := by post_go

theorem fx_index_zero (ap : Val → List Val → EvalM Val) :
    Post L (evalPrimArms ap .index_zero []) (fun v => HasTy E v (.index)) := by post_go

theorem fx_index_add (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .index_add [a0, a1]) (fun v => HasTy E v (.index)) := by post_go

theorem fx_index_lt (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .index_lt [a0, a1]) (fun v => HasTy E v (.bool)) := by post_go

theorem fx_char_of_nat (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap .char_of_nat [a0]) (fun v => HasTy E v (.char)) := by post_go

theorem fx_char_to_nat (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap .char_to_nat [a0]) (fun v => HasTy E v (.nat)) := by post_go

theorem fx_char_val (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap .char_val [a0]) (fun v => HasTy E v (.uint 32)) := by post_go

theorem fx_char_eq (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .char_eq [a0, a1]) (fun v => HasTy E v (.bool)) := by post_go

theorem fx_char_lt (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .char_lt [a0, a1]) (fun v => HasTy E v (.bool)) := by post_go

theorem fx_char_le (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .char_le [a0, a1]) (fun v => HasTy E v (.bool)) := by post_go

theorem fx_string_append (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .string_append [a0, a1]) (fun v => HasTy E v (.string)) := by post_go

theorem fx_string_length (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap .string_length [a0]) (fun v => HasTy E v (.nat)) := by post_go

theorem fx_string_utf8_size (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap .string_utf8_size [a0]) (fun v => HasTy E v (.nat)) := by post_go

theorem fx_string_eq (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .string_eq [a0, a1]) (fun v => HasTy E v (.bool)) := by post_go

theorem fx_string_lt (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .string_lt [a0, a1]) (fun v => HasTy E v (.bool)) := by post_go

theorem fx_string_intercalate (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .string_intercalate [a0, a1]) (fun v => HasTy E v (.string)) := by post_go

theorem fx_string_to_list (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap .string_to_list [a0]) (fun v => HasTy E v (.list .char)) := by post_go

theorem fx_string_of_list (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap .string_of_list [a0]) (fun v => HasTy E v (.string)) := by post_go

theorem fx_string_push (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .string_push [a0, a1]) (fun v => HasTy E v (.string)) := by post_go

theorem fx_string_singleton (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap .string_singleton [a0]) (fun v => HasTy E v (.string)) := by post_go

theorem fx_string_split_on (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .string_split_on [a0, a1]) (fun v => HasTy E v (.list .string)) := by post_go

theorem fx_string_contains (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .string_contains [a0, a1]) (fun v => HasTy E v (.bool)) := by post_go

theorem fx_string_replace (ap : Val → List Val → EvalM Val) (a0 a1 a2 : Val) :
    Post L (evalPrimArms ap .string_replace [a0, a1, a2]) (fun v => HasTy E v (.string)) := by post_go

theorem fx_string_get (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .string_get [a0, a1]) (fun v => HasTy E v (.char)) := by post_go

theorem fx_string_extract (ap : Val → List Val → EvalM Val) (a0 a1 a2 : Val) :
    Post L (evalPrimArms ap .string_extract [a0, a1, a2]) (fun v => HasTy E v (.string)) := by post_go

theorem fx_string_is_valid (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap .string_is_valid [a0, a1]) (fun v => HasTy E v (.bool)) := by post_go

theorem fx_string_to_utf8 (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap .string_to_utf8 [a0]) (fun v => HasTy E v (.array (.uint 8))) := by post_go

theorem fx_string_find (ap : Val → List Val → EvalM Val) (a0 a1 a2 : Val) :
    Post L (evalPrimArms ap .string_find [a0, a1, a2]) (fun v => HasTy E v (.option .nat)) := by post_go

theorem fx_string_find_str (ap : Val → List Val → EvalM Val) (a0 a1 a2 : Val) :
    Post L (evalPrimArms ap .string_find_str [a0, a1, a2]) (fun v => HasTy E v (.option .nat)) := by post_go

theorem fx_list_range (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap .list_range [a0]) (fun v => HasTy E v (.list .nat)) := by post_go

theorem fx_float_add (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap (.float .add) [a0, a1]) (fun v => HasTy E v (.float)) := by post_go

theorem fx_float_sub (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap (.float .sub) [a0, a1]) (fun v => HasTy E v (.float)) := by post_go

theorem fx_float_mul (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap (.float .mul) [a0, a1]) (fun v => HasTy E v (.float)) := by post_go

theorem fx_float_div (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap (.float .div) [a0, a1]) (fun v => HasTy E v (.float)) := by post_go

theorem fx_float_pow (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap (.float .pow) [a0, a1]) (fun v => HasTy E v (.float)) := by post_go

theorem fx_float_min (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap (.float .min) [a0, a1]) (fun v => HasTy E v (.float)) := by post_go

theorem fx_float_max (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap (.float .max) [a0, a1]) (fun v => HasTy E v (.float)) := by post_go

theorem fx_float_neg (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap (.float .neg) [a0]) (fun v => HasTy E v (.float)) := by post_go

theorem fx_float_abs (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap (.float .abs) [a0]) (fun v => HasTy E v (.float)) := by post_go

theorem fx_float_sqrt (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap (.float .sqrt) [a0]) (fun v => HasTy E v (.float)) := by post_go

theorem fx_float_floor (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap (.float .floor) [a0]) (fun v => HasTy E v (.float)) := by post_go

theorem fx_float_ceil (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap (.float .ceil) [a0]) (fun v => HasTy E v (.float)) := by post_go

theorem fx_float_round (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap (.float .round) [a0]) (fun v => HasTy E v (.float)) := by post_go

theorem fx_float_eq (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap (.float .eq) [a0, a1]) (fun v => HasTy E v (.bool)) := by post_go

theorem fx_float_lt (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap (.float .lt) [a0, a1]) (fun v => HasTy E v (.bool)) := by post_go

theorem fx_float_le (ap : Val → List Val → EvalM Val) (a0 a1 : Val) :
    Post L (evalPrimArms ap (.float .le) [a0, a1]) (fun v => HasTy E v (.bool)) := by post_go

theorem fx_float_is_nan (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap (.float .is_nan) [a0]) (fun v => HasTy E v (.bool)) := by post_go

theorem fx_float_is_inf (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap (.float .is_inf) [a0]) (fun v => HasTy E v (.bool)) := by post_go

theorem fx_float_is_finite (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap (.float .is_finite) [a0]) (fun v => HasTy E v (.bool)) := by post_go

theorem fx_float_to_string (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap (.float .to_string) [a0]) (fun v => HasTy E v (.string)) := by post_go

theorem fx_float_of_nat (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap (.float .of_nat) [a0]) (fun v => HasTy E v (.float)) := by post_go

theorem fx_float_of_scientific (ap : Val → List Val → EvalM Val) (a0 a1 a2 : Val) :
    Post L (evalPrimArms ap (.float .of_scientific) [a0, a1, a2]) (fun v => HasTy E v (.float)) := by post_go

theorem fx_float_of_int (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap (.float .of_int) [a0]) (fun v => HasTy E v (.float)) := by post_go

theorem fx_float_to_bits (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap (.float .to_bits) [a0]) (fun v => HasTy E v (.uint 64)) := by post_go

theorem fx_float_of_bits (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap (.float .of_bits) [a0]) (fun v => HasTy E v (.float)) := by post_go

theorem fx_float_to_uint8 (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap (.float .to_uint8) [a0]) (fun v => HasTy E v (.uint 8)) := by post_go

theorem fx_float_to_uint16 (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap (.float .to_uint16) [a0]) (fun v => HasTy E v (.uint 16)) := by post_go

theorem fx_float_to_uint32 (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap (.float .to_uint32) [a0]) (fun v => HasTy E v (.uint 32)) := by post_go

theorem fx_float_to_uint64 (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap (.float .to_uint64) [a0]) (fun v => HasTy E v (.uint 64)) := by post_go

theorem fx_float_to_int8 (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap (.float .to_int8) [a0]) (fun v => HasTy E v (.sint 8)) := by post_go

theorem fx_float_to_int16 (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap (.float .to_int16) [a0]) (fun v => HasTy E v (.sint 16)) := by post_go

theorem fx_float_to_int32 (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap (.float .to_int32) [a0]) (fun v => HasTy E v (.sint 32)) := by post_go

theorem fx_float_to_int64 (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap (.float .to_int64) [a0]) (fun v => HasTy E v (.sint 64)) := by post_go

theorem fx_float_from_uint8 (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap (.float .from_uint8) [a0]) (fun v => HasTy E v (.float)) := by post_go

theorem fx_float_from_uint16 (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap (.float .from_uint16) [a0]) (fun v => HasTy E v (.float)) := by post_go

theorem fx_float_from_uint32 (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap (.float .from_uint32) [a0]) (fun v => HasTy E v (.float)) := by post_go

theorem fx_float_from_uint64 (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap (.float .from_uint64) [a0]) (fun v => HasTy E v (.float)) := by post_go

theorem fx_float_from_int8 (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap (.float .from_int8) [a0]) (fun v => HasTy E v (.float)) := by post_go

theorem fx_float_from_int16 (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap (.float .from_int16) [a0]) (fun v => HasTy E v (.float)) := by post_go

theorem fx_float_from_int32 (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap (.float .from_int32) [a0]) (fun v => HasTy E v (.float)) := by post_go

theorem fx_float_from_int64 (ap : Val → List Val → EvalM Val) (a0 : Val) :
    Post L (evalPrimArms ap (.float .from_int64) [a0]) (fun v => HasTy E v (.float)) := by post_go

/-- A `Float` primitive keeps `HasTy`. -/
theorem arm_float_ty {R : Ty → Val → Prop} {p : FloatPrim} {ts : List Ty} {r : Ty}
    (_hR : ∀ v, R (.bounded false) v → HasTy E v (.bounded false))
    (h : fixedSig (.float p) = some (ts, r)) (ap : Val → List Val → EvalM Val) (args : List Val)
    (hargs : All2 R ts args) : Post L (evalPrimArms ap (.float p) args) (fun v => HasTy E v r) := by
  cases p <;> cases h
  all_goals repeat (obtain ⟨_, _, rfl, _, hargs⟩ := All2.cons_inv hargs)
  all_goals obtain rfl := All2.nil_inv hargs
  case add => exact fx_float_add ap _ _
  case sub => exact fx_float_sub ap _ _
  case mul => exact fx_float_mul ap _ _
  case div => exact fx_float_div ap _ _
  case pow => exact fx_float_pow ap _ _
  case min => exact fx_float_min ap _ _
  case max => exact fx_float_max ap _ _
  case neg => exact fx_float_neg ap _
  case abs => exact fx_float_abs ap _
  case sqrt => exact fx_float_sqrt ap _
  case floor => exact fx_float_floor ap _
  case ceil => exact fx_float_ceil ap _
  case round => exact fx_float_round ap _
  case eq => exact fx_float_eq ap _ _
  case lt => exact fx_float_lt ap _ _
  case le => exact fx_float_le ap _ _
  case is_nan => exact fx_float_is_nan ap _
  case is_inf => exact fx_float_is_inf ap _
  case is_finite => exact fx_float_is_finite ap _
  case to_string => exact fx_float_to_string ap _
  case of_nat => exact fx_float_of_nat ap _
  case of_scientific => exact fx_float_of_scientific ap _ _ _
  case of_int => exact fx_float_of_int ap _
  case to_bits => exact fx_float_to_bits ap _
  case of_bits => exact fx_float_of_bits ap _
  case to_uint8 => exact fx_float_to_uint8 ap _
  case to_uint16 => exact fx_float_to_uint16 ap _
  case to_uint32 => exact fx_float_to_uint32 ap _
  case to_uint64 => exact fx_float_to_uint64 ap _
  case to_int8 => exact fx_float_to_int8 ap _
  case to_int16 => exact fx_float_to_int16 ap _
  case to_int32 => exact fx_float_to_int32 ap _
  case to_int64 => exact fx_float_to_int64 ap _
  case from_uint8 => exact fx_float_from_uint8 ap _
  case from_uint16 => exact fx_float_from_uint16 ap _
  case from_uint32 => exact fx_float_from_uint32 ap _
  case from_uint64 => exact fx_float_from_uint64 ap _
  case from_int8 => exact fx_float_from_int8 ap _
  case from_int16 => exact fx_float_from_int16 ap _
  case from_int32 => exact fx_float_from_int32 ap _
  case from_int64 => exact fx_float_from_int64 ap _

/-- A primitive with a fixed signature keeps `HasTy`, given operands of the
signature's number (and a `Nat53` operand of its type). -/
theorem arm_fixed_ty {R : Ty → Val → Prop} {op : Prim} {ts : List Ty} {r : Ty}
    (hR : ∀ v, R (.bounded false) v → HasTy E v (.bounded false))
    (h : fixedSig op = some (ts, r)) (ap : Val → List Val → EvalM Val) (args : List Val)
    (hargs : All2 R ts args) : Post L (evalPrimArms ap op args) (fun v => HasTy E v r) := by
  cases op <;> try cases h
  case float p => exact arm_float_ty hR h ap args hargs
  all_goals repeat (obtain ⟨_, _, rfl, _, hargs⟩ := All2.cons_inv hargs)
  all_goals obtain rfl := All2.nil_inv hargs
  case n53_to_i53 => rename_i h1 _; exact fx_n53_to_i53 ap _ (hR _ h1)
  case bool_and => exact fx_bool_and ap _ _
  case bool_or => exact fx_bool_or ap _ _
  case bool_eq => exact fx_bool_eq ap _ _
  case bool_not => exact fx_bool_not ap _
  case nat_add => exact fx_nat_add ap _ _
  case nat_sub => exact fx_nat_sub ap _ _
  case nat_mul => exact fx_nat_mul ap _ _
  case nat_div => exact fx_nat_div ap _ _
  case nat_mod => exact fx_nat_mod ap _ _
  case nat_pow => exact fx_nat_pow ap _ _
  case nat_land => exact fx_nat_land ap _ _
  case nat_lor => exact fx_nat_lor ap _ _
  case nat_xor => exact fx_nat_xor ap _ _
  case nat_shl => exact fx_nat_shl ap _ _
  case nat_shr => exact fx_nat_shr ap _ _
  case nat_max => exact fx_nat_max ap _ _
  case nat_min => exact fx_nat_min ap _ _
  case nat_eq => exact fx_nat_eq ap _ _
  case nat_lt => exact fx_nat_lt ap _ _
  case nat_le => exact fx_nat_le ap _ _
  case nat_repr => exact fx_nat_repr ap _
  case int_add => exact fx_int_add ap _ _
  case int_sub => exact fx_int_sub ap _ _
  case int_mul => exact fx_int_mul ap _ _
  case int_div => exact fx_int_div ap _ _
  case int_mod => exact fx_int_mod ap _ _
  case int_eq => exact fx_int_eq ap _ _
  case int_lt => exact fx_int_lt ap _ _
  case int_le => exact fx_int_le ap _ _
  case int_neg => exact fx_int_neg ap _
  case int_of_nat => exact fx_int_of_nat ap _
  case int_to_nat => exact fx_int_to_nat ap _
  case int_nat_abs => exact fx_int_nat_abs ap _
  case int_repr => exact fx_int_repr ap _
  case n53_lit => exact fx_n53_lit ap _
  case n53_of_nat => exact fx_n53_of_nat ap _
  case n53_to_nat => exact fx_n53_to_nat ap _
  case n53_add => exact fx_n53_add ap _ _
  case n53_sub => exact fx_n53_sub ap _ _
  case n53_mul => exact fx_n53_mul ap _ _
  case n53_div => exact fx_n53_div ap _ _
  case n53_mod => exact fx_n53_mod ap _ _
  case n53_min => exact fx_n53_min ap _ _
  case n53_max => exact fx_n53_max ap _ _
  case n53_eq => exact fx_n53_eq ap _ _
  case n53_lt => exact fx_n53_lt ap _ _
  case n53_le => exact fx_n53_le ap _ _
  case i53_lit => exact fx_i53_lit ap _
  case i53_of_int => exact fx_i53_of_int ap _
  case i53_of_nat => exact fx_i53_of_nat ap _
  case i53_to_int => exact fx_i53_to_int ap _
  case i53_to_n53 => exact fx_i53_to_n53 ap _
  case i53_neg => exact fx_i53_neg ap _
  case i53_add => exact fx_i53_add ap _ _
  case i53_sub => exact fx_i53_sub ap _ _
  case i53_mul => exact fx_i53_mul ap _ _
  case i53_div => exact fx_i53_div ap _ _
  case i53_mod => exact fx_i53_mod ap _ _
  case i53_min => exact fx_i53_min ap _ _
  case i53_max => exact fx_i53_max ap _ _
  case i53_eq => exact fx_i53_eq ap _ _
  case i53_lt => exact fx_i53_lt ap _ _
  case i53_le => exact fx_i53_le ap _ _
  case index_zero => exact fx_index_zero ap
  case index_add => exact fx_index_add ap _ _
  case index_lt => exact fx_index_lt ap _ _
  case char_of_nat => exact fx_char_of_nat ap _
  case char_to_nat => exact fx_char_to_nat ap _
  case char_val => exact fx_char_val ap _
  case char_eq => exact fx_char_eq ap _ _
  case char_lt => exact fx_char_lt ap _ _
  case char_le => exact fx_char_le ap _ _
  case string_append => exact fx_string_append ap _ _
  case string_length => exact fx_string_length ap _
  case string_utf8_size => exact fx_string_utf8_size ap _
  case string_eq => exact fx_string_eq ap _ _
  case string_lt => exact fx_string_lt ap _ _
  case string_intercalate => exact fx_string_intercalate ap _ _
  case string_to_list => exact fx_string_to_list ap _
  case string_of_list => exact fx_string_of_list ap _
  case string_push => exact fx_string_push ap _ _
  case string_singleton => exact fx_string_singleton ap _
  case string_split_on => exact fx_string_split_on ap _ _
  case string_contains => exact fx_string_contains ap _ _
  case string_replace => exact fx_string_replace ap _ _ _
  case string_get => exact fx_string_get ap _ _
  case string_extract => exact fx_string_extract ap _ _ _
  case string_is_valid => exact fx_string_is_valid ap _ _
  case string_to_utf8 => exact fx_string_to_utf8 ap _
  case string_find => exact fx_string_find ap _ _ _
  case string_find_str => exact fx_string_find_str ap _ _ _
  case list_range => exact fx_list_range ap _

end Correctness.Eval.Typing
