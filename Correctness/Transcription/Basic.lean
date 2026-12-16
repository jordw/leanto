import Leanto.Denote
import Correctness.Target.TS.IRInv
import Correctness.Transcription.Fixed
import Correctness.Transcription.Arrays
import Correctness.Transcription.FloatChar
import Correctness.Transcription.Maps
import Correctness.Transcription.Misc
import Correctness.Transcription.Conv

/-!
# The denotation's values as IR values (proofs-0.8, link 1)

`enc t x`: the IR value a Lean value of a covered type (`Leanto.Denote.STy`)
is, the value correspondence the conformance vectors use (a `Nat` is `.nat n`,
a list is `.list` of its elements' values, ...). `encs` for a tuple of
arguments, `encCtx` for a context: the evaluator's environment.

And the pieces the induction (Sound.lean) uses: the values never need
`coerce`; a local the denotation reads is the evaluator's binding; a literal
is its value; and every primitive of `denPrim`, evaluated strictly by
`evalPrim` on encoded arguments, returns the encoding of the Lean function the
denotation gives it.
-/

namespace Correctness.Transcription

open Leanto.IR Leanto.IR.Eval Leanto.Denote Correctness.Eval
open Lean (Name)

section
variable {U : Univ}

theorem findDef_ok {M : TyMap} : ∀ (ds : List ((m : Name) × UDef M m)) (n : Name) (d : UDef M n),
    AllL (fun (e : (m : Name) × UDef M m) => UDefOk M e.1 e.2) ds → findDef ds n = some d → UDefOk M n d
  | [], _, _, _, h => by simp [findDef] at h
  | ⟨m, d'⟩ :: ds, n, d, ⟨h1, h2⟩, h => by
    unfold findDef at h
    by_cases hm : m = n
    · subst hm
      simp only [dite_true, Option.some.injEq] at h
      subst h
      exact h1
    · simp only [hm, dite_false] at h
      exact findDef_ok ds n d h2 h

theorem univ_ok {U : Univ} (hU : UnivOk U) {n : Name} {d : UDef U.M n} (h : U.D n = some d) :
    UDefOk U.M n d :=
  findDef_ok U.defs n d hU h

theorem allL_mem.{w} {α : Type w} {P : α → Prop} : ∀ {xs : List α} {a : α}, AllL P xs → a ∈ xs → P a
  | _ :: _, _, ⟨h, _⟩, .head _ => h
  | _ :: _, _, ⟨_, h⟩, .tail _ m => allL_mem h m

theorem ctorNamed_mem {M : TyMap} {n : Name} : ∀ {cs : List (CtorInfo M n)} {c : String} {ci : CtorInfo M n},
    ctorNamed cs c = some ci → ci ∈ cs ∧ ci.name = c
  | [], _, _, h => by simp [ctorNamed] at h
  | c0 :: cs, c, ci, h => by
    unfold ctorNamed at h
    by_cases hc : c0.name = c
    · simp only [hc, ite_true, Option.some.injEq] at h
      subst h
      exact ⟨.head _, hc⟩
    · simp only [hc, ite_false] at h
      obtain ⟨hm, hn⟩ := ctorNamed_mem h
      exact ⟨.tail _ hm, hn⟩

theorem notUndef_ne (v : Val) : notUndef v ≠ .undef := by
  cases v <;> simp [notUndef]

theorem UEnc_ne : ∀ (o : Option UTy) (x : UT o), UEnc o x ≠ .undef
  | some _, _ => notUndef_ne _
  | none, _ => by simp [UEnc]

theorem enc_ne_undef (t : STy) (x : (t.T U.M)) : enc U.M t x ≠ .undef := by
  cases t with
  | user n => exact UEnc_ne _ _
  | fixed k => cases k <;> simp [enc, FW.val]
  | hmap k v => simp [enc, encMap]
  | hset k => simp [enc, encSet]
  | _ => simp [enc]

/-- What `coerce` does at a covered type `r` that a block's result can need:
a `List` returned as an `Array` (a primitive on an array keeps its kind,
`seqVal`) is converted where it is returned. -/
def coerceS : STy → Val → Val
  | .list _, .array xs => .list xs.toList
  | _, v => v

theorem coerceS_enc (r : STy) (x : (r.T U.M)) : coerceS r (enc U.M r x) = enc U.M r x := by
  cases r <;> rfl

theorem ofTy_list {ty : Ty} {b : STy} (h : ofTy ty = some (.list b)) : ∃ t, ty = .list t := by
  cases ty
  case list t => exact ⟨t, rfl⟩
  case named n as => cases as <;> simp [ofTy] at h
  case map k v =>
    unfold ofTy at h
    split at h <;> (try split at h) <;> simp_all [Option.map_eq_some_iff]
  all_goals (try simp only [ofTy] at h)
  all_goals (try split at h)
  all_goals simp_all [Option.map_eq_some_iff]

/-- A covered type's values pass `coerce` unchanged. -/
theorem coerce_enc {ty : Ty} {u : STy} (h : ofTy ty = some u) (x : (u.T U.M)) : coerce ty (enc U.M u x) = enc U.M u x := by
  cases ty
  case map k v => rfl
  all_goals (try simp only [ofTy, reduceCtorEq] at h)
  all_goals first
    | (cases h; rfl)
    | (rename_i t; cases ht : ofTy t <;> rw [ht] at h <;> simp at h; subst h; rfl)
    | (rename_i a b; cases ha : ofTy a <;> cases hb : ofTy b <;> rw [ha, hb] at h <;> simp at h; subst h; rfl)
    | (rename_i n args; cases args <;> simp [ofTy] at h; subst h; rfl)
    | (rename_i b
       have hx : ∃ k, FW.ofU b = some k ∧ STy.fixed k = u := by
         revert h; cases FW.ofU b <;> simp
       obtain ⟨k, hk, rfl⟩ := hx
       unfold FW.ofU at hk
       split at hk <;> cases hk <;> rfl)
    | (rename_i b
       have hx : ∃ k, FW.ofS b = some k ∧ STy.fixed k = u := by
         revert h; cases FW.ofS b <;> simp
       obtain ⟨k, hk, rfl⟩ := hx
       unfold FW.ofS at hk
       split at hk <;> cases hk <;> rfl)

/-- A block's result, `coerceS` the encoding, is the encoding once `coerce`
converts it at the declared return type. -/
theorem coerce_of_coerceS {ty : Ty} {r : STy} {w : Val} {x : (r.T U.M)} (h : ofTy ty = some r)
    (hw : coerceS r w = enc U.M r x) : coerce ty w = enc U.M r x := by
  cases r
  case list b =>
    obtain ⟨t, rfl⟩ := ofTy_list h
    cases w
    case array xs => simpa [coerce, coerceS] using hw
    all_goals (simp only [coerceS] at hw; rw [hw]; exact coerce_enc h x)
  all_goals (simp only [coerceS] at hw; rw [hw]; exact coerce_enc h x)

theorem lookup_cons_eq' (n : String) (v : Val) (env : Env) : List.lookup n ((n, v) :: env) = some v := by
  simp [List.lookup]

theorem lookup_cons_ne' {n m : String} (v : Val) (env : Env) (h : m ≠ n) :
    List.lookup n ((m, v) :: env) = List.lookup n env := by
  have : (n == m) = false := by simpa [beq_iff_eq] using fun e => h e.symm
  simp [List.lookup, this]

/-- A local the denotation reads is the evaluator's binding of it. -/
theorem denVar_lookup : ∀ (Γ : Cx) (n : String) (t : STy) (g : Ctx U.M Γ → (t.T U.M)), denVar Γ n t = some g →
    ∀ ρ, (encCtx U.M Γ ρ).lookup n = some (enc U.M t (g ρ))
  | [], _, _, _, h, _ => by simp [denVar] at h
  | (m, u) :: Γ, n, t, g, h, ρ => by
    unfold denVar at h
    by_cases hm : m = n
    · subst hm
      simp only [ite_true] at h
      by_cases hu : u = t
      · subst hu
        simp only [dite_true, Option.some.injEq] at h
        subst h
        simp [encCtx]
      · simp [hu] at h
    · simp only [hm, ite_false] at h
      cases hg : denVar Γ n t with
      | none => rw [hg] at h; simp at h
      | some g' =>
        rw [hg] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        simp only [encCtx]
        rw [lookup_cons_ne' _ _ hm]
        exact denVar_lookup Γ n t g' hg ρ.2

theorem lookupVar_den {Γ : Cx} {n : String} {t : STy} {g : Ctx U.M Γ → (t.T U.M)} (h : denVar Γ n t = some g)
    (ρ : Ctx U.M Γ) (p : Program) (s : EvalState) :
    runM (lookupVar (encCtx U.M Γ ρ) n) p s = .ok (enc U.M t (g ρ), s) := by
  unfold lookupVar
  rw [denVar_lookup Γ n t g h ρ]
  have := enc_ne_undef t (g ρ)
  generalize enc U.M t (g ρ) = w at this ⊢
  cases w <;> first | exact absurd rfl this | rfl

/-- A literal is its value. -/
theorem denLit_val {l : Lit} {t : STy} {x : (t.T U.M)} (h : denLit l t = some x) : litVal l = enc U.M t x := by
  cases l with
  | sint b n =>
    cases t with
    | fixed k => exact denLit_sint h
    | _ => simp [denLit] at h
  | _ => cases t <;> simp [denLit] at h <;> first | (subst h; rfl) | rfl


theorem intV_int' {x y : Int} (h : IntV (.int y) x) : x = y := by
  rcases h with h | ⟨n, hn, _⟩
  · cases h; rfl
  · cases hn

theorem arms_list_cons' {ap : Val → List Val → EvalM Val} {p : Program} {s s' : EvalState} {v h : Val}
    {t : List Val} (hr : runM (evalPrimArms ap .list_cons [h, .list t]) p s = .ok (v, s')) :
    v = .list (h :: t) := by
  unfold evalPrimArms at hr
  dsimp only at hr
  obtain ⟨⟨xs, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ hr
  have h1' : (Except.ok ((t, false), s) : Res (List Val × Bool)) = .ok ((xs, arr), s1) := h1
  cases h1'
  obtain ⟨rfl, -⟩ := runM_pure_ok' h2
  rfl

theorem arms_bool_and' {ap : Val → List Val → EvalM Val} {p : Program} {s s' : EvalState} {v : Val}
    {x y : Bool} (hr : runM (evalPrimArms ap .bool_and [.bool x, .bool y]) p s = .ok (v, s')) :
    v = .bool (x && y) := by
  have hb : runM (evalPrimArms ap .bool_and [.bool x, .bool y]) p s =
      runM (do let x ← boolOf (.bool x); let y ← boolOf (.bool y); pure (Val.bool (x && y)) : EvalM Val) p s := by
    unfold evalPrimArms; rfl
  rw [hb] at hr
  obtain ⟨rfl, -⟩ := runM_pure_ok' hr
  rfl

theorem arms_bool_or' {ap : Val → List Val → EvalM Val} {p : Program} {s s' : EvalState} {v : Val}
    {x y : Bool} (hr : runM (evalPrimArms ap .bool_or [.bool x, .bool y]) p s = .ok (v, s')) :
    v = .bool (x || y) := by
  have hb : runM (evalPrimArms ap .bool_or [.bool x, .bool y]) p s =
      runM (do let x ← boolOf (.bool x); let y ← boolOf (.bool y); pure (Val.bool (x || y)) : EvalM Val) p s := by
    unfold evalPrimArms; rfl
  rw [hb] at hr
  obtain ⟨rfl, -⟩ := runM_pure_ok' hr
  rfl

/-- A primitive, run by its arm on encoded arguments, returns the encoding of `f`. -/
abbrev PrimSem (M : TyMap) (op : Prim) (t : STy) (ts : List STy) (f : Ts M ts → t.T M) : Prop :=
  ∀ (ap : Val → List Val → EvalM Val) (x : Ts M ts) (p : Program) (s s' : EvalState) (v : Val),
    runM (evalPrimArms ap op (encs M ts x)) p s = .ok (v, s') → v = enc M t (f x)

theorem prim_nat_add : PrimSem U.M .nat_add .nat [.nat, .nat] (fun x => x.1 + x.2.1) := by
  intro ap x p s s' v h
  obtain ⟨a, b, ha, hb, hv, -⟩ := arms_nat_add h
  cases ha; cases hb; exact hv

theorem prim_nat_sub : PrimSem U.M .nat_sub .nat [.nat, .nat] (fun x => x.1 - x.2.1) := by
  intro ap x p s s' v h
  obtain ⟨a, b, ha, hb, hv, -⟩ := arms_nat_sub h
  cases ha; cases hb; exact hv

theorem prim_nat_mul : PrimSem U.M .nat_mul .nat [.nat, .nat] (fun x => x.1 * x.2.1) := by
  intro ap x p s s' v h
  obtain ⟨a, b, ha, hb, hv, -⟩ := arms_nat_mul h
  cases ha; cases hb; exact hv

theorem prim_nat_div : PrimSem U.M .nat_div .nat [.nat, .nat] (fun x => x.1 / x.2.1) := by
  intro ap x p s s' v h
  obtain ⟨a, b, ha, hb, hv, -⟩ := arms_nat_div h
  cases ha; cases hb; exact hv

theorem prim_nat_mod : PrimSem U.M .nat_mod .nat [.nat, .nat] (fun x => x.1 % x.2.1) := by
  intro ap x p s s' v h
  obtain ⟨a, b, ha, hb, hv, -⟩ := arms_nat_mod h
  cases ha; cases hb; exact hv

theorem prim_nat_eq : PrimSem U.M .nat_eq .bool [.nat, .nat] (fun x => decide (x.1 = x.2.1)) := by
  intro ap x p s s' v h
  obtain ⟨a, b, ha, hb, hv, -⟩ := arms_nat_eq h
  cases ha; cases hb; exact hv

theorem prim_nat_lt : PrimSem U.M .nat_lt .bool [.nat, .nat] (fun x => decide (x.1 < x.2.1)) := by
  intro ap x p s s' v h
  obtain ⟨a, b, ha, hb, hv, -⟩ := arms_nat_lt h
  cases ha; cases hb; exact hv

theorem prim_nat_le : PrimSem U.M .nat_le .bool [.nat, .nat] (fun x => decide (x.1 ≤ x.2.1)) := by
  intro ap x p s s' v h
  obtain ⟨a, b, ha, hb, hv, -⟩ := arms_nat_le h
  cases ha; cases hb; exact hv

theorem prim_int_add : PrimSem U.M .int_add .int [.int, .int] (fun x => x.1 + x.2.1) := by
  intro ap x p s s' v h
  obtain ⟨a, b, ha, hb, hv, -⟩ := arms_int_add h
  rw [intV_int' ha, intV_int' hb] at hv; exact hv

theorem prim_int_sub : PrimSem U.M .int_sub .int [.int, .int] (fun x => x.1 - x.2.1) := by
  intro ap x p s s' v h
  obtain ⟨a, b, ha, hb, hv, -⟩ := arms_int_sub h
  rw [intV_int' ha, intV_int' hb] at hv; exact hv

theorem prim_int_mul : PrimSem U.M .int_mul .int [.int, .int] (fun x => x.1 * x.2.1) := by
  intro ap x p s s' v h
  obtain ⟨a, b, ha, hb, hv, -⟩ := arms_int_mul h
  rw [intV_int' ha, intV_int' hb] at hv; exact hv

theorem prim_int_div : PrimSem U.M .int_div .int [.int, .int] (fun x => x.1 / x.2.1) := by
  intro ap x p s s' v h
  obtain ⟨a, b, ha, hb, hv, -⟩ := arms_int_div h
  rw [intV_int' ha, intV_int' hb] at hv; exact hv

theorem prim_int_mod : PrimSem U.M .int_mod .int [.int, .int] (fun x => x.1 % x.2.1) := by
  intro ap x p s s' v h
  obtain ⟨a, b, ha, hb, hv, -⟩ := arms_int_mod h
  rw [intV_int' ha, intV_int' hb] at hv; exact hv

theorem prim_int_eq : PrimSem U.M .int_eq .bool [.int, .int] (fun x => decide (x.1 = x.2.1)) := by
  intro ap x p s s' v h
  obtain ⟨a, b, ha, hb, hv, -⟩ := arms_int_eq h
  rw [intV_int' ha, intV_int' hb] at hv; exact hv

theorem prim_int_lt : PrimSem U.M .int_lt .bool [.int, .int] (fun x => decide (x.1 < x.2.1)) := by
  intro ap x p s s' v h
  obtain ⟨a, b, ha, hb, hv, -⟩ := arms_int_lt h
  rw [intV_int' ha, intV_int' hb] at hv; exact hv

theorem prim_int_le : PrimSem U.M .int_le .bool [.int, .int] (fun x => decide (x.1 ≤ x.2.1)) := by
  intro ap x p s s' v h
  obtain ⟨a, b, ha, hb, hv, -⟩ := arms_int_le h
  rw [intV_int' ha, intV_int' hb] at hv; exact hv

theorem prim_string_append : PrimSem U.M .string_append .string [.string, .string] (fun x => x.1 ++ x.2.1) := by
  intro ap x p s s' v h
  obtain ⟨a, b, ha, hb, hv, -⟩ := arms_string_append h
  cases ha; cases hb; exact hv

theorem prim_bool_not : PrimSem U.M .bool_not .bool [.bool] (fun x => !x.1) := by
  intro ap x p s s' v h
  obtain ⟨a, ha, hv, -⟩ := arms_bool_not h
  cases ha; exact hv

theorem prim_bool_and : PrimSem U.M .bool_and .bool [.bool, .bool] (fun x => x.1 && x.2.1) := by
  intro ap x p s s' v h
  exact arms_bool_and' h

theorem prim_bool_or : PrimSem U.M .bool_or .bool [.bool, .bool] (fun x => x.1 || x.2.1) := by
  intro ap x p s s' v h
  exact arms_bool_or' h

theorem prim_list_nil (u : STy) : PrimSem U.M .list_nil (.list u) [] (fun _ => []) := by
  intro ap x p s s' v h
  exact (arms_list_nil h).1

theorem prim_list_cons (u : STy) : PrimSem U.M .list_cons (.list u) [u, .list u] (fun x => x.1 :: x.2.1) := by
  intro ap x p s s' v h
  exact arms_list_cons' h

theorem arms_list_is_empty' {ap : Val → List Val → EvalM Val} {p : Program} {a v : Val} {s s' : EvalState}
    (h : runM (evalPrimArms ap .list_is_empty [a]) p s = .ok (v, s')) :
    ∃ l, (a = .list l ∨ a = .array l.toArray) ∧ v = .bool l.isEmpty ∧ s' = s := by
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨x, s1, hx, rfl, rfl⟩ := un_arm h
  cases a with
  | list xs =>
    simp only [seqOf] at hx
    obtain ⟨rfl, rfl⟩ := runM_pure_ok' hx
    exact ⟨xs, Or.inl rfl, rfl, rfl⟩
  | array xs =>
    simp only [seqOf] at hx
    obtain ⟨rfl, rfl⟩ := runM_pure_ok' hx
    exact ⟨xs.toList, Or.inr (by simp), rfl, rfl⟩
  | _ => simp only [seqOf] at hx; exact (runM_failWith_ne hx).elim

theorem prim_string_eq : PrimSem U.M .string_eq .bool [.string, .string] (fun x => decide (x.1 = x.2.1)) := by
  intro ap x p s s' v h
  obtain ⟨a, b, ha, hb, hv, -⟩ := arms_string_eq h
  cases ha; cases hb; exact hv

theorem prim_int_of_nat : PrimSem U.M .int_of_nat .int [.nat] (fun x => Int.ofNat x.1) := by
  intro ap x p s s' v h
  obtain ⟨a, ha, hv, -⟩ := arms_int_of_nat h
  cases ha; exact hv

theorem prim_int_to_nat : PrimSem U.M .int_to_nat .nat [.int] (fun x => x.1.toNat) := by
  intro ap x p s s' v h
  obtain ⟨a, ha, hv, -⟩ := arms_int_to_nat h
  rw [intV_int' ha] at hv; exact hv

theorem prim_int_nat_abs : PrimSem U.M .int_nat_abs .nat [.int] (fun x => x.1.natAbs) := by
  intro ap x p s s' v h
  obtain ⟨a, ha, hv, -⟩ := arms_int_nat_abs h
  rw [intV_int' ha] at hv; exact hv

theorem prim_prod_mk (a b : STy) : PrimSem U.M .prod_mk (.prod a b) [a, b] (fun x => (x.1, x.2.1)) := by
  intro ap x p s s' v h
  exact (arms_prod_mk h).1

theorem prim_list_length (u : STy) : PrimSem U.M .list_length .nat [.list u] (fun x => x.1.length) := by
  intro ap x p s s' v h
  obtain ⟨l, hl, hv, -⟩ := arms_list_length h
  rcases hl with hl | hl
  · simp only [enc] at hl
    cases hl
    rw [hv]; simp [enc]
  · simp only [enc] at hl
    cases hl

theorem prim_list_is_empty (u : STy) : PrimSem U.M .list_is_empty .bool [.list u] (fun x => x.1.isEmpty) := by
  intro ap x p s s' v h
  obtain ⟨l, hl, hv, -⟩ := arms_list_is_empty' h
  rcases hl with hl | hl
  · simp only [enc] at hl
    cases hl
    rw [hv]
    obtain ⟨xs, _⟩ := x
    cases xs <;> rfl
  · simp only [enc] at hl
    cases hl

theorem prim_prod_fst (a b : STy) : PrimSem U.M .prod_fst a [.prod a b] (fun x => x.1.1) := by
  intro ap x p s s' v h
  obtain ⟨y, z, hy, hv, -⟩ := arms_prod_fst h
  simp only [enc] at hy
  cases hy; exact hv

theorem prim_prod_snd (a b : STy) : PrimSem U.M .prod_snd b [.prod a b] (fun x => x.1.2) := by
  intro ap x p s s' v h
  obtain ⟨y, z, hy, hv, -⟩ := arms_prod_snd h
  simp only [enc] at hy
  cases hy; exact hv

/-- **Every primitive of `denPrim`**, evaluated by `evalPrim` on encoded
arguments, returns the encoding of the Lean function the denotation gives it. -/
theorem denPrim_sound {op : Prim} {t : STy} {ts : List STy} {f : Ts U.M ts → (t.T U.M)}
    (h : denPrim op t = some ⟨ts, f⟩) (ap : Val → List Val → EvalM Val) (x : Ts U.M ts)
    (p : Program) (s s' : EvalState) (v : Val)
    (hr : runM (evalPrim ap op (encs U.M ts x)) p s = .ok (v, s')) : v = enc U.M t (f x) := by
  have ha := evalPrim_ok _ _ _ _ _ _ _ hr
  clear hr
  cases t with
  | nat =>
    simp only [denPrim] at h
    split at h
    · rename_i hop; subst hop; simp only [Option.some.injEq, Sigma.mk.injEq] at h; obtain ⟨rfl, h⟩ := h; cases h; exact prim_nat_add ap x p s s' v ha
    split at h
    · rename_i hop; subst hop; simp only [Option.some.injEq, Sigma.mk.injEq] at h; obtain ⟨rfl, h⟩ := h; cases h; exact prim_nat_sub ap x p s s' v ha
    split at h
    · rename_i hop; subst hop; simp only [Option.some.injEq, Sigma.mk.injEq] at h; obtain ⟨rfl, h⟩ := h; cases h; exact prim_nat_mul ap x p s s' v ha
    split at h
    · rename_i hop; subst hop; simp only [Option.some.injEq, Sigma.mk.injEq] at h; obtain ⟨rfl, h⟩ := h; cases h; exact prim_nat_div ap x p s s' v ha
    split at h
    · rename_i hop; subst hop; simp only [Option.some.injEq, Sigma.mk.injEq] at h; obtain ⟨rfl, h⟩ := h; cases h; exact prim_nat_mod ap x p s s' v ha
    split at h
    · rename_i hop; subst hop; simp only [Option.some.injEq, Sigma.mk.injEq] at h; obtain ⟨rfl, h⟩ := h; cases h; exact prim_int_to_nat ap x p s s' v ha
    split at h
    · rename_i hop; subst hop; simp only [Option.some.injEq, Sigma.mk.injEq] at h; obtain ⟨rfl, h⟩ := h; cases h; exact prim_int_nat_abs ap x p s s' v ha
    simp at h
  | int =>
    simp only [denPrim] at h
    split at h
    · rename_i hop; subst hop; simp only [Option.some.injEq, Sigma.mk.injEq] at h; obtain ⟨rfl, h⟩ := h; cases h; exact prim_int_add ap x p s s' v ha
    split at h
    · rename_i hop; subst hop; simp only [Option.some.injEq, Sigma.mk.injEq] at h; obtain ⟨rfl, h⟩ := h; cases h; exact prim_int_sub ap x p s s' v ha
    split at h
    · rename_i hop; subst hop; simp only [Option.some.injEq, Sigma.mk.injEq] at h; obtain ⟨rfl, h⟩ := h; cases h; exact prim_int_mul ap x p s s' v ha
    split at h
    · rename_i hop; subst hop; simp only [Option.some.injEq, Sigma.mk.injEq] at h; obtain ⟨rfl, h⟩ := h; cases h; exact prim_int_div ap x p s s' v ha
    split at h
    · rename_i hop; subst hop; simp only [Option.some.injEq, Sigma.mk.injEq] at h; obtain ⟨rfl, h⟩ := h; cases h; exact prim_int_mod ap x p s s' v ha
    split at h
    · rename_i hop; subst hop; simp only [Option.some.injEq, Sigma.mk.injEq] at h; obtain ⟨rfl, h⟩ := h; cases h; exact prim_int_of_nat ap x p s s' v ha
    simp at h
  | bool =>
    simp only [denPrim] at h
    split at h
    · rename_i hop; subst hop; simp only [Option.some.injEq, Sigma.mk.injEq] at h; obtain ⟨rfl, h⟩ := h; cases h; exact prim_nat_eq ap x p s s' v ha
    split at h
    · rename_i hop; subst hop; simp only [Option.some.injEq, Sigma.mk.injEq] at h; obtain ⟨rfl, h⟩ := h; cases h; exact prim_nat_lt ap x p s s' v ha
    split at h
    · rename_i hop; subst hop; simp only [Option.some.injEq, Sigma.mk.injEq] at h; obtain ⟨rfl, h⟩ := h; cases h; exact prim_nat_le ap x p s s' v ha
    split at h
    · rename_i hop; subst hop; simp only [Option.some.injEq, Sigma.mk.injEq] at h; obtain ⟨rfl, h⟩ := h; cases h; exact prim_int_eq ap x p s s' v ha
    split at h
    · rename_i hop; subst hop; simp only [Option.some.injEq, Sigma.mk.injEq] at h; obtain ⟨rfl, h⟩ := h; cases h; exact prim_int_lt ap x p s s' v ha
    split at h
    · rename_i hop; subst hop; simp only [Option.some.injEq, Sigma.mk.injEq] at h; obtain ⟨rfl, h⟩ := h; cases h; exact prim_int_le ap x p s s' v ha
    split at h
    · rename_i hop; subst hop; simp only [Option.some.injEq, Sigma.mk.injEq] at h; obtain ⟨rfl, h⟩ := h; cases h; exact prim_bool_not ap x p s s' v ha
    split at h
    · rename_i hop; subst hop; simp only [Option.some.injEq, Sigma.mk.injEq] at h; obtain ⟨rfl, h⟩ := h; cases h; exact prim_bool_and ap x p s s' v ha
    split at h
    · rename_i hop; subst hop; simp only [Option.some.injEq, Sigma.mk.injEq] at h; obtain ⟨rfl, h⟩ := h; cases h; exact prim_bool_or ap x p s s' v ha
    split at h
    · rename_i hop; subst hop; simp only [Option.some.injEq, Sigma.mk.injEq] at h; obtain ⟨rfl, h⟩ := h; cases h; exact prim_string_eq ap x p s s' v ha
    simp at h
  | string =>
    simp only [denPrim] at h
    split at h
    · rename_i hop; subst hop; simp only [Option.some.injEq, Sigma.mk.injEq] at h; obtain ⟨rfl, h⟩ := h; cases h; exact prim_string_append ap x p s s' v ha
    simp at h
  | list u =>
    simp only [denPrim] at h
    split at h
    · rename_i hop; subst hop; simp only [Option.some.injEq, Sigma.mk.injEq] at h; obtain ⟨rfl, h⟩ := h; cases h; exact prim_list_nil u ap x p s s' v ha
    split at h
    · rename_i hop; subst hop; simp only [Option.some.injEq, Sigma.mk.injEq] at h; obtain ⟨rfl, h⟩ := h; cases h; exact prim_list_cons u ap x p s s' v ha
    simp at h
  | prod a b =>
    simp only [denPrim] at h
    split at h
    · rename_i hop; subst hop; simp only [Option.some.injEq, Sigma.mk.injEq] at h; obtain ⟨rfl, h⟩ := h; cases h; exact prim_prod_mk a b ap x p s s' v ha
    simp at h
  | unit | option _ | user _ | fixed _ | array _ | float | char | hmap _ _ | hset _ => simp [denPrim] at h

/-- **Every primitive of `denPrimH`**, at any hinted argument types. -/
theorem denPrimH_sound {op : Prim} {t : STy} {hs : List STy} {ts : List STy} {f : Ts U.M ts → (t.T U.M)}
    (h : denPrimH op t hs = some ⟨ts, f⟩) (ap : Val → List Val → EvalM Val) (x : Ts U.M ts)
    (p : Program) (s s' : EvalState) (v : Val)
    (hr : runM (evalPrim ap op (encs U.M ts x)) p s = .ok (v, s')) : v = enc U.M t (f x) := by
  have ha := evalPrim_ok _ _ _ _ _ _ _ hr
  clear hr
  unfold denPrimH at h
  split at h
  · rename_i u
    split at h
    · split at h
      · rename_i hop; subst hop; simp only [Option.some.injEq, Sigma.mk.injEq] at h; obtain ⟨rfl, h⟩ := h; cases h; exact prim_list_length u ap x p s s' v ha
      · simp at h
    · split at h
      · rename_i hop; subst hop; simp only [Option.some.injEq, Sigma.mk.injEq] at h; obtain ⟨rfl, h⟩ := h; cases h; exact prim_list_is_empty u ap x p s s' v ha
      · simp at h
    · simp at h
  · rename_i a b
    split at h
    · rename_i hop; subst hop
      split at h
      · rename_i ht; subst ht; simp only [Option.some.injEq, Sigma.mk.injEq] at h; obtain ⟨rfl, h⟩ := h; cases h; exact prim_prod_fst a b ap x p s s' v ha
      · simp at h
    split at h
    · rename_i hop; subst hop
      split at h
      · rename_i ht; subst ht; simp only [Option.some.injEq, Sigma.mk.injEq] at h; obtain ⟨rfl, h⟩ := h; cases h; exact prim_prod_snd a b ap x p s s' v ha
      · simp at h
    · simp at h
  · simp at h

/-- **Every primitive of `denPrimA`.** -/
theorem denPrimA_sound {op : Prim} {t : STy} {hs : Option (List STy)} {ts : List STy} {f : Ts U.M ts → (t.T U.M)}
    (h : denPrimA op t hs = some ⟨ts, f⟩) (ap : Val → List Val → EvalM Val) (x : Ts U.M ts)
    (p : Program) (s s' : EvalState) (v : Val)
    (hr : runM (evalPrim ap op (encs U.M ts x)) p s = .ok (v, s')) : v = enc U.M t (f x) := by
  unfold denPrimA at h
  split at h
  · rename_i r hp; cases h; exact denPrim_sound hp ap x p s s' v hr
  · split at h
    · rename_i r hp; cases h; exact denFixed_sound hp ap x p s s' v (evalPrim_ok _ _ _ _ _ _ _ hr)
    · split at h
      · rename_i r hp; cases h; exact denArr_sound hp ap x p s s' v (evalPrim_ok _ _ _ _ _ _ _ hr)
      · split at h
        · rename_i r hp; cases h; exact denFC_sound hp ap x p s s' v (evalPrim_ok _ _ _ _ _ _ _ hr)
        · split at h
          · rename_i r hp; cases h; exact denMap_sound hp ap x p s s' v (evalPrim_ok _ _ _ _ _ _ _ hr)
          · split at h
            · rename_i r hp; cases h; exact denMisc_sound hp ap x p s s' v (evalPrim_ok _ _ _ _ _ _ _ hr)
            · split at h
              · rename_i r hp; cases h; exact denConv_sound hp ap x p s s' v (evalPrim_ok _ _ _ _ _ _ _ hr)
              · split at h
                · cases hs with
                  | none => simp at h
                  | some hs => exact denPrimH_sound h ap x p s s' v hr
                · simp at h

end

end Correctness.Transcription
