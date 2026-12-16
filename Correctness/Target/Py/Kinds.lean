import Leanto.Backend.PyCheck
import Correctness.Target.TS.Opq
import Correctness.Target.Rust.Check

/-!
# Kinds: what a value is, and the IR's conversion at a binding

The Python checker (Leanto/Backend/PyCheck.lean) checks each expression at a `Kind`.
`KV k v` is what that says of the IR value `v`, and it is what makes the IR's
conversion at a binding of type `t` (`Eval.coerce`) leave `v` alone when
`k = tyKind t` (`coerce_of_kv`); a value converted from one of `coerceKind t` has its
type's kind (`kv_coerce`). A list kind also holds of `undef`, the value of a declared
variable before its first assignment (which no expression reads: `lookupVar` fails on
it). The primitives' table (`primArgs`) is proved against `evalPrim` here
(`prim_kv`): operands of the kinds it names give a result of the kind asked for.
-/

namespace Correctness.Target.Py

open Leanto.IR Leanto.IR.Eval Correctness.Eval
open Leanto.Backend.Python.Ast
open Correctness.Target.Rust (FA)

/-- What the kind `k` says of an IR value. -/
def KV : Kind → Val → Prop
  | .any, _ => True
  | .lst, v => v = .undef ∨ ∃ xs, v = .list xs
  | .arr, v => v = .undef ∨ ∃ xs, v = .array xs
  | .sq, v => v = .undef ∨ (∃ xs, v = .list xs) ∨ ∃ xs, v = .array xs
  | .uw, v => ∀ n, v ≠ .nat n
  | .sw, v => (∀ n, v ≠ .nat n) ∧ ∀ i, v ≠ .int i

theorem KV.mono {k k' : Kind} (hle : k.le k' = true) {v : Val} (h : KV k v) : KV k' v := by
  cases k <;> cases k' <;> simp [Kind.le] at hle <;> simp only [KV] at h ⊢ <;> first
    | trivial | exact h
    | (rcases h with h | h <;> simp [h])

theorem Kind.meet_le {k k' m : Kind} (h : k.meet k' = some m) : m.le k = true ∧ m.le k' = true := by
  revert h; cases k <;> cases k' <;> cases m <;> decide

/-- Values of the kinds' meets are of the first kinds. -/
theorem fa_meets_left : ∀ {ks ks' ms : List Kind} {vs : List Val}, meets ks ks' = some ms →
    FA KV ms vs → FA KV ks vs
  | [], [], _, _, h, hv => by simp only [meets, Option.some.injEq] at h; subst h; exact hv
  | k :: ks, k' :: ks', _, _, h, hv => by
    simp only [meets] at h
    split at h
    · rename_i m ms hm hms
      simp only [Option.some.injEq] at h
      subst h
      cases hv with
      | cons h1 h2 => exact .cons (KV.mono (Kind.meet_le hm).1 h1) (fa_meets_left hms h2)
    · cases h
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => by simp [meets] at h

theorem kv_lst_array {xs : Array Val} (h : KV .lst (.array xs)) : False := by
  rcases h with h | ⟨_, h⟩ <;> cases h

theorem kv_arr_list {xs : List Val} (h : KV .arr (.list xs)) : False := by
  rcases h with h | ⟨_, h⟩ <;> cases h

theorem coerce_of_kv {t : Ty} {v : Val} (h : KV (tyKind t) v) : coerce t v = v := by
  cases t <;> simp only [tyKind, KV] at h <;> first
    | (rcases h with rfl | ⟨_, rfl⟩ <;> rfl)
    | (cases v <;> simp_all [coerce])

/-- `coerce` twice is `coerce` once. -/
theorem coerce_idem (t : Ty) (x : Val) : coerce t (coerce t x) = coerce t x := by
  cases t <;> cases x <;> rfl

theorem kv_coerce {t : Ty} {v : Val} (h : KV (coerceKind t) v) : KV (tyKind t) (coerce t v) := by
  cases t <;> cases v <;> simp_all [coerceKind, tyKind, KV, coerce]

/-- A value of its type's kind is of the kind a conversion to the type needs. -/
theorem kv_coerceKind {t : Ty} {v : Val} (h : KV (tyKind t) v) : KV (coerceKind t) v := by
  cases t <;> simp only [tyKind, coerceKind, KV] at h ⊢ <;> first
    | trivial
    | (rcases h with h | h <;> simp [h])

theorem kv_undef (k : Kind) : KV k .undef := by cases k <;> simp [KV]

theorem kv_lit {k : Kind} {l : Lit} (h : litOk k l = true) : KV k (litVal l) := by
  cases l <;> cases k <;> simp_all [litOk, Kind.weak, KV, litVal]

/-- Every variable of an environment has its kind. -/
def EnvK (Γ : String → Kind) (env : Env) : Prop := ∀ x v, (x, v) ∈ env → KV (Γ x) v

theorem EnvK.cons {Γ : String → Kind} {env : Env} {x : String} {v : Val}
    (hv : KV (Γ x) v) (h : EnvK Γ env) : EnvK Γ ((x, v) :: env) := by
  intro y w hm
  rcases List.mem_cons.mp hm with he | hm
  · cases he; exact hv
  · exact h y w hm

theorem EnvK.drop {Γ : String → Kind} {env : Env} (n : Nat) (h : EnvK Γ env) : EnvK Γ (env.drop n) :=
  fun y w hm => h y w (List.mem_of_mem_drop hm)

theorem EnvK.append {Γ : String → Kind} {e1 e2 : Env} (h1 : EnvK Γ e1) (h2 : EnvK Γ e2) :
    EnvK Γ (e1 ++ e2) := by
  intro y w hm
  rcases List.mem_append.mp hm with hm | hm
  · exact h1 y w hm
  · exact h2 y w hm

theorem EnvK.lookup {Γ : String → Kind} {env : Env} (h : EnvK Γ env) {x : String} {v : Val}
    (hl : env.lookup x = some v) : KV (Γ x) v := by
  induction env with
  | nil => simp at hl
  | cons hd tl ih =>
    obtain ⟨y, w⟩ := hd
    simp only [List.lookup] at hl
    by_cases hxy : x = y
    · subst hxy
      simp at hl
      subst hl
      exact h x w (by simp)
    · have : (x == y) = false := by simpa using hxy
      rw [this] at hl
      exact ih (fun z u hm => h z u (List.mem_cons_of_mem _ hm)) hl

/-- The result of an action, whenever it returns, is of kind `k`. -/
def KRes (k : Kind) (m : EvalM Val) (p : Program) : Prop :=
  ∀ s v s', runM m p s = .ok (v, s') → KV k v

theorem KRes.any (m : EvalM Val) (p : Program) : KRes .any m p := fun _ _ _ _ => trivial


/-! ## The primitives' table -/

section prims
variable {ap : Val → List Val → EvalM Val} {p : Program} {s s' : EvalState} {v : Val}

theorem runM_refuse_ne {α : Type} {what why : String} {a : α} (h : runM (refuse what why : EvalM α) p s = .ok (a, s')) :
    False := by cases h

/-- Peel the binds off an ok run down to its `pure`. -/
syntax "peel" ident : tactic
macro_rules
  | `(tactic| peel $h) => `(tactic| (repeat (obtain ⟨_, _, _, $h:ident⟩ := runM_bind_inv _ _ _ _ _ _ $h:ident)))

theorem arms_list {op : Prim} (hal : alwaysList op = true) {vs : List Val}
    (h : runM (evalPrimArms ap op vs) p s = .ok (v, s')) : ∃ ys, v = .list ys := by
  cases op <;> simp only [alwaysList, Bool.false_eq_true] at hal <;>
  · rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, vs⟩⟩⟩ <;> unfold evalPrimArms at h <;> dsimp only at h <;>
      first
        | exact (runM_refuse_ne h).elim
        | (peel h; obtain ⟨rfl, -⟩ := runM_pure_ok' h; exact ⟨_, rfl⟩)

theorem arms_array {op : Prim} (hal : alwaysArray op = true) {vs : List Val}
    (h : runM (evalPrimArms ap op vs) p s = .ok (v, s')) : ∃ ys, v = .array ys := by
  cases op <;> simp only [alwaysArray, Bool.false_eq_true] at hal <;>
  · rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, _ | ⟨f, vs⟩⟩⟩⟩⟩ <;> unfold evalPrimArms at h <;> dsimp only at h <;>
      first
        | exact (runM_refuse_ne h).elim
        | (peel h; obtain ⟨rfl, -⟩ := runM_pure_ok' h; exact ⟨_, rfl⟩)
        | (peel h; split at h <;> (try peel h) <;> obtain ⟨rfl, -⟩ := runM_pure_ok' h <;> exact ⟨_, rfl⟩)

/-- A sequence of the kind of the sequence `seqOf` read. -/
def SameSeq (a v : Val) : Prop :=
  (∃ xs ys, a = .list xs ∧ v = .list ys) ∨ (∃ xs ys, a = .array xs ∧ v = .array ys)

theorem sameSeq_seqVal {a : Val} {xs : List Val} {arr : Bool} {s1 : EvalState}
    (hx : runM (seqOf a) p s = .ok ((xs, arr), s1)) (ys : List Val) : SameSeq a (seqVal arr ys) := by
  obtain ⟨hk, -⟩ := Correctness.Target.TS.seqOf_ok hx
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl ⟨_, _, rfl, rfl⟩
  · exact .inr ⟨_, _, rfl, rfl⟩

theorem arms_seq {op : Prim} {i : Nat} (hpos : seqPos op = some i) {vs : List Val}
    (h : runM (evalPrimArms ap op vs) p s = .ok (v, s')) : ∃ a, vs[i]? = some a ∧ SameSeq a v := by
  cases op <;> simp only [seqPos, reduceCtorEq, Option.some.injEq] at hpos <;> subst hpos <;>
  · rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, vs⟩⟩⟩⟩ <;> unfold evalPrimArms at h <;> dsimp only at h <;>
      first
        | exact (runM_refuse_ne h).elim
        | (obtain ⟨⟨xs, arr⟩, s1, hx, h⟩ := runM_bind_inv _ _ _ _ _ _ h
           peel h
           obtain ⟨rfl, -⟩ := runM_pure_ok' h
           exact ⟨_, rfl, sameSeq_seqVal hx _⟩)

theorem arms_append {a b : Val} (h : runM (evalPrimArms ap .list_append [a, b]) p s = .ok (v, s')) :
    ((∃ xs, a = .list xs) ∧ ∃ ys, v = .list ys) ∨
      ((∃ xs, a = .array xs) ∧ (((∃ ys, b = .list ys) ∧ ∃ zs, v = .list zs) ∨
        ((∃ ys, b = .array ys) ∧ ∃ zs, v = .array zs))) := by
  unfold evalPrimArms at h
  dsimp only at h
  obtain ⟨⟨xs, arr1⟩, s1, hx, h⟩ := runM_bind_inv _ _ _ _ _ _ h
  obtain ⟨⟨ys, arr2⟩, s2, hy, h⟩ := runM_bind_inv _ _ _ _ _ _ h
  obtain ⟨rfl, -⟩ := runM_pure_ok' h
  obtain ⟨hk1, -⟩ := Correctness.Target.TS.seqOf_ok hx
  obtain ⟨hk2, -⟩ := Correctness.Target.TS.seqOf_ok hy
  rcases hk1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl ⟨⟨_, rfl⟩, xs ++ ys, by simp [seqVal]⟩
  · rcases hk2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inr ⟨⟨_, rfl⟩, .inl ⟨⟨_, rfl⟩, xs ++ ys, by simp [seqVal]⟩⟩
    · exact .inr ⟨⟨_, rfl⟩, .inr ⟨⟨_, rfl⟩, (xs ++ ys).toArray, by simp [seqVal]⟩⟩

theorem arms_to_list {a : Val} (h : runM (evalPrimArms ap .array_to_list [a]) p s = .ok (v, s')) :
    ((∃ xs, a = .array xs) ∧ ∃ ys, v = .list ys) ∨ ((∃ xs, a = .list xs) ∧ ∃ ys, v = .array ys) := by
  unfold evalPrimArms at h
  dsimp only at h
  cases a <;> dsimp only at h <;> first
    | exact (runM_failWith_ne h).elim
    | (obtain ⟨rfl, -⟩ := runM_pure_ok' h; first | exact .inl ⟨⟨_, rfl⟩, _, rfl⟩ | exact .inr ⟨⟨_, rfl⟩, _, rfl⟩)

theorem kv_lst_list (ys : List Val) : KV .lst (.list ys) := .inr ⟨_, rfl⟩
theorem kv_arr_array (ys : Array Val) : KV .arr (.array ys) := .inr ⟨_, rfl⟩

theorem sameSeq_lst {a v : Val} (h : SameSeq a v) (ha : KV .lst a) : KV .lst v := by
  rcases h with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, -⟩
  · exact kv_lst_list _
  · exact (kv_lst_array ha).elim

theorem sameSeq_arr {a v : Val} (h : SameSeq a v) (ha : KV .arr a) : KV .arr v := by
  rcases h with ⟨_, _, rfl, -⟩ | ⟨_, _, rfl, rfl⟩
  · exact (kv_arr_list ha).elim
  · exact kv_arr_array _

theorem sameSeq_sq {a v : Val} (h : SameSeq a v) : KV .sq v := by
  rcases h with ⟨_, _, -, rfl⟩ | ⟨_, _, -, rfl⟩
  · exact .inr (.inl ⟨_, rfl⟩)
  · exact .inr (.inr ⟨_, rfl⟩)

theorem fa_length {α β : Type} {r : α → β → Prop} : ∀ {as : List α} {bs : List β}, FA r as bs → as.length = bs.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [fa_length h]

theorem fa_get {ks : List Kind} {vs : List Val} (h : FA KV ks vs) :
    ∀ {i : Nat} {k : Kind} {a : Val}, ks[i]? = some k → vs[i]? = some a → KV k a := by
  induction h with
  | nil => intro i k a hk; simp at hk
  | cons hv _ ih =>
    intro i k a hk ha
    cases i with
    | zero => simp at hk ha; subst hk; subst ha; exact hv
    | succ i => exact ih (by simpa using hk) (by simpa using ha)

theorem uintOfNat_ok {b n : Nat} (h : runM (uintOfNat b n) p s = .ok (v, s')) : ∃ m, v = .uint b m := by
  unfold uintOfNat at h
  split at h <;> first | exact (runM_refuse_ne h).elim | (obtain ⟨rfl, -⟩ := runM_pure_ok' h; exact ⟨_, rfl⟩)

theorem sintBitcast_ok {a b n : Nat} (h : runM (evalPrimArms.sintBitcast a b n) p s = .ok (v, s')) :
    ∃ m, v = .sint b m := by
  unfold evalPrimArms.sintBitcast at h
  split at h
  · exact (runM_refuse_ne h).elim
  · split at h
    · obtain ⟨rfl, -⟩ := runM_pure_ok' h; exact ⟨_, rfl⟩
    · exact (runM_refuse_ne h).elim

theorem arms_uint {b : Nat} {o : String} {vs : List Val} (ho : uintTagged o = true)
    (h : runM (evalPrimArms ap (.uint b o) vs) p s = .ok (v, s')) : ∀ n, v ≠ .nat n := by
  unfold evalPrimArms at h
  dsimp only at h
  generalize evalPrimArms.literalsAs _ _ o vs = args at h
  unfold evalPrimArms.uintPrim at h
  split at h
  · split at h
    all_goals first
      | exact (runM_refuse_ne h).elim
      | (peel h; obtain ⟨rfl, -⟩ := runM_pure_ok' h; intro n hn; cases hn)
      | skip
    all_goals first
      | (simp [uintTagged] at ho; done)
      | (peel h
         first
           | (obtain ⟨m, rfl⟩ := uintOfNat_ok h; intro n hn; cases hn)
           | (obtain ⟨m, rfl⟩ := sintBitcast_ok h; intro n hn; cases hn))
  · exact (runM_refuse_ne h).elim
theorem sintTo_ok {a b : Nat} {i : Int} (h : runM (evalPrimArms.sintTo a b i) p s = .ok (v, s')) :
    ∃ m, v = .sint b m := by
  unfold evalPrimArms.sintTo at h
  split at h
  · obtain ⟨rfl, -⟩ := runM_pure_ok' h; exact ⟨_, rfl⟩
  · exact (runM_refuse_ne h).elim

theorem arms_sint {b : Nat} {o : String} {vs : List Val} (ho : sintTagged o = true)
    (h : runM (evalPrimArms ap (.sint b o) vs) p s = .ok (v, s')) : (∀ n, v ≠ .nat n) ∧ ∀ i, v ≠ .int i := by
  unfold evalPrimArms at h
  dsimp only at h
  generalize evalPrimArms.literalsAsSint b o vs = args at h
  unfold evalPrimArms.sintPrim at h
  split at h
  · split at h
    all_goals first
      | exact (runM_refuse_ne h).elim
      | (simp [sintTagged] at ho; done)
      | (peel h; obtain ⟨rfl, -⟩ := runM_pure_ok' h; (refine ⟨?_, ?_⟩ <;> intro n hn <;> cases hn))
      | (peel h
         first
           | (obtain ⟨m, rfl⟩ := uintOfNat_ok h; (refine ⟨?_, ?_⟩ <;> intro n hn <;> cases hn))
           | (obtain ⟨m, rfl⟩ := sintTo_ok h; (refine ⟨?_, ?_⟩ <;> intro n hn <;> cases hn)))
  · exact (runM_refuse_ne h).elim
/-- **The table is right**: operands of the kinds `primArgs` names give a result of the
kind asked for. -/
theorem prim_kv {op : Prim} {k : Kind} {n : Nat} {ks : List Kind} {vs : List Val}
    (h : primArgs op k n = some ks) (hk : FA KV ks vs)
    (hr : runM (evalPrim ap op vs) p s = .ok (v, s')) : KV k v := by
  have h3 := evalPrim_ok _ _ _ _ _ _ _ hr
  cases k with
  | any => trivial
  | lst =>
    simp only [primArgs] at h
    by_cases hal : alwaysList op = true
    · obtain ⟨ys, rfl⟩ := arms_list hal h3; exact kv_lst_list ys
    by_cases htl : op = .array_to_list
    · subst htl
      simp [alwaysList] at h
      subst h
      rcases hk with _ | ⟨ha, hrest⟩
      cases hrest
      rcases arms_to_list h3 with ⟨-, ys, rfl⟩ | ⟨⟨xs, rfl⟩, -⟩
      · exact kv_lst_list ys
      · exact (kv_arr_list ha).elim
    by_cases hap : op = .list_append
    · subst hap
      simp [alwaysList] at h
      subst h
      rcases hk with _ | ⟨ha, hrest⟩
      rcases hrest with _ | ⟨-, hrest⟩
      cases hrest
      rcases arms_append h3 with ⟨-, ys, rfl⟩ | ⟨⟨xs, rfl⟩, -⟩
      · exact kv_lst_list ys
      · exact (kv_lst_array ha).elim
    cases hpos : seqPos op with
    | none => simp [hal, htl, hap, hpos] at h
    | some i =>
      simp [hal, htl, hap, hpos] at h
      subst h
      obtain ⟨a, ha, hs⟩ := arms_seq hpos h3
      have hlen : i < vs.length := (List.getElem?_eq_some_iff.mp ha).1
      have hlk : i < n := by
        have := fa_length hk
        simp only [List.length_set, List.length_replicate] at this
        omega
      exact sameSeq_lst hs (fa_get hk (by simp [hlk]) ha)
  | arr =>
    simp only [primArgs] at h
    by_cases hal : alwaysArray op = true
    · obtain ⟨ys, rfl⟩ := arms_array hal h3; exact kv_arr_array ys
    by_cases htl : op = .array_to_list
    · subst htl
      simp [alwaysArray] at h
      subst h
      rcases hk with _ | ⟨ha, hrest⟩
      cases hrest
      rcases arms_to_list h3 with ⟨⟨xs, rfl⟩, -⟩ | ⟨-, ys, rfl⟩
      · exact (kv_lst_array ha).elim
      · exact kv_arr_array ys
    by_cases hap : op = .list_append
    · subst hap
      simp [alwaysArray] at h
      subst h
      rcases hk with _ | ⟨ha, hrest⟩
      rcases hrest with _ | ⟨hb, hrest⟩
      cases hrest
      rcases arms_append h3 with ⟨⟨xs, rfl⟩, -⟩ | ⟨-, ⟨⟨ys, rfl⟩, -⟩ | ⟨-, zs, rfl⟩⟩
      · exact (kv_arr_list ha).elim
      · exact (kv_arr_list hb).elim
      · exact kv_arr_array zs
    cases hpos : seqPos op with
    | none => simp [hal, htl, hap, hpos] at h
    | some i =>
      simp [hal, htl, hap, hpos] at h
      subst h
      obtain ⟨a, ha, hs⟩ := arms_seq hpos h3
      have hlen : i < vs.length := (List.getElem?_eq_some_iff.mp ha).1
      have hlk : i < n := by
        have := fa_length hk
        simp only [List.length_set, List.length_replicate] at this
        omega
      exact sameSeq_arr hs (fa_get hk (by simp [hlk]) ha)
  | sq =>
    simp only [primArgs] at h
    by_cases hal : (alwaysList op || alwaysArray op) = true
    · rcases Bool.or_eq_true _ _ ▸ hal with hl | ha
      · obtain ⟨ys, rfl⟩ := arms_list hl h3; exact .inr (.inl ⟨ys, rfl⟩)
      · obtain ⟨ys, rfl⟩ := arms_array ha h3; exact .inr (.inr ⟨ys, rfl⟩)
    by_cases htl : op = .array_to_list
    · subst htl
      simp [alwaysList, alwaysArray] at h
      subst h
      rcases hk with _ | ⟨-, hrest⟩
      cases hrest
      rcases arms_to_list h3 with ⟨-, ys, rfl⟩ | ⟨-, ys, rfl⟩
      · exact .inr (.inl ⟨ys, rfl⟩)
      · exact .inr (.inr ⟨ys, rfl⟩)
    cases hpos : seqPos op with
    | none => simp [hal, htl, hpos] at h
    | some i =>
      obtain ⟨a, -, hs⟩ := arms_seq hpos h3
      exact sameSeq_sq hs
  | uw =>
    cases op
    case uint b o =>
      cases ho : uintTagged o
      · simp [primArgs, ho] at h
      · exact arms_uint ho h3
    all_goals simp [primArgs] at h
  | sw =>
    cases op
    case sint b o =>
      cases ho : sintTagged o
      · simp [primArgs, ho] at h
      · exact arms_sint ho h3
    all_goals simp [primArgs] at h

end prims

end Correctness.Target.Py
