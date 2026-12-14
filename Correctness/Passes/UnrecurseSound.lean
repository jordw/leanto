import Correctness.Passes.UnrecurseExec

/-!
# Unrecurse: a run of call-free code is a derivation

`ex_of_run`: a successful run of the evaluator on code with no call, no closure and only
primitives that compute from their arguments (`cleanE`/`cleanB` for a set `W` of
`PrimPure` primitives) is an `Ex` derivation, and leaves the state as it was but for fuel.
`pureW` is the set of primitives this proof uses, `pureW_pure` proves each `PrimPure`.
-/

namespace Correctness.Passes.UR

open Leanto.IR Leanto.IR.Eval Correctness.Eval Correctness.Passes

/-- The primitives the proofs of `Unrecurse` need, each proved `PrimPure`. -/
def pureW (op : Prim) : Bool :=
  [Prim.nat_eq, .nat_sub, .nat_add, .nat_lt, .nat_le, .nat_mod, .nat_div, .nat_mul,
    .list_cons, .list_nil, .list_append, .list_take, .list_dropn, .list_length,
    .char_of_nat, .nat_repr, .string_append, .option_none, .option_some,
    .prod_fst, .prod_snd, .prod_mk, .array_push, .uint 64 "mul", .int_of_nat, .int_add, .bool_not,
    .stack_new, .stack_push, .stack_top, .stack_pop, .index_zero, .index_add,
    .list_at, .list_done, .list_drop, .string_get, .string_utf8_size, .char_eq, .option_get_d,
    .string_extract].contains op

def snd_SP {α : Type} (c : EvalM α) (P : α → Prop) : Prop :=
  ∀ q s x s1, runM c q s = .ok (x, s1) → s1 = s ∧ P x ∧ ∀ q' s', runM c q' s' = .ok (x, s')

theorem snd_sp_pure {α : Type} {P : α → Prop} (a : α) (h : P a) : snd_SP (pure a : EvalM α) P := by
  intro q s x s1 hr
  rw [runM_pure] at hr; cases hr
  exact ⟨rfl, h, fun _ _ => rfl⟩

theorem snd_sp_throw {α : Type} {P : α → Prop} (e : Fault) : snd_SP (throw e : EvalM α) P := by
  intro q s x s1 hr; rw [runM_throw] at hr; cases hr

theorem snd_sp_failWith {α : Type} {P : α → Prop} (m : String) : snd_SP (failWith m : EvalM α) P :=
  snd_sp_throw _

theorem snd_sp_refuse {α : Type} {P : α → Prop} (a b : String) : snd_SP (refuse a b : EvalM α) P :=
  snd_sp_throw _

theorem snd_sp_bind {α β : Type} {m : EvalM α} {f : α → EvalM β} {Q : α → Prop} {P : β → Prop}
    (hm : snd_SP m Q) (hf : ∀ a, Q a → snd_SP (f a) P) : snd_SP (m >>= f) P := by
  intro q s x s1 hr
  obtain ⟨a, s2, h1, h2⟩ := runM_bind_inv _ _ q s _ _ hr
  obtain ⟨rfl, hq, hall⟩ := hm q s a s2 h1
  obtain ⟨rfl, hp, hall2⟩ := hf a hq q s2 x s1 h2
  exact ⟨rfl, hp, fun q' s' => by rw [runM_bind_ok _ _ q' s' a s' (hall q' s')]; exact hall2 q' s'⟩

theorem snd_sp_natOf (v : Val) : snd_SP (natOf v) (fun _ => True) := by
  unfold natOf; split
  · exact snd_sp_pure _ trivial
  · exact snd_sp_failWith _


theorem snd_sp_mono {α : Type} {c : EvalM α} {P P' : α → Prop} (h : snd_SP c P)
    (hp : ∀ x, P x → P' x) : snd_SP c P' := by
  intro q s x s1 hr
  obtain ⟨h1, h2, h3⟩ := h q s x s1 hr
  exact ⟨h1, hp x h2, h3⟩

theorem snd_sp_intOf (v : Val) : snd_SP (intOf v) (fun _ => True) := by
  unfold intOf; split <;> first | exact snd_sp_pure _ trivial | exact snd_sp_failWith _
theorem snd_sp_boolOf (v : Val) : snd_SP (boolOf v) (fun _ => True) := by
  unfold boolOf; split <;> first | exact snd_sp_pure _ trivial | exact snd_sp_failWith _
theorem snd_sp_strOf (v : Val) : snd_SP (strOf v) (fun _ => True) := by
  unfold strOf; split <;> first | exact snd_sp_pure _ trivial | exact snd_sp_failWith _
theorem snd_sp_charOf (v : Val) : snd_SP (charOf v) (fun _ => True) := by
  unfold charOf; split <;> first | exact snd_sp_pure _ trivial | exact snd_sp_failWith _
theorem snd_sp_uintOf (v : Val) : snd_SP (uintOf v) (fun _ => True) := by
  unfold uintOf; split <;> first | exact snd_sp_pure _ trivial | exact snd_sp_failWith _
theorem snd_sp_listOf (v : Val) : snd_SP (listOf v) (fun l => DD v → ∀ y ∈ l, DD y) := by
  unfold listOf; split
  · exact snd_sp_pure _ (fun h => by cases h; assumption)
  · exact snd_sp_pure _ (fun h => by cases h; assumption)
  · exact snd_sp_failWith _
theorem snd_sp_arrayOf (v : Val) : snd_SP (arrayOf v) (fun l => DD v → ∀ y ∈ l.toList, DD y) := by
  unfold arrayOf; split
  · exact snd_sp_pure _ (fun h => by cases h; assumption)
  · exact snd_sp_pure _ (fun h => by cases h; simpa using ‹_›)
  · exact snd_sp_failWith _
theorem snd_sp_seqOf (v : Val) : snd_SP (seqOf v) (fun l => DD v → ∀ y ∈ l.1, DD y) := by
  unfold seqOf; split
  · exact snd_sp_pure _ (fun h => by cases h; assumption)
  · exact snd_sp_pure _ (fun h => by cases h; assumption)
  · exact snd_sp_failWith _
theorem snd_sp_optOf (v : Val) : snd_SP (optOf v) (fun o => DD v → ∀ y, o = some y → DD y) := by
  unfold optOf; split
  · exact snd_sp_pure _ (fun h => by cases h; assumption)
  · exact snd_sp_failWith _

macro "snd_go" : tactic => `(tactic| repeat' first
  | exact snd_sp_failWith _
  | exact snd_sp_refuse _ _
  | exact snd_sp_throw _
  | exact snd_sp_natOf _
  | exact snd_sp_intOf _
  | exact snd_sp_boolOf _
  | exact snd_sp_strOf _
  | exact snd_sp_charOf _
  | exact snd_sp_uintOf _
  | exact snd_sp_listOf _
  | exact snd_sp_arrayOf _
  | exact snd_sp_seqOf _
  | exact snd_sp_optOf _
  | refine snd_sp_pure _ ?_
  | refine snd_sp_bind (snd_sp_natOf _) (fun _ _ => ?_)
  | refine snd_sp_bind (snd_sp_intOf _) (fun _ _ => ?_)
  | refine snd_sp_bind (snd_sp_boolOf _) (fun _ _ => ?_)
  | refine snd_sp_bind (snd_sp_strOf _) (fun _ _ => ?_)
  | refine snd_sp_bind (snd_sp_charOf _) (fun _ _ => ?_)
  | refine snd_sp_bind (snd_sp_uintOf _) (fun _ _ => ?_)
  | refine snd_sp_bind (snd_sp_listOf _) (fun _ _ => ?_)
  | refine snd_sp_bind (snd_sp_arrayOf _) (fun _ _ => ?_)
  | refine snd_sp_bind (snd_sp_seqOf _) (fun _ _ => ?_)
  | refine snd_sp_bind (snd_sp_optOf _) (fun _ _ => ?_)
  | split)

theorem snd_dd_list (l : List Val) : DD (.list l) ↔ ∀ y ∈ l, DD y :=
  ⟨fun h => by cases h; assumption, fun h => DD.list _ h⟩
theorem snd_dd_array (l : Array Val) : DD (.array l) ↔ ∀ y ∈ l.toList, DD y :=
  ⟨fun h => by cases h; assumption, fun h => DD.array _ h⟩
theorem snd_dd_opt (o : Option Val) : DD (.opt o) ↔ ∀ y, o = some y → DD y :=
  ⟨fun h => by cases h; assumption, fun h => DD.opt _ h⟩
theorem snd_dd_prod (a b : Val) : DD (.prod a b) ↔ DD a ∧ DD b :=
  ⟨fun h => by cases h; exact ⟨‹_›, ‹_›⟩, fun h => DD.prod _ _ h.1 h.2⟩
theorem snd_dd_seqVal (arr : Bool) (l : List Val) : DD (seqVal arr l) ↔ ∀ y ∈ l, DD y := by
  unfold seqVal; cases arr <;> simp [snd_dd_list, snd_dd_array]

macro "snd_fin" : tactic => `(tactic| (intro H; simp_all [snd_dd_list, snd_dd_array, snd_dd_opt,
  snd_dd_prod, snd_dd_seqVal, DD.nat, DD.bool]; done))

macro "snd_fin2" : tactic => `(tactic| (intro H; simp_all [snd_dd_list, snd_dd_array, snd_dd_opt,
  snd_dd_prod, snd_dd_seqVal, DD.nat, DD.bool, Array.toList_push, List.forall_mem_append]))

macro "snd_fin3" : tactic => `(tactic| first
  | (intro y hy; (try rcases hy with hy | hy) <;> (try subst hy) <;>
      solve_by_elim [List.mem_of_mem_take, List.mem_of_mem_drop, And.right, And.left])
  | (solve_by_elim [List.mem_of_getElem?])
  | (unfold Option.getD; split <;> simp_all))

/-- The value of an arm. -/
def snd_AP (ap : Val → List Val → EvalM Val) (op : Prim) : Prop :=
  ∀ xs, snd_SP (evalPrimArms ap op xs) (fun x => (∀ y ∈ xs, DD y) → DD x)

theorem snd_beq_mem (a : Prim) (ha : ∀ p, (a == p) = true → p = a) :
    ∀ L : List Prim, L.contains a = true → a ∈ L
  | [], h => by simp [List.contains, List.elem] at h
  | p :: L, h => by
    simp only [List.contains, List.elem] at h
    revert h
    cases hp : (a == p)
    · intro h; exact List.mem_cons_of_mem _ (snd_beq_mem a ha L h)
    · intro _; rw [ha p hp]; exact List.mem_cons_self

theorem snd_beq_uint (b : Nat) (o : String) (p : Prim) (h : (Prim.uint b o == p) = true) :
    p = .uint b o := by
  cases p <;> first | exact Bool.noConfusion h | skip
  rename_i b' o'
  have h' : (b == b' && o == o') = true := h
  simp only [Bool.and_eq_true, beq_iff_eq] at h'
  obtain ⟨rfl, rfl⟩ := h'
  rfl

theorem snd_beq_sint (b : Nat) (o : String) (p : Prim) (h : (Prim.sint b o == p) = true) :
    p = .sint b o := by
  cases p <;> first | exact Bool.noConfusion h | skip
  rename_i b' o'
  have h' : (b == b' && o == o') = true := h
  simp only [Bool.and_eq_true, beq_iff_eq] at h'
  obtain ⟨rfl, rfl⟩ := h'
  rfl

theorem snd_ap_nat_eq (ap : Val → List Val → EvalM Val) : snd_AP ap .nat_eq := by
  intro xs
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;>
    (try simp only [evalPrimArms.uintPrim]) <;> snd_go <;> (try (intro _; constructor; done)) <;> (try snd_fin) <;> (try snd_fin2) <;> snd_fin3

theorem snd_ap_nat_sub (ap : Val → List Val → EvalM Val) : snd_AP ap .nat_sub := by
  intro xs
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;>
    (try simp only [evalPrimArms.uintPrim]) <;> snd_go <;> (try (intro _; constructor; done)) <;> (try snd_fin) <;> (try snd_fin2) <;> snd_fin3

theorem snd_ap_nat_add (ap : Val → List Val → EvalM Val) : snd_AP ap .nat_add := by
  intro xs
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;>
    (try simp only [evalPrimArms.uintPrim]) <;> snd_go <;> (try (intro _; constructor; done)) <;> (try snd_fin) <;> (try snd_fin2) <;> snd_fin3

theorem snd_ap_nat_lt (ap : Val → List Val → EvalM Val) : snd_AP ap .nat_lt := by
  intro xs
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;>
    (try simp only [evalPrimArms.uintPrim]) <;> snd_go <;> (try (intro _; constructor; done)) <;> (try snd_fin) <;> (try snd_fin2) <;> snd_fin3

theorem snd_ap_nat_le (ap : Val → List Val → EvalM Val) : snd_AP ap .nat_le := by
  intro xs
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;>
    (try simp only [evalPrimArms.uintPrim]) <;> snd_go <;> (try (intro _; constructor; done)) <;> (try snd_fin) <;> (try snd_fin2) <;> snd_fin3

theorem snd_ap_nat_mod (ap : Val → List Val → EvalM Val) : snd_AP ap .nat_mod := by
  intro xs
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;>
    (try simp only [evalPrimArms.uintPrim]) <;> snd_go <;> (try (intro _; constructor; done)) <;> (try snd_fin) <;> (try snd_fin2) <;> snd_fin3

theorem snd_ap_nat_div (ap : Val → List Val → EvalM Val) : snd_AP ap .nat_div := by
  intro xs
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;>
    (try simp only [evalPrimArms.uintPrim]) <;> snd_go <;> (try (intro _; constructor; done)) <;> (try snd_fin) <;> (try snd_fin2) <;> snd_fin3

theorem snd_ap_nat_mul (ap : Val → List Val → EvalM Val) : snd_AP ap .nat_mul := by
  intro xs
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;>
    (try simp only [evalPrimArms.uintPrim]) <;> snd_go <;> (try (intro _; constructor; done)) <;> (try snd_fin) <;> (try snd_fin2) <;> snd_fin3

theorem snd_ap_list_cons (ap : Val → List Val → EvalM Val) : snd_AP ap .list_cons := by
  intro xs
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;>
    (try simp only [evalPrimArms.uintPrim]) <;> snd_go <;> (try (intro _; constructor; done)) <;> (try snd_fin) <;> (try snd_fin2) <;> snd_fin3

theorem snd_ap_list_nil (ap : Val → List Val → EvalM Val) : snd_AP ap .list_nil := by
  intro xs
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;>
    (try simp only [evalPrimArms.uintPrim]) <;> snd_go <;> (try (intro _; constructor; done)) <;> (try snd_fin) <;> (try snd_fin2) <;> snd_fin3

theorem snd_ap_list_append (ap : Val → List Val → EvalM Val) : snd_AP ap .list_append := by
  intro xs
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;>
    (try simp only [evalPrimArms.uintPrim]) <;> snd_go <;> (try (intro _; constructor; done)) <;> (try snd_fin) <;> (try snd_fin2) <;> snd_fin3

theorem snd_ap_list_take (ap : Val → List Val → EvalM Val) : snd_AP ap .list_take := by
  intro xs
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;>
    (try simp only [evalPrimArms.uintPrim]) <;> snd_go <;> (try (intro _; constructor; done)) <;> (try snd_fin) <;> (try snd_fin2) <;> snd_fin3

theorem snd_ap_list_dropn (ap : Val → List Val → EvalM Val) : snd_AP ap .list_dropn := by
  intro xs
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;>
    (try simp only [evalPrimArms.uintPrim]) <;> snd_go <;> (try (intro _; constructor; done)) <;> (try snd_fin) <;> (try snd_fin2) <;> snd_fin3

theorem snd_ap_list_length (ap : Val → List Val → EvalM Val) : snd_AP ap .list_length := by
  intro xs
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;>
    (try simp only [evalPrimArms.uintPrim]) <;> snd_go <;> (try (intro _; constructor; done)) <;> (try snd_fin) <;> (try snd_fin2) <;> snd_fin3

theorem snd_ap_char_of_nat (ap : Val → List Val → EvalM Val) : snd_AP ap .char_of_nat := by
  intro xs
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;>
    (try simp only [evalPrimArms.uintPrim]) <;> snd_go <;> (try (intro _; constructor; done)) <;> (try snd_fin) <;> (try snd_fin2) <;> snd_fin3

theorem snd_ap_nat_repr (ap : Val → List Val → EvalM Val) : snd_AP ap .nat_repr := by
  intro xs
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;>
    (try simp only [evalPrimArms.uintPrim]) <;> snd_go <;> (try (intro _; constructor; done)) <;> (try snd_fin) <;> (try snd_fin2) <;> snd_fin3

theorem snd_ap_string_append (ap : Val → List Val → EvalM Val) : snd_AP ap .string_append := by
  intro xs
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;>
    (try simp only [evalPrimArms.uintPrim]) <;> snd_go <;> (try (intro _; constructor; done)) <;> (try snd_fin) <;> (try snd_fin2) <;> snd_fin3

theorem snd_ap_option_none (ap : Val → List Val → EvalM Val) : snd_AP ap .option_none := by
  intro xs
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;>
    (try simp only [evalPrimArms.uintPrim]) <;> snd_go <;> (try (intro _; constructor; done)) <;> (try snd_fin) <;> (try snd_fin2) <;> snd_fin3

theorem snd_ap_option_some (ap : Val → List Val → EvalM Val) : snd_AP ap .option_some := by
  intro xs
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;>
    (try simp only [evalPrimArms.uintPrim]) <;> snd_go <;> (try (intro _; constructor; done)) <;> (try snd_fin) <;> (try snd_fin2) <;> snd_fin3

theorem snd_ap_prod_fst (ap : Val → List Val → EvalM Val) : snd_AP ap .prod_fst := by
  intro xs
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;>
    (try simp only [evalPrimArms.uintPrim]) <;> snd_go <;> (try (intro _; constructor; done)) <;> (try snd_fin) <;> (try snd_fin2) <;> snd_fin3

theorem snd_ap_prod_snd (ap : Val → List Val → EvalM Val) : snd_AP ap .prod_snd := by
  intro xs
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;>
    (try simp only [evalPrimArms.uintPrim]) <;> snd_go <;> (try (intro _; constructor; done)) <;> (try snd_fin) <;> (try snd_fin2) <;> snd_fin3

theorem snd_ap_prod_mk (ap : Val → List Val → EvalM Val) : snd_AP ap .prod_mk := by
  intro xs
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;>
    (try simp only [evalPrimArms.uintPrim]) <;> snd_go <;> (try (intro _; constructor; done)) <;> (try snd_fin) <;> (try snd_fin2) <;> snd_fin3

theorem snd_ap_array_push (ap : Val → List Val → EvalM Val) : snd_AP ap .array_push := by
  intro xs
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;>
    (try simp only [evalPrimArms.uintPrim]) <;> snd_go <;> (try (intro _; constructor; done)) <;> (try snd_fin) <;> (try snd_fin2) <;> snd_fin3

theorem snd_ap_uint64_mul (ap : Val → List Val → EvalM Val) : snd_AP ap (.uint 64 "mul") := by
  intro xs
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;>
    (try simp only [evalPrimArms.uintPrim]) <;> snd_go <;> (try (intro _; constructor; done)) <;> (try snd_fin) <;> (try snd_fin2) <;> snd_fin3

theorem snd_ap_int_of_nat (ap : Val → List Val → EvalM Val) : snd_AP ap .int_of_nat := by
  intro xs
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;>
    (try simp only [evalPrimArms.uintPrim]) <;> snd_go <;> (try (intro _; constructor; done)) <;> (try snd_fin) <;> (try snd_fin2) <;> snd_fin3

theorem snd_ap_int_add (ap : Val → List Val → EvalM Val) : snd_AP ap .int_add := by
  intro xs
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;>
    (try simp only [evalPrimArms.uintPrim]) <;> snd_go <;> (try (intro _; constructor; done)) <;> (try snd_fin) <;> (try snd_fin2) <;> snd_fin3

theorem snd_ap_bool_not (ap : Val → List Val → EvalM Val) : snd_AP ap .bool_not := by
  intro xs
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;>
    (try simp only [evalPrimArms.uintPrim]) <;> snd_go <;> (try (intro _; constructor; done)) <;> (try snd_fin) <;> (try snd_fin2) <;> snd_fin3

theorem snd_ap_stack_new (ap : Val → List Val → EvalM Val) : snd_AP ap .stack_new := by
  intro xs
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;>
    (try simp only [evalPrimArms.uintPrim]) <;> snd_go <;> (try (intro _; constructor; done)) <;> (try snd_fin) <;> (try snd_fin2) <;> snd_fin3

theorem snd_ap_stack_push (ap : Val → List Val → EvalM Val) : snd_AP ap .stack_push := by
  intro xs
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;>
    (try simp only [evalPrimArms.uintPrim]) <;> snd_go <;> (try (intro _; constructor; done)) <;> (try snd_fin) <;> (try snd_fin2) <;> snd_fin3

theorem snd_ap_stack_top (ap : Val → List Val → EvalM Val) : snd_AP ap .stack_top := by
  intro xs
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;>
    (try simp only [evalPrimArms.uintPrim]) <;> snd_go <;> (try (intro _; constructor; done)) <;> (try snd_fin) <;> (try snd_fin2) <;> snd_fin3

theorem snd_ap_stack_pop (ap : Val → List Val → EvalM Val) : snd_AP ap .stack_pop := by
  intro xs
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;>
    (try simp only [evalPrimArms.uintPrim]) <;> snd_go <;> (try (intro _; constructor; done)) <;> (try snd_fin) <;> (try snd_fin2) <;> snd_fin3

theorem snd_ap_index_zero (ap : Val → List Val → EvalM Val) : snd_AP ap .index_zero := by
  intro xs
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;>
    (try simp only [evalPrimArms.uintPrim]) <;> snd_go <;> (try (intro _; constructor; done)) <;> (try snd_fin) <;> (try snd_fin2) <;> snd_fin3

theorem snd_ap_index_add (ap : Val → List Val → EvalM Val) : snd_AP ap .index_add := by
  intro xs
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;>
    (try simp only [evalPrimArms.uintPrim]) <;> snd_go <;> (try (intro _; constructor; done)) <;> (try snd_fin) <;> (try snd_fin2) <;> snd_fin3

theorem snd_ap_list_at (ap : Val → List Val → EvalM Val) : snd_AP ap .list_at := by
  intro xs
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;>
    (try simp only [evalPrimArms.uintPrim]) <;> snd_go <;> (try (intro _; constructor; done)) <;> (try snd_fin) <;> (try snd_fin2) <;> snd_fin3

theorem snd_ap_list_done (ap : Val → List Val → EvalM Val) : snd_AP ap .list_done := by
  intro xs
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;>
    (try simp only [evalPrimArms.uintPrim]) <;> snd_go <;> (try (intro _; constructor; done)) <;> (try snd_fin) <;> (try snd_fin2) <;> snd_fin3

theorem snd_ap_list_drop (ap : Val → List Val → EvalM Val) : snd_AP ap .list_drop := by
  intro xs
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;>
    (try simp only [evalPrimArms.uintPrim]) <;> snd_go <;> (try (intro _; constructor; done)) <;> (try snd_fin) <;> (try snd_fin2) <;> snd_fin3

theorem snd_ap_string_get (ap : Val → List Val → EvalM Val) : snd_AP ap .string_get := by
  intro xs
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;>
    (try simp only [evalPrimArms.uintPrim]) <;> snd_go <;> (try (intro _; constructor; done)) <;> (try snd_fin) <;> (try snd_fin2) <;> snd_fin3

theorem snd_ap_string_utf8_size (ap : Val → List Val → EvalM Val) : snd_AP ap .string_utf8_size := by
  intro xs
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;>
    (try simp only [evalPrimArms.uintPrim]) <;> snd_go <;> (try (intro _; constructor; done)) <;> (try snd_fin) <;> (try snd_fin2) <;> snd_fin3

theorem snd_ap_char_eq (ap : Val → List Val → EvalM Val) : snd_AP ap .char_eq := by
  intro xs
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;>
    (try simp only [evalPrimArms.uintPrim]) <;> snd_go <;> (try (intro _; constructor; done)) <;> (try snd_fin) <;> (try snd_fin2) <;> snd_fin3

theorem snd_ap_option_get_d (ap : Val → List Val → EvalM Val) : snd_AP ap .option_get_d := by
  intro xs
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;>
    (try simp only [evalPrimArms.uintPrim]) <;> snd_go <;> (try (intro _; constructor; done)) <;> (try snd_fin) <;> (try snd_fin2) <;> snd_fin3

theorem snd_ap_string_extract (ap : Val → List Val → EvalM Val) : snd_AP ap .string_extract := by
  intro xs
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;>
    (try simp only [evalPrimArms.uintPrim]) <;> snd_go <;> (try (intro _; constructor; done)) <;> (try snd_fin) <;> (try snd_fin2) <;> snd_fin3

theorem snd_eq_nat_eq (ap ap' : Val → List Val → EvalM Val) (xs : List Val) :
    evalPrimArms ap .nat_eq xs = evalPrimArms ap' .nat_eq xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;> rfl

theorem snd_eq_nat_sub (ap ap' : Val → List Val → EvalM Val) (xs : List Val) :
    evalPrimArms ap .nat_sub xs = evalPrimArms ap' .nat_sub xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;> rfl

theorem snd_eq_nat_add (ap ap' : Val → List Val → EvalM Val) (xs : List Val) :
    evalPrimArms ap .nat_add xs = evalPrimArms ap' .nat_add xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;> rfl

theorem snd_eq_nat_lt (ap ap' : Val → List Val → EvalM Val) (xs : List Val) :
    evalPrimArms ap .nat_lt xs = evalPrimArms ap' .nat_lt xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;> rfl

theorem snd_eq_nat_le (ap ap' : Val → List Val → EvalM Val) (xs : List Val) :
    evalPrimArms ap .nat_le xs = evalPrimArms ap' .nat_le xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;> rfl

theorem snd_eq_nat_mod (ap ap' : Val → List Val → EvalM Val) (xs : List Val) :
    evalPrimArms ap .nat_mod xs = evalPrimArms ap' .nat_mod xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;> rfl

theorem snd_eq_nat_div (ap ap' : Val → List Val → EvalM Val) (xs : List Val) :
    evalPrimArms ap .nat_div xs = evalPrimArms ap' .nat_div xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;> rfl

theorem snd_eq_nat_mul (ap ap' : Val → List Val → EvalM Val) (xs : List Val) :
    evalPrimArms ap .nat_mul xs = evalPrimArms ap' .nat_mul xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;> rfl

theorem snd_eq_list_cons (ap ap' : Val → List Val → EvalM Val) (xs : List Val) :
    evalPrimArms ap .list_cons xs = evalPrimArms ap' .list_cons xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;> rfl

theorem snd_eq_list_nil (ap ap' : Val → List Val → EvalM Val) (xs : List Val) :
    evalPrimArms ap .list_nil xs = evalPrimArms ap' .list_nil xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;> rfl

theorem snd_eq_list_append (ap ap' : Val → List Val → EvalM Val) (xs : List Val) :
    evalPrimArms ap .list_append xs = evalPrimArms ap' .list_append xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;> rfl

theorem snd_eq_list_take (ap ap' : Val → List Val → EvalM Val) (xs : List Val) :
    evalPrimArms ap .list_take xs = evalPrimArms ap' .list_take xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;> rfl

theorem snd_eq_list_dropn (ap ap' : Val → List Val → EvalM Val) (xs : List Val) :
    evalPrimArms ap .list_dropn xs = evalPrimArms ap' .list_dropn xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;> rfl

theorem snd_eq_list_length (ap ap' : Val → List Val → EvalM Val) (xs : List Val) :
    evalPrimArms ap .list_length xs = evalPrimArms ap' .list_length xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;> rfl

theorem snd_eq_char_of_nat (ap ap' : Val → List Val → EvalM Val) (xs : List Val) :
    evalPrimArms ap .char_of_nat xs = evalPrimArms ap' .char_of_nat xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;> rfl

theorem snd_eq_nat_repr (ap ap' : Val → List Val → EvalM Val) (xs : List Val) :
    evalPrimArms ap .nat_repr xs = evalPrimArms ap' .nat_repr xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;> rfl

theorem snd_eq_string_append (ap ap' : Val → List Val → EvalM Val) (xs : List Val) :
    evalPrimArms ap .string_append xs = evalPrimArms ap' .string_append xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;> rfl

theorem snd_eq_option_none (ap ap' : Val → List Val → EvalM Val) (xs : List Val) :
    evalPrimArms ap .option_none xs = evalPrimArms ap' .option_none xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;> rfl

theorem snd_eq_option_some (ap ap' : Val → List Val → EvalM Val) (xs : List Val) :
    evalPrimArms ap .option_some xs = evalPrimArms ap' .option_some xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;> rfl

theorem snd_eq_prod_fst (ap ap' : Val → List Val → EvalM Val) (xs : List Val) :
    evalPrimArms ap .prod_fst xs = evalPrimArms ap' .prod_fst xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;> rfl

theorem snd_eq_prod_snd (ap ap' : Val → List Val → EvalM Val) (xs : List Val) :
    evalPrimArms ap .prod_snd xs = evalPrimArms ap' .prod_snd xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;> rfl

theorem snd_eq_prod_mk (ap ap' : Val → List Val → EvalM Val) (xs : List Val) :
    evalPrimArms ap .prod_mk xs = evalPrimArms ap' .prod_mk xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;> rfl

theorem snd_eq_array_push (ap ap' : Val → List Val → EvalM Val) (xs : List Val) :
    evalPrimArms ap .array_push xs = evalPrimArms ap' .array_push xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;> rfl

theorem snd_eq_uint64_mul (ap ap' : Val → List Val → EvalM Val) (xs : List Val) :
    evalPrimArms ap (.uint 64 "mul") xs = evalPrimArms ap' (.uint 64 "mul") xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;> rfl

theorem snd_eq_int_of_nat (ap ap' : Val → List Val → EvalM Val) (xs : List Val) :
    evalPrimArms ap .int_of_nat xs = evalPrimArms ap' .int_of_nat xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;> rfl

theorem snd_eq_int_add (ap ap' : Val → List Val → EvalM Val) (xs : List Val) :
    evalPrimArms ap .int_add xs = evalPrimArms ap' .int_add xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;> rfl

theorem snd_eq_bool_not (ap ap' : Val → List Val → EvalM Val) (xs : List Val) :
    evalPrimArms ap .bool_not xs = evalPrimArms ap' .bool_not xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;> rfl

theorem snd_eq_stack_new (ap ap' : Val → List Val → EvalM Val) (xs : List Val) :
    evalPrimArms ap .stack_new xs = evalPrimArms ap' .stack_new xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;> rfl

theorem snd_eq_stack_push (ap ap' : Val → List Val → EvalM Val) (xs : List Val) :
    evalPrimArms ap .stack_push xs = evalPrimArms ap' .stack_push xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;> rfl

theorem snd_eq_stack_top (ap ap' : Val → List Val → EvalM Val) (xs : List Val) :
    evalPrimArms ap .stack_top xs = evalPrimArms ap' .stack_top xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;> rfl

theorem snd_eq_stack_pop (ap ap' : Val → List Val → EvalM Val) (xs : List Val) :
    evalPrimArms ap .stack_pop xs = evalPrimArms ap' .stack_pop xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;> rfl

theorem snd_eq_index_zero (ap ap' : Val → List Val → EvalM Val) (xs : List Val) :
    evalPrimArms ap .index_zero xs = evalPrimArms ap' .index_zero xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;> rfl

theorem snd_eq_index_add (ap ap' : Val → List Val → EvalM Val) (xs : List Val) :
    evalPrimArms ap .index_add xs = evalPrimArms ap' .index_add xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;> rfl

theorem snd_eq_list_at (ap ap' : Val → List Val → EvalM Val) (xs : List Val) :
    evalPrimArms ap .list_at xs = evalPrimArms ap' .list_at xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;> rfl

theorem snd_eq_list_done (ap ap' : Val → List Val → EvalM Val) (xs : List Val) :
    evalPrimArms ap .list_done xs = evalPrimArms ap' .list_done xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;> rfl

theorem snd_eq_list_drop (ap ap' : Val → List Val → EvalM Val) (xs : List Val) :
    evalPrimArms ap .list_drop xs = evalPrimArms ap' .list_drop xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;> rfl

theorem snd_eq_string_get (ap ap' : Val → List Val → EvalM Val) (xs : List Val) :
    evalPrimArms ap .string_get xs = evalPrimArms ap' .string_get xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;> rfl

theorem snd_eq_string_utf8_size (ap ap' : Val → List Val → EvalM Val) (xs : List Val) :
    evalPrimArms ap .string_utf8_size xs = evalPrimArms ap' .string_utf8_size xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;> rfl

theorem snd_eq_char_eq (ap ap' : Val → List Val → EvalM Val) (xs : List Val) :
    evalPrimArms ap .char_eq xs = evalPrimArms ap' .char_eq xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;> rfl

theorem snd_eq_option_get_d (ap ap' : Val → List Val → EvalM Val) (xs : List Val) :
    evalPrimArms ap .option_get_d xs = evalPrimArms ap' .option_get_d xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;> rfl

theorem snd_eq_string_extract (ap ap' : Val → List Val → EvalM Val) (xs : List Val) :
    evalPrimArms ap .string_extract xs = evalPrimArms ap' .string_extract xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> (unfold evalPrimArms; dsimp only) <;> rfl

/-- The arms of a primitive of `pureW`: state-free, and the same whatever the closure callback. -/
theorem snd_arms (ap : Val → List Val → EvalM Val) (op : Prim) (h : pureW op = true) :
    snd_AP ap op ∧ ∀ (ap' : Val → List Val → EvalM Val) (xs : List Val),
      evalPrimArms ap op xs = evalPrimArms ap' op xs := by
  cases op
  all_goals first | (exfalso; revert h; decide; done) | skip
  case float p | tmap p => cases p <;> (exfalso; revert h; decide)
  case sint b o => exfalso; have := snd_beq_mem _ (snd_beq_sint b o) _ h; simp at this
  case uint b o =>
    have := snd_beq_mem _ (snd_beq_uint b o) _ h
    simp at this
    obtain ⟨rfl, rfl⟩ := this
    exact ⟨snd_ap_uint64_mul ap, snd_eq_uint64_mul ap⟩
  case nat_eq => exact ⟨snd_ap_nat_eq ap, snd_eq_nat_eq ap⟩
  case nat_sub => exact ⟨snd_ap_nat_sub ap, snd_eq_nat_sub ap⟩
  case nat_add => exact ⟨snd_ap_nat_add ap, snd_eq_nat_add ap⟩
  case nat_lt => exact ⟨snd_ap_nat_lt ap, snd_eq_nat_lt ap⟩
  case nat_le => exact ⟨snd_ap_nat_le ap, snd_eq_nat_le ap⟩
  case nat_mod => exact ⟨snd_ap_nat_mod ap, snd_eq_nat_mod ap⟩
  case nat_div => exact ⟨snd_ap_nat_div ap, snd_eq_nat_div ap⟩
  case nat_mul => exact ⟨snd_ap_nat_mul ap, snd_eq_nat_mul ap⟩
  case list_cons => exact ⟨snd_ap_list_cons ap, snd_eq_list_cons ap⟩
  case list_nil => exact ⟨snd_ap_list_nil ap, snd_eq_list_nil ap⟩
  case list_append => exact ⟨snd_ap_list_append ap, snd_eq_list_append ap⟩
  case list_take => exact ⟨snd_ap_list_take ap, snd_eq_list_take ap⟩
  case list_dropn => exact ⟨snd_ap_list_dropn ap, snd_eq_list_dropn ap⟩
  case list_length => exact ⟨snd_ap_list_length ap, snd_eq_list_length ap⟩
  case char_of_nat => exact ⟨snd_ap_char_of_nat ap, snd_eq_char_of_nat ap⟩
  case nat_repr => exact ⟨snd_ap_nat_repr ap, snd_eq_nat_repr ap⟩
  case string_append => exact ⟨snd_ap_string_append ap, snd_eq_string_append ap⟩
  case option_none => exact ⟨snd_ap_option_none ap, snd_eq_option_none ap⟩
  case option_some => exact ⟨snd_ap_option_some ap, snd_eq_option_some ap⟩
  case prod_fst => exact ⟨snd_ap_prod_fst ap, snd_eq_prod_fst ap⟩
  case prod_snd => exact ⟨snd_ap_prod_snd ap, snd_eq_prod_snd ap⟩
  case prod_mk => exact ⟨snd_ap_prod_mk ap, snd_eq_prod_mk ap⟩
  case array_push => exact ⟨snd_ap_array_push ap, snd_eq_array_push ap⟩
  case int_of_nat => exact ⟨snd_ap_int_of_nat ap, snd_eq_int_of_nat ap⟩
  case int_add => exact ⟨snd_ap_int_add ap, snd_eq_int_add ap⟩
  case bool_not => exact ⟨snd_ap_bool_not ap, snd_eq_bool_not ap⟩
  case stack_new => exact ⟨snd_ap_stack_new ap, snd_eq_stack_new ap⟩
  case stack_push => exact ⟨snd_ap_stack_push ap, snd_eq_stack_push ap⟩
  case stack_top => exact ⟨snd_ap_stack_top ap, snd_eq_stack_top ap⟩
  case stack_pop => exact ⟨snd_ap_stack_pop ap, snd_eq_stack_pop ap⟩
  case index_zero => exact ⟨snd_ap_index_zero ap, snd_eq_index_zero ap⟩
  case index_add => exact ⟨snd_ap_index_add ap, snd_eq_index_add ap⟩
  case list_at => exact ⟨snd_ap_list_at ap, snd_eq_list_at ap⟩
  case list_done => exact ⟨snd_ap_list_done ap, snd_eq_list_done ap⟩
  case list_drop => exact ⟨snd_ap_list_drop ap, snd_eq_list_drop ap⟩
  case string_get => exact ⟨snd_ap_string_get ap, snd_eq_string_get ap⟩
  case string_utf8_size => exact ⟨snd_ap_string_utf8_size ap, snd_eq_string_utf8_size ap⟩
  case char_eq => exact ⟨snd_ap_char_eq ap, snd_eq_char_eq ap⟩
  case option_get_d => exact ⟨snd_ap_option_get_d ap, snd_eq_option_get_d ap⟩
  case string_extract => exact ⟨snd_ap_string_extract ap, snd_eq_string_extract ap⟩

theorem snd_probe_not_ok (ap : Val → List Val → EvalM Val) (op : Prim) (xs : List Val) (e : Fault)
    (q : Program) (s : EvalState) (r : Val × EvalState) : runM (probeLoop ap op xs e) q s ≠ .ok r := by
  intro h
  unfold probeLoop at h
  split at h
  · rw [runM_throw] at h; cases h
  · obtain ⟨found, s2, _, h2⟩ := runM_bind_inv _ _ q s _ _ h
    dsimp only at h2
    split at h2
    · split at h2
      · rw [runM_throw] at h2; cases h2
      · unfold failWith at h2; rw [runM_throw] at h2; cases h2
    · rw [runM_throw] at h2; cases h2

theorem pureW_pure : ∀ op, pureW op = true → PrimPure op := by
  intro op hop ap xs q s x s1 h
  rw [evalPrim_eq] at h
  obtain ⟨hsp, heq⟩ := snd_arms ap op hop
  cases hx : runM (evalPrimArms ap op xs) q s with
  | error e =>
    rw [runM_try_error _ _ q s e hx] at h
    exact absurd h (snd_probe_not_ok ap op xs e q s _)
  | ok r =>
    rw [runM_try_ok _ _ q s r hx] at h
    cases h
    obtain ⟨rfl, hdd, hall⟩ := hsp xs q s x s1 hx
    refine ⟨rfl, fun ap' q' s' _ => ?_, hdd⟩
    rw [evalPrim_eq]
    exact runM_try_ok _ _ q' s' _ (by rw [← heq ap' xs]; exact hall q' s')

/-! ## Inversions for `ex_of_run` -/

theorem snd_throw_not_ok {α : Type} (e : Fault) (q : Program) (s : EvalState) (r : α × EvalState)
    (h : runM (throw e : EvalM α) q s = .ok r) : False := by
  rw [runM_throw] at h; cases h

theorem snd_pure_inv {α : Type} (a b : α) (q : Program) (s s1 : EvalState)
    (h : runM (pure a : EvalM α) q s = .ok (b, s1)) : a = b ∧ s1 = s := by
  rw [runM_pure] at h; cases h; exact ⟨rfl, rfl⟩

theorem snd_boolOf_inv (v : Val) (b : Bool) (q : Program) (s s1 : EvalState)
    (h : runM (boolOf v) q s = .ok (b, s1)) : v = .bool b ∧ s1 = s := by
  unfold boolOf at h
  split at h
  · obtain ⟨rfl, rfl⟩ := snd_pure_inv _ _ _ _ _ h; exact ⟨rfl, rfl⟩
  · exact (snd_throw_not_ok _ _ _ _ h).elim

theorem snd_lookupVar_inv (E : Env) (n : String) (v : Val) (q : Program) (s s1 : EvalState)
    (h : runM (lookupVar E n) q s = .ok (v, s1)) : E.lookup n = some v ∧ v ≠ .undef ∧ s1 = s := by
  unfold lookupVar at h
  split at h
  · exact (snd_throw_not_ok _ _ _ _ h).elim
  · obtain ⟨rfl, rfl⟩ := snd_pure_inv _ _ _ _ _ h
    exact ⟨‹_›, ‹_›, rfl⟩
  · exact (snd_throw_not_ok _ _ _ _ h).elim

theorem snd_fieldOf_inv (v : Val) (f : String) (w : Val) (q : Program) (s s1 : EvalState)
    (h : runM (fieldOf v f) q s = .ok (w, s1)) : fieldOf v f = pure w ∧ s1 = s := by
  unfold fieldOf at h ⊢
  split at h <;> (try split at h) <;> first
    | (obtain ⟨rfl, rfl⟩ := snd_pure_inv _ _ _ _ _ h; exact ⟨rfl, rfl⟩)
    | exact (snd_throw_not_ok _ _ _ _ h).elim

theorem snd_ctorOf_inv (v : Val) (r : String × List (String × Val)) (q : Program) (s s1 : EvalState)
    (h : runM (ctorOf v) q s = .ok (r, s1)) : ctorOf v = pure r ∧ s1 = s := by
  unfold ctorOf at h ⊢
  split at h <;> first
    | (obtain ⟨rfl, rfl⟩ := snd_pure_inv _ _ _ _ _ h; exact ⟨rfl, rfl⟩)
    | exact (snd_throw_not_ok _ _ _ _ h).elim

theorem snd_beq_and (p : Prim) (h : (p == Prim.bool_and) = true) : p = .bool_and := by
  cases p <;> first | exact Bool.noConfusion h | rfl

theorem snd_beq_or (p : Prim) (h : (p == Prim.bool_or) = true) : p = .bool_or := by
  cases p <;> first | exact Bool.noConfusion h | rfl

/-! ## Expressions -/

/-- `ex_of_run` for expressions at depth `d`. -/
def snd_PE (W : Prim → Bool) (d : Nat) : Prop :=
  ∀ (E : Env) (x : Expr) (q : Program) (s : EvalState) (v : Val) (s1 : EvalState),
    cleanE W x = true → runM (evalExprD d E x) q s = .ok (v, s1) →
    s1 = s ∧ Ex q.layouts (.e E x) (.v v)

theorem snd_PL_of (W : Prim → Bool) (d : Nat) (hE : snd_PE W d) :
    ∀ (E : Env) (xs : List Expr) (q : Program) (s : EvalState) (vs : List Val) (s1 : EvalState),
      cleanEs W xs = true → runM (xs.mapM (evalExprD d E)) q s = .ok (vs, s1) →
      s1 = s ∧ Ex q.layouts (.l E xs) (.vs vs) := by
  intro E xs
  induction xs with
  | nil =>
    intro q s vs s1 _ h
    rw [List.mapM_nil] at h
    obtain ⟨rfl, rfl⟩ := snd_pure_inv _ _ _ _ _ h
    exact ⟨rfl, Ex.lnil⟩
  | cons a as ih =>
    intro q s vs s1 hc h
    simp only [cleanEs, Bool.and_eq_true] at hc
    obtain ⟨b, bs, s2, h1, h2, rfl⟩ := runM_mapM_cons_inv _ _ _ q s vs s1 h
    obtain ⟨rfl, ha⟩ := hE E a q s b s2 hc.1 h1
    obtain ⟨rfl, has⟩ := ih q s2 bs s1 hc.2 h2
    exact ⟨rfl, Ex.lcons ha has⟩

theorem snd_PF_of (W : Prim → Bool) (d : Nat) (hE : snd_PE W d) :
    ∀ (E : Env) (xs : List (String × Expr)) (q : Program) (s : EvalState) (vs : List (String × Val))
      (s1 : EvalState), cleanFs W xs = true →
      runM (xs.mapM fun (n, e) => do pure (n, ← evalExprD d E e)) q s = .ok (vs, s1) →
      s1 = s ∧ Ex q.layouts (.f E xs) (.fs vs) := by
  intro E xs
  induction xs with
  | nil =>
    intro q s vs s1 _ h
    rw [List.mapM_nil] at h
    obtain ⟨rfl, rfl⟩ := snd_pure_inv _ _ _ _ _ h
    exact ⟨rfl, Ex.fnil⟩
  | cons a as ih =>
    intro q s vs s1 hc h
    obtain ⟨n, e⟩ := a
    simp only [cleanFs, Bool.and_eq_true] at hc
    obtain ⟨b, bs, s2, h1, h2, rfl⟩ := runM_mapM_cons_inv _ _ _ q s vs s1 h
    obtain ⟨x, s3, h3, h4⟩ := runM_bind_inv _ _ q s _ _ h1
    obtain ⟨rfl, ha⟩ := hE E e q s x s3 hc.1 h3
    obtain ⟨rfl, rfl⟩ := snd_pure_inv _ _ _ _ _ h4
    obtain ⟨rfl, has⟩ := ih q _ bs s1 hc.2 h2
    exact ⟨rfl, Ex.fcons ha has⟩

theorem snd_PE_zero (W : Prim → Bool) : snd_PE W 0 := by
  intro E x q s v s1 _ h
  exact (depthExhausted_not_ok q s v s1 (by unfold evalExprD at h; exact h)).elim

theorem snd_PE_succ (W : Prim → Bool) (hW : ∀ op, W op = true → PrimPure op) (d : Nat)
    (hE : snd_PE W d) : snd_PE W (d + 1) := by
  have hL := snd_PL_of W d hE
  have hF := snd_PF_of W d hE
  intro E x q s v s1 hc h
  cases x with
  | var n =>
    unfold evalExprD at h
    obtain ⟨h1, h2, rfl⟩ := snd_lookupVar_inv _ _ _ _ _ _ h
    exact ⟨rfl, Ex.var h1 h2⟩
  | lit l =>
    unfold evalExprD at h
    obtain ⟨rfl, rfl⟩ := snd_pure_inv _ _ _ _ _ h
    exact ⟨rfl, Ex.lit⟩
  | call f as => simp [cleanE] at hc
  | apply f as => simp [cleanE] at hc
  | lambda ps r b => simp [cleanE] at hc
  | field e f =>
    simp only [cleanE] at hc
    unfold evalExprD at h
    obtain ⟨w, s2, h1, h2⟩ := runM_bind_inv _ _ q s _ _ h
    obtain ⟨rfl, hx⟩ := hE E e q s w s2 hc h1
    obtain ⟨hf, rfl⟩ := snd_fieldOf_inv _ _ _ _ _ _ h2
    exact ⟨rfl, Ex.field hx hf⟩
  | construct ty c as =>
    simp only [cleanE] at hc
    unfold evalExprD at h
    obtain ⟨fs, s2, h1, h2⟩ := runM_bind_inv _ _ q s _ _ h
    obtain ⟨rfl, hx⟩ := hF E as q s fs s2 hc h1
    obtain ⟨rfl, rfl⟩ := snd_pure_inv _ _ _ _ _ h2
    exact ⟨rfl, Ex.construct hx⟩
  | prim op as =>
    simp only [cleanE, Bool.and_eq_true, Bool.or_eq_true] at hc
    obtain ⟨hop, hcs⟩ := hc
    by_cases hst : Strict op as
    · obtain ⟨d', xs, s2, hd, h1, h2⟩ := prim_inv (d + 1) E op as hst q s v s1 h
      cases hd
      obtain ⟨rfl, hxs⟩ := hL E as q s xs s2 hcs h1
      have hw : W op = true := by
        rcases hop with hop | ⟨hop, hlen⟩
        · exact hop
        · exfalso; apply hst
          refine ⟨?_, by simpa using hlen⟩
          cases hA : (op == Prim.bool_and)
          · cases hB : (op == Prim.bool_or)
            · simp [hA, hB] at hop
            · exact Or.inr (snd_beq_or _ hB)
          · exact Or.inl (snd_beq_and _ hA)
      obtain ⟨rfl, hv, hdd⟩ := hW op hw _ xs q _ v s1 h2
      exact ⟨rfl, Ex.prim hst hxs hv hdd⟩
    · unfold Strict at hst
      have ⟨hop', hlen⟩ := Classical.not_not.mp hst
      rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp at hlen
      simp only [cleanEs, Bool.and_eq_true] at hcs
      obtain ⟨ha, hb, -⟩ := hcs
      rcases hop' with rfl | rfl
      · unfold evalExprD at h
        obtain ⟨va, s2, h1, h2⟩ := runM_bind_inv _ _ q s _ _ h
        obtain ⟨ba, s3, h3, h4⟩ := runM_bind_inv _ _ q s2 _ _ h2
        obtain ⟨rfl, hea⟩ := hE E a q s va s2 ha h1
        obtain ⟨rfl, rfl⟩ := snd_boolOf_inv _ _ _ _ _ h3
        cases ba
        · simp only [Bool.false_eq_true, ite_false] at h4
          obtain ⟨rfl, rfl⟩ := snd_pure_inv _ _ _ _ _ h4
          exact ⟨rfl, Ex.and_f hea⟩
        · simp only [ite_true] at h4
          obtain ⟨vb, s4, h5, h6⟩ := runM_bind_inv _ _ q _ _ _ h4
          obtain ⟨bb, s5, h7, h8⟩ := runM_bind_inv _ _ q _ _ _ h6
          obtain ⟨rfl, rfl⟩ := snd_pure_inv _ _ _ _ _ h8
          obtain ⟨rfl, heb⟩ := hE E b q _ vb s4 hb h5
          obtain ⟨rfl, rfl⟩ := snd_boolOf_inv _ _ _ _ _ h7
          exact ⟨rfl, Ex.and_t hea heb⟩
      · unfold evalExprD at h
        obtain ⟨va, s2, h1, h2⟩ := runM_bind_inv _ _ q s _ _ h
        obtain ⟨ba, s3, h3, h4⟩ := runM_bind_inv _ _ q s2 _ _ h2
        obtain ⟨rfl, hea⟩ := hE E a q s va s2 ha h1
        obtain ⟨rfl, rfl⟩ := snd_boolOf_inv _ _ _ _ _ h3
        cases ba
        · simp only [Bool.false_eq_true, ite_false] at h4
          obtain ⟨vb, s4, h5, h6⟩ := runM_bind_inv _ _ q _ _ _ h4
          obtain ⟨bb, s5, h7, h8⟩ := runM_bind_inv _ _ q _ _ _ h6
          obtain ⟨rfl, rfl⟩ := snd_pure_inv _ _ _ _ _ h8
          obtain ⟨rfl, heb⟩ := hE E b q _ vb s4 hb h5
          obtain ⟨rfl, rfl⟩ := snd_boolOf_inv _ _ _ _ _ h7
          exact ⟨rfl, Ex.or_f hea heb⟩
        · simp only [ite_true] at h4
          obtain ⟨rfl, rfl⟩ := snd_pure_inv _ _ _ _ _ h4
          exact ⟨rfl, Ex.or_t hea⟩

theorem snd_PE_all (W : Prim → Bool) (hW : ∀ op, W op = true → PrimPure op) : ∀ d, snd_PE W d
  | 0 => snd_PE_zero W
  | d + 1 => snd_PE_succ W hW d (snd_PE_all W hW d)

/-! ## Statements, blocks, loops -/

theorem snd_assignVar_inv (env : Env) (n : String) (v : Val) (q : Program) (s : EvalState)
    (E' : Env) (s1 : EvalState) (h : runM (assignVar env n v) q s = .ok (E', s1)) :
    n ∈ env.map (·.1) ∧ E' = assignVar.go n v env ∧ s1 = s := by
  by_cases hn : n ∈ env.map (·.1)
  · rw [runM_assignVar env n v q s hn] at h
    cases h
    exact ⟨hn, rfl, rfl⟩
  · exfalso
    have hany : env.any (·.1 == n) = false := by
      simp only [List.any_eq_false, beq_iff_eq]
      intro b hb heq
      exact hn (List.mem_map.mpr ⟨b, hb, heq⟩)
    unfold assignVar at h
    simp only [hany, Bool.not_false, ite_true] at h
    obtain ⟨u, s2, h1, _⟩ := runM_bind_inv _ _ q s _ _ h
    exact snd_throw_not_ok _ _ _ _ h1

theorem snd_foldlM_assign_inv (q : Program) :
    ∀ (vs : List (String × Val)) (env : Env) (s : EvalState) (E' : Env) (s1 : EvalState),
    runM (vs.foldlM (fun env (n, v) => assignVar env n v) env) q s = .ok (E', s1) →
    s1 = s ∧ E' = assignAll env vs ∧ ∀ nv ∈ vs, nv.1 ∈ env.map (·.1) := by
  intro vs
  induction vs with
  | nil =>
    intro env s E' s1 h
    rw [List.foldlM_nil] at h
    obtain ⟨rfl, rfl⟩ := snd_pure_inv _ _ _ _ _ h
    exact ⟨rfl, rfl, by simp⟩
  | cons nv rest ih =>
    intro env s E' s1 h
    rw [List.foldlM_cons] at h
    obtain ⟨e1, s2, h1, h2⟩ := runM_bind_inv _ _ q s _ _ h
    obtain ⟨n, v⟩ := nv
    obtain ⟨hn, rfl, rfl⟩ := snd_assignVar_inv env n v q s e1 s2 h1
    obtain ⟨rfl, rfl, hall⟩ := ih _ _ E' s1 h2
    refine ⟨rfl, rfl, ?_⟩
    intro nv' hnv'
    rcases List.mem_cons.mp hnv' with rfl | hnv'
    · exact hn
    · have := hall nv' hnv'
      rwa [assignGo_keys] at this

theorem snd_findArm_clean (W : Prim → Bool) (c c' : String) (binds : List (String × String))
    (body : List Stmt) : ∀ arms : List Arm, cleanArms W arms = true →
    findArm arms c = some (.mk c' binds body) → cleanB W body = true
  | [], _, h => by simp [findArm] at h
  | .mk c0 b0 body0 :: arms, hc, h => by
    simp only [cleanArms, Bool.and_eq_true] at hc
    unfold findArm at h
    rw [List.find?_cons] at h
    split at h
    · cases h; exact hc.1
    · exact snd_findArm_clean W c c' binds body arms hc.2 h

theorem snd_bindArms_inv (q : Program) (c : String) (fs : List (String × Val)) :
    ∀ (binds : List (String × String)) (env : Env) (s : EvalState) (E' : Env) (s1 : EvalState),
    runM (binds.foldlM (init := env) fun env (f, l) =>
      match fs.lookup f with
      | some v => pure ((l, v) :: env)
      | none => failWith s!"a match on {c} binds {f}, which it does not have") q s = .ok (E', s1) →
    bindArms fs binds env = some E' ∧ s1 = s := by
  intro binds
  induction binds with
  | nil =>
    intro env s E' s1 h
    rw [List.foldlM_nil] at h
    obtain ⟨rfl, rfl⟩ := snd_pure_inv _ _ _ _ _ h
    exact ⟨rfl, rfl⟩
  | cons b rest ih =>
    intro env s E' s1 h
    rw [List.foldlM_cons] at h
    obtain ⟨e1, s2, h1, h2⟩ := runM_bind_inv _ _ q s _ _ h
    obtain ⟨f, l⟩ := b
    dsimp only at h1
    unfold bindArms
    split at h1
    · rename_i v hv
      obtain ⟨rfl, rfl⟩ := snd_pure_inv _ _ _ _ _ h1
      rw [hv]
      exact ih _ _ E' s1 h2
    · exact (snd_throw_not_ok _ _ _ _ h1).elim

def snd_PS (W : Prim → Bool) (d : Nat) : Prop :=
  ∀ (E : Env) (st : Stmt) (q : Program) (s : EvalState) (fl : Flow) (s1 : EvalState),
    cleanS W st = true → runM (execStmtD d E st) q s = .ok (fl, s1) →
    (∃ t, s1 = { s with fuel := t }) ∧ Ex q.layouts (.s E st) (.fl fl)

def snd_PB (W : Prim → Bool) (d : Nat) : Prop :=
  ∀ (E : Env) (bl : List Stmt) (q : Program) (s : EvalState) (fl : Flow) (s1 : EvalState),
    cleanB W bl = true → runM (execBlockD d E bl) q s = .ok (fl, s1) →
    (∃ t, s1 = { s with fuel := t }) ∧ Ex q.layouts (.b E bl) (.fl fl)

def snd_PLp (W : Prim → Bool) (d : Nat) : Prop :=
  ∀ (E : Env) (body : List Stmt) (q : Program) (s : EvalState) (fl : Flow) (s1 : EvalState),
    cleanB W body = true → runM (runLoopD d E body) q s = .ok (fl, s1) →
    (∃ t, s1 = { s with fuel := t }) ∧ Ex q.layouts (.lp E body) (.fl fl)

def snd_PSc (W : Prim → Bool) (d : Nat) : Prop :=
  ∀ (outer inner : Env) (b : List Stmt) (q : Program) (s : EvalState) (fl' : Flow) (s1 : EvalState),
    cleanB W b = true → runM (scopedBlockD d outer inner b) q s = .ok (fl', s1) →
    ∃ fl, fl' = trimFlow outer fl ∧ (∃ t, s1 = { s with fuel := t }) ∧ Ex q.layouts (.b inner b) (.fl fl)

theorem snd_PSc_succ (W : Prim → Bool) (d : Nat) (hB : snd_PB W d) : snd_PSc W (d + 1) := by
  intro outer inner b q s fl' s1 hc h
  obtain ⟨d', fl, hd, h1, rfl⟩ := scoped_inv _ _ _ _ q s fl' s1 h
  cases hd
  obtain ⟨ht, hx⟩ := hB inner b q s fl s1 hc h1
  exact ⟨fl, rfl, ht, hx⟩

theorem snd_PB_succ (W : Prim → Bool) (d : Nat) (hS : snd_PS W d) (hB : snd_PB W d) :
    snd_PB W (d + 1) := by
  intro E bl q s fl s1 hc h
  cases bl with
  | nil =>
    rw [exec_nil] at h
    cases h
    exact ⟨⟨s.fuel, rfl⟩, Ex.bnil⟩
  | cons st rest =>
    simp only [cleanB, Bool.and_eq_true] at hc
    obtain ⟨d', hd, fl1, s2, h1, h2⟩ := execBlock_cons_inv _ _ _ _ q s fl s1 h
    cases hd
    obtain ⟨⟨t1, rfl⟩, hx1⟩ := hS E st q s fl1 s2 hc.1 h1
    rcases h2 with ⟨env', rfl, h3⟩ | ⟨hn, rfl, rfl⟩
    · obtain ⟨⟨t2, rfl⟩, hx2⟩ := hB env' rest q _ fl s1 hc.2 h3
      exact ⟨⟨t2, rfl⟩, Ex.bnext hx1 hx2⟩
    · exact ⟨⟨t1, rfl⟩, Ex.bstop hx1 hn⟩

theorem snd_PLp_succ (W : Prim → Bool) (d : Nat) (hSc : snd_PSc W d) (hL : snd_PLp W d) :
    snd_PLp W (d + 1) := by
  intro E body q s fl s1 hc h
  unfold runLoopD at h
  obtain ⟨u, s2, h1, h2⟩ := runM_bind_inv _ _ q s _ _ h
  obtain ⟨_, rfl⟩ := runM_tick_inv q s s2 u h1
  obtain ⟨fl', s3, h3, h4⟩ := runM_bind_inv _ _ q _ _ _ h2
  obtain ⟨fl0, hfl, ⟨t1, rfl⟩, hx⟩ := hSc E E body q _ fl' s3 hc h3
  cases fl' with
  | ret v =>
    obtain ⟨rfl, rfl⟩ := snd_pure_inv _ _ _ _ _ h4
    exact ⟨⟨t1, rfl⟩, Ex.lp_ret hx hfl.symm⟩
  | next e =>
    obtain ⟨⟨t2, rfl⟩, hx2⟩ := hL e body q _ fl s1 hc h4
    exact ⟨⟨t2, rfl⟩, Ex.lp_next hx (Or.inl hfl.symm) hx2⟩
  | cont e =>
    obtain ⟨⟨t2, rfl⟩, hx2⟩ := hL e body q _ fl s1 hc h4
    exact ⟨⟨t2, rfl⟩, Ex.lp_next hx (Or.inr hfl.symm) hx2⟩

theorem snd_PS_succ (W : Prim → Bool) (d : Nat) (hE : snd_PE W d)
    (hSc : snd_PSc W d) (hL : snd_PLp W d) : snd_PS W (d + 1) := by
  intro E st q s fl s1 hc h
  cases st with
  | let_ n ty e =>
    simp only [cleanS] at hc
    unfold execStmtD at h
    obtain ⟨u, s2, h1, h2⟩ := runM_bind_inv _ _ q s _ _ h
    obtain ⟨_, rfl⟩ := runM_tick_inv q s s2 u h1
    obtain ⟨x, s3, h3, h4⟩ := runM_bind_inv _ _ q _ _ _ h2
    obtain ⟨rfl, hx⟩ := hE E e q _ x s3 hc h3
    obtain ⟨rfl, rfl⟩ := snd_pure_inv _ _ _ _ _ h4
    exact ⟨⟨_, rfl⟩, Ex.let_ hx⟩
  | var_ n ty e =>
    simp only [cleanS] at hc
    unfold execStmtD at h
    obtain ⟨u, s2, h1, h2⟩ := runM_bind_inv _ _ q s _ _ h
    obtain ⟨_, rfl⟩ := runM_tick_inv q s s2 u h1
    obtain ⟨x, s3, h3, h4⟩ := runM_bind_inv _ _ q _ _ _ h2
    obtain ⟨rfl, hx⟩ := hE E e q _ x s3 hc h3
    obtain ⟨rfl, rfl⟩ := snd_pure_inv _ _ _ _ _ h4
    exact ⟨⟨_, rfl⟩, Ex.var_ hx⟩
  | declare n ty =>
    unfold execStmtD at h
    obtain ⟨u, s2, h1, h2⟩ := runM_bind_inv _ _ q s _ _ h
    obtain ⟨_, rfl⟩ := runM_tick_inv q s s2 u h1
    obtain ⟨rfl, rfl⟩ := snd_pure_inv _ _ _ _ _ h2
    exact ⟨⟨_, rfl⟩, Ex.declare⟩
  | assign ts =>
    simp only [cleanS] at hc
    unfold execStmtD at h
    obtain ⟨u, s2, h1, h2⟩ := runM_bind_inv _ _ q s _ _ h
    obtain ⟨_, rfl⟩ := runM_tick_inv q s s2 u h1
    obtain ⟨vs, s3, h3, h4⟩ := runM_bind_inv _ _ q _ _ _ h2
    obtain ⟨rfl, hx⟩ := snd_PF_of W d hE E ts q _ vs s3 hc h3
    obtain ⟨E', s4, h5, h6⟩ := runM_bind_inv _ _ q _ _ _ h4
    obtain ⟨rfl, rfl, hall⟩ := snd_foldlM_assign_inv q vs E _ E' s4 h5
    obtain ⟨rfl, rfl⟩ := snd_pure_inv _ _ _ _ _ h6
    exact ⟨⟨_, rfl⟩, Ex.assign hx hall⟩
  | if_ c tb eb =>
    simp only [cleanS, Bool.and_eq_true] at hc
    obtain ⟨⟨hcc, hct⟩, hce⟩ := hc
    obtain ⟨d', hd, _, cv, s2, h1, h2⟩ := if_inv _ _ _ _ _ q s fl s1 h
    cases hd
    obtain ⟨rfl, hx⟩ := hE E c q _ cv s2 hcc h1
    rcases h2 with ⟨rfl, h3⟩ | ⟨rfl, h3⟩
    · obtain ⟨fl0, rfl, ⟨t, rfl⟩, hb⟩ := hSc E E tb q _ fl s1 hct h3
      exact ⟨⟨t, rfl⟩, Ex.if_t hx hb⟩
    · obtain ⟨fl0, rfl, ⟨t, rfl⟩, hb⟩ := hSc E E eb q _ fl s1 hce h3
      exact ⟨⟨t, rfl⟩, Ex.if_f hx hb⟩
  | match_ scrut ty arms dflt =>
    rw [cleanS.eq_def] at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨hcs, hca⟩, hcd⟩ := hc
    unfold execStmtD at h
    obtain ⟨u, s2, h1, h2⟩ := runM_bind_inv _ _ q s _ _ h
    obtain ⟨_, rfl⟩ := runM_tick_inv q s s2 u h1
    obtain ⟨v, s3, h3, h4⟩ := runM_bind_inv _ _ q _ _ _ h2
    obtain ⟨rfl, hx⟩ := hE E scrut q _ v s3 hcs h3
    obtain ⟨⟨c, fs⟩, s4, h5, h6⟩ := runM_bind_inv _ _ q _ _ _ h4
    obtain ⟨hct, rfl⟩ := snd_ctorOf_inv _ _ _ _ _ h5
    dsimp only at h6
    split at h6
    · rename_i c' binds body hfind
      obtain ⟨E', s5, h7, h8⟩ := runM_bind_inv _ _ q _ _ _ h6
      obtain ⟨hba, rfl⟩ := snd_bindArms_inv q c fs binds E _ E' s5 h7
      have hcb := snd_findArm_clean W c c' binds body arms hca hfind
      obtain ⟨fl0, rfl, ⟨t, rfl⟩, hb⟩ := hSc E E' body q _ fl s1 hcb h8
      exact ⟨⟨t, rfl⟩, Ex.match_arm hx hct hfind hba hb⟩
    · rename_i hfind
      cases dflt with
      | some b =>
        obtain ⟨fl0, rfl, ⟨t, rfl⟩, hb⟩ := hSc E E b q _ fl s1 hcd h6
        exact ⟨⟨t, rfl⟩, Ex.match_dflt hx hct hfind hb⟩
      | none => exact (snd_throw_not_ok _ _ _ _ h6).elim
  | loop body =>
    simp only [cleanS] at hc
    unfold execStmtD at h
    obtain ⟨ht, hx⟩ := hL E body q s fl s1 hc h
    exact ⟨ht, Ex.loop hx⟩
  | continue_ =>
    unfold execStmtD at h
    obtain ⟨rfl, rfl⟩ := snd_pure_inv _ _ _ _ _ h
    exact ⟨⟨_, rfl⟩, Ex.cont⟩
  | return_ e =>
    simp only [cleanS] at hc
    obtain ⟨d', x, hd, h1, rfl⟩ := return_inv _ _ _ q s fl s1 h
    cases hd
    obtain ⟨rfl, hx⟩ := hE E e q s x s1 hc h1
    exact ⟨⟨_, rfl⟩, Ex.ret hx⟩
  | unreachable_ =>
    unfold execStmtD at h
    exact (snd_throw_not_ok _ _ _ _ h).elim

theorem snd_PS_zero (W : Prim → Bool) : snd_PS W 0 := by
  intro E st q s fl s1 _ h
  exact (depthExhausted_not_ok q s fl s1 (by unfold execStmtD at h; exact h)).elim

theorem snd_PB_zero (W : Prim → Bool) : snd_PB W 0 := by
  intro E bl q s fl s1 _ h
  cases bl with
  | nil => rw [exec_nil] at h; cases h; exact ⟨⟨_, rfl⟩, Ex.bnil⟩
  | cons st rest =>
    obtain ⟨d', hd, _⟩ := execBlock_cons_inv _ _ _ _ q s fl s1 h
    cases hd

theorem snd_PLp_zero (W : Prim → Bool) : snd_PLp W 0 := by
  intro E body q s fl s1 _ h
  exact (depthExhausted_not_ok q s fl s1 (by unfold runLoopD at h; exact h)).elim

theorem snd_PSc_zero (W : Prim → Bool) : snd_PSc W 0 := by
  intro outer inner b q s fl' s1 _ h
  obtain ⟨d', fl, hd, _⟩ := scoped_inv _ _ _ _ q s fl' s1 h
  cases hd

theorem snd_stmts (W : Prim → Bool) (hW : ∀ op, W op = true → PrimPure op) :
    ∀ d, snd_PS W d ∧ snd_PB W d ∧ snd_PLp W d ∧ snd_PSc W d
  | 0 => ⟨snd_PS_zero W, snd_PB_zero W, snd_PLp_zero W, snd_PSc_zero W⟩
  | d + 1 =>
    have ⟨hS, hB, hL, hSc⟩ := snd_stmts W hW d
    ⟨snd_PS_succ W d (snd_PE_all W hW d) hSc hL, snd_PB_succ W d hS hB,
      snd_PLp_succ W d hSc hL, snd_PSc_succ W d hB⟩

theorem ex_of_run (W : Prim → Bool) (hW : ∀ op, W op = true → PrimPure op) : ∀ d : Nat,
    (∀ (E : Env) (x : Expr) (q : Program) (s : EvalState) (v : Val) (s1 : EvalState),
      cleanE W x = true → runM (evalExprD d E x) q s = .ok (v, s1) →
      s1 = s ∧ Ex q.layouts (.e E x) (.v v)) ∧
    (∀ (E : Env) (xs : List Expr) (q : Program) (s : EvalState) (vs : List Val) (s1 : EvalState),
      cleanEs W xs = true → runM (xs.mapM (evalExprD d E)) q s = .ok (vs, s1) →
      s1 = s ∧ Ex q.layouts (.l E xs) (.vs vs)) ∧
    (∀ (E : Env) (st : Stmt) (q : Program) (s : EvalState) (fl : Flow) (s1 : EvalState),
      cleanS W st = true → runM (execStmtD d E st) q s = .ok (fl, s1) →
      (∃ t, s1 = { s with fuel := t }) ∧ Ex q.layouts (.s E st) (.fl fl)) ∧
    (∀ (E : Env) (bl : List Stmt) (q : Program) (s : EvalState) (fl : Flow) (s1 : EvalState),
      cleanB W bl = true → runM (execBlockD d E bl) q s = .ok (fl, s1) →
      (∃ t, s1 = { s with fuel := t }) ∧ Ex q.layouts (.b E bl) (.fl fl)) ∧
    (∀ (E : Env) (body : List Stmt) (q : Program) (s : EvalState) (fl : Flow) (s1 : EvalState),
      cleanB W body = true → runM (runLoopD d E body) q s = .ok (fl, s1) →
      (∃ t, s1 = { s with fuel := t }) ∧ Ex q.layouts (.lp E body) (.fl fl)) := by
  intro d
  have hE := snd_PE_all W hW d
  obtain ⟨hS, hB, hL, _⟩ := snd_stmts W hW d
  exact ⟨hE, snd_PL_of W d hE, hS, hB, hL⟩

end Correctness.Passes.UR
