import Correctness.Eval.MapsOkTac

/-!
# `MapsOk` arm lemmas written by hand

The arms of `evalPrimArms` that `mo_go` does not close in time: map updates
that run a closure on a looked-up value (`alter`, `modify`) and the loops
that insert a list's pairs or keys one by one (`insertMany`, `ofList`). Same
statements as the generated ones (docs/spikes/mapsok/gen_arms.py skips these
names); the wrong-arity cases still go to `mo_go`.
-/

namespace Correctness.Eval.MapsOk

open Leanto.IR Leanto.IR.Eval Correctness.Eval

-- `hG` is unused in the arms that call no closure; every arm keeps one signature.
set_option linter.unusedVariables false

set_option maxHeartbeats 1000000 in
theorem arm_map_alter [EquivBEq Key] [LawfulHashable Key] (G : Val → List Val → EvalM Val)
    (hG : ∀ f xs, MapsOk f → (∀ x ∈ xs, MapsOk x) → Post (G f xs)) (args : List Val)
    (ha : ∀ x ∈ args, MapsOk x) : Post (evalPrimArms G Prim.map_alter args) := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;>
    (try simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, false_imp_iff,
      imp_true_iff] at ha) <;>
    (repeat (obtain ⟨_, ha⟩ := ha)) <;>
    (unfold evalPrimArms; dsimp only)
  case cons.cons.cons.nil =>
    rename_i ha hb hc
    refine post_bind (post_mapOf ha) (fun mm hm => ?_)
    refine post_bind (post_mapKeyOf hm b) (fun p hp => ?_)
    simp only [ok_prod, ok_hashMap, ok_trivial, and_true] at hp
    refine post_bind (hG c _ hc ?_) (fun o ho => ?_)
    · simp only [List.mem_singleton, forall_eq, opt_iff]
      exact fun v hv => ok_get hp hv
    · refine post_bind (post_optOf ho) (fun r hr => post_pure ?_)
      exact ok_rawAlter hp hr
  all_goals mo_go hG
set_option maxHeartbeats 1000000 in
theorem arm_map_alter_boxed [EquivBEq Key] [LawfulHashable Key] (G : Val → List Val → EvalM Val)
    (hG : ∀ f xs, MapsOk f → (∀ x ∈ xs, MapsOk x) → Post (G f xs)) (args : List Val)
    (ha : ∀ x ∈ args, MapsOk x) : Post (evalPrimArms G Prim.map_alter_boxed args) := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;>
    (try simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, false_imp_iff,
      imp_true_iff] at ha) <;>
    (repeat (obtain ⟨_, ha⟩ := ha)) <;>
    (unfold evalPrimArms; dsimp only)
  case cons.cons.cons.nil =>
    rename_i ha hb hc
    refine post_bind (post_mapOf ha) (fun mm hm => ?_)
    refine post_bind (post_mapKeyOf hm b) (fun p hp => ?_)
    simp only [ok_prod, ok_hashMap, ok_trivial, and_true] at hp
    refine post_bind (hG c _ hc ?_) (fun o ho => ?_)
    · simp only [List.mem_singleton, forall_eq, opt_iff]
      exact fun v hv => ok_get hp hv
    · refine post_bind (post_optOf ho) (fun r hr => post_pure ?_)
      exact ok_rawAlter hp hr
  all_goals mo_go hG
set_option maxHeartbeats 1000000 in
theorem arm_map_modify [EquivBEq Key] [LawfulHashable Key] (G : Val → List Val → EvalM Val)
    (hG : ∀ f xs, MapsOk f → (∀ x ∈ xs, MapsOk x) → Post (G f xs)) (args : List Val)
    (ha : ∀ x ∈ args, MapsOk x) : Post (evalPrimArms G Prim.map_modify args) := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;>
    (try simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, false_imp_iff,
      imp_true_iff] at ha) <;>
    (repeat (obtain ⟨_, ha⟩ := ha)) <;>
    (unfold evalPrimArms; dsimp only)
  case cons.cons.cons.nil =>
    rename_i ha hb hc
    refine post_bind (post_mapOf ha) (fun mm hm => ?_)
    refine post_bind (post_mapKeyOf hm b) (fun p hp => ?_)
    simp only [ok_prod, ok_hashMap, ok_trivial, and_true] at hp
    split
    · rename_i v hv
      refine post_bind (hG c [v] hc (by simpa using ok_get hp hv)) (fun r hr => post_pure ?_)
      exact ok_rawModify hp hr
    · exact post_pure hp
  all_goals mo_go hG
set_option maxHeartbeats 1000000 in
theorem arm_map_insert_many [EquivBEq Key] [LawfulHashable Key] (G : Val → List Val → EvalM Val)
    (hG : ∀ f xs, MapsOk f → (∀ x ∈ xs, MapsOk x) → Post (G f xs)) (args : List Val)
    (ha : ∀ x ∈ args, MapsOk x) : Post (evalPrimArms G Prim.map_insert_many args) := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;>
    (try simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, false_imp_iff,
      imp_true_iff] at ha) <;>
    (repeat (obtain ⟨_, ha⟩ := ha)) <;>
    (unfold evalPrimArms; dsimp only)
  case cons.cons.nil =>
    rename_i ha hb
    refine post_bind (post_mapOf ha) (fun acc hacc => ?_)
    refine post_bind (post_listOf hb) (fun xs hxs => ?_)
    refine post_bind (post_forIn_list (fun x s hx hs => ?_) _ _ ‹_› ‹_›) (fun r hr => post_pure ?_)
    · split
      · rename_i k v
        simp only [ok_val, prod_iff] at hx
        refine post_bind_any (fun kk => post_pure ?_)
        simpa using ok_insertNorm hs hx.2
      · exact post_bind_any (fun _ => post_pure hs)
    · simpa using hr
  all_goals mo_go hG
set_option maxHeartbeats 1000000 in
theorem arm_map_of_list [EquivBEq Key] [LawfulHashable Key] (G : Val → List Val → EvalM Val)
    (hG : ∀ f xs, MapsOk f → (∀ x ∈ xs, MapsOk x) → Post (G f xs)) (args : List Val)
    (ha : ∀ x ∈ args, MapsOk x) : Post (evalPrimArms G Prim.map_of_list args) := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;>
    (try simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, false_imp_iff,
      imp_true_iff] at ha) <;>
    (repeat (obtain ⟨_, ha⟩ := ha)) <;>
    (unfold evalPrimArms; dsimp only)
  case cons.nil =>
    rename_i ha
    refine post_bind (post_listOf ha) (fun xs hxs => ?_)
    have h0 : Okay.ok (∅ : Std.HashMap.Raw Key Val) := ok_empty
    refine post_bind (post_forIn_list (fun x s hx hs => ?_) _ _ ‹_› ‹_›) (fun r hr => post_pure ?_)
    · split
      · rename_i k v
        simp only [ok_val, prod_iff] at hx
        refine post_bind_any (fun kk => post_pure ?_)
        simpa using ok_insertNorm hs hx.2
      · exact post_bind_any (fun _ => post_pure hs)
    · simpa using hr
  all_goals mo_go hG
set_option maxHeartbeats 1000000 in
theorem arm_set_insert_many [EquivBEq Key] [LawfulHashable Key] (G : Val → List Val → EvalM Val)
    (hG : ∀ f xs, MapsOk f → (∀ x ∈ xs, MapsOk x) → Post (G f xs)) (args : List Val)
    (ha : ∀ x ∈ args, MapsOk x) : Post (evalPrimArms G Prim.set_insert_many args) := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;>
    (try simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, false_imp_iff,
      imp_true_iff] at ha) <;>
    (repeat (obtain ⟨_, ha⟩ := ha)) <;>
    (unfold evalPrimArms; dsimp only)
  case cons.cons.nil =>
    rename_i ha hb
    refine post_bind (post_mapOf ha) (fun acc hacc => ?_)
    refine post_bind (post_listOf hb) (fun xs hxs => ?_)
    refine post_bind (post_forIn_list (fun x s hx hs => ?_) _ _ ‹_› ‹_›) (fun r hr => post_pure ?_)
    · refine post_bind_any (fun kk => post_pure ?_)
      simpa using ok_insertNorm hs unit
    · simpa using hr
  all_goals mo_go hG
set_option maxHeartbeats 1000000 in
theorem arm_set_of_list [EquivBEq Key] [LawfulHashable Key] (G : Val → List Val → EvalM Val)
    (hG : ∀ f xs, MapsOk f → (∀ x ∈ xs, MapsOk x) → Post (G f xs)) (args : List Val)
    (ha : ∀ x ∈ args, MapsOk x) : Post (evalPrimArms G Prim.set_of_list args) := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;>
    (try simp only [List.mem_cons, forall_eq_or_imp, List.not_mem_nil, false_imp_iff,
      imp_true_iff] at ha) <;>
    (repeat (obtain ⟨_, ha⟩ := ha)) <;>
    (unfold evalPrimArms; dsimp only)
  case cons.nil =>
    rename_i ha
    refine post_bind (post_listOf ha) (fun xs hxs => ?_)
    have h0 : Okay.ok (∅ : Std.HashMap.Raw Key Val) := ok_empty
    refine post_bind (post_forIn_list (fun x s hx hs => ?_) _ _ ‹_› ‹_›) (fun r hr => post_pure ?_)
    · refine post_bind_any (fun kk => post_pure ?_)
      simpa using ok_insertNorm hs unit
    · simpa using hr
  all_goals mo_go hG

end Correctness.Eval.MapsOk
