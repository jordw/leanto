import Leanto.Backend.Java.JavaLaws
/-!
# What a method of the files and a record refuse

The checks of what other code passes in: `bad` is the condition of one. Of a value of its type it is false (`bad_no`), so that no
check refuses what the theorem is about. That a check refuses all that it should is not said here.
-/
namespace Leanto.Backend.Java.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Check.Read hiding Lang
open Leanto.Backend.Tree Leanto.Backend.Dyn Leanto.Backend.Dyn.Tree Leanto.Backend.Java.Model
attribute [local instance] javaLang javaDy javaHold

/-- `a || b || …` -/
def ors (q : X) (qs : List X) : X := qs.foldl (.bin "||") q
def orAll : List X → Option X | [] => none | q :: qs => some (ors q qs)
/-- The variables of checks in checks. -/
def eachs : List String := ["each", "each2", "each3", "each4", "each5", "each6"]
/-- The bits that no number of `w` bits has. -/
def tooBig (w : Nat) (e : X) : X := .bin "!=" (.bin "&" e (.un "~" (.int (2 ^ w - 1) "L"))) (.int 0)
/-- The checks of the fields of `e`, one of the objects with the fields `fs`, that a function looks at; `f` has those of one. -/
def fieldsBad (W : W) (I : Data → List String) (f : X → Ty → List X) (d : Data) (e : X) (fs : List (String × Ty)) : List X := (looked (I d) fs).filterMap fun (g, t) => orAll (f (dot e (W.field g)) t)
/-- Those of the fields of `e`, a `d`. -/
def insideBad (W : W) (I : Data → List String) (f : X → Ty → List X) (d : Data) (e : X) : List X := match d.shape with
  | .union => d.ctors.filterMap fun (k, fs) => (orAll (fieldsBad W I f d (.cast (W.ctor d k) e) fs)).map fun q => .bin "&&" (.isA e [W.ctor d k] none) q
  | _ => d.ctors.flatMap fun (_, fs) => fieldsBad W I f d e fs
/-- That `e` is no `t`, if one of these is so. `deep`: what is in a list or an array is checked too, and those fields of an object that no
constructor has checked (`Data.inside`): those that `I` says. In a list or an array it is as a constructor has it (`Data.made`), so that no
method goes through one for more than that. `box`: `e` can be `null`, though a `t` is a number or a boolean. -/
def bad (W : W) (I : Data → List String) : Nat → List String → Bool → Bool → X → Ty → List X
  | 0, _, _, _, _, _ => []
  | n + 1, ys, deep, box, e, t =>
    -- the check of what is in `e`
    let of (f : String) (u : Ty) : Option X := if !deep then none else match ys with
      | y :: ys => (orAll (bad W Data.made n ys true true (.id y) u)).map fun q => rt f [e, .obj "lambda" [(y, q)]]
      | [] => none
    let missing := if box then [.isNull e] else []
    match t with
    | .fn .. | .int => [.isNull e]
    | .nat => [rt "badNat" [e]]
    | .str => [rt "badString" [e]]
    | .char => [rt "badChar" [e]]
    | .u w => if w = 8 ∨ w = 16 ∨ w = 32 then missing ++ [tooBig w e] else missing
    | .arr t => [(of "badArray" t).getD (.isNull e)]
    | t => match W.data t with
      | none => if t = boolTy then missing else []
      | some d => match d.shape, d.ctors with
        | .bool, _ => missing
        | .nul, cs => if d.kind = .list then match cs with | [_, (_, (_, u) :: _)] => (of "badList" u).toList | _ => []
          else if d.kind = .map then
            if deep then match ys, cs with
              -- (of what is in a node, but for the nodes below it)
              | y :: ys, [_, (_, fs)] => if d.base = "Rt.Map" ∧ isNode W t fs = true then
                  ((orAll (fieldsBad W (fun _ => ["size", "key", "val"]) (bad W Data.made n ys true true) d (.id y) fs)).map fun q => rt "badMap" [e, .obj "lambda" [(y, q)], .str d.mark]).toList else []
              | _, _ => []
            else []
          else match cs with
            | [_, (_, [(f, u)])] => ((orAll (bad W I n ys deep true (dot e (W.field f)) u)).map (.bin "&&" (.un "!" (.isNull e)))).toList
            | _ => []
        | .opt, [_, (_, [(_, u)])] =>
          match orAll (match bad W I n ys deep true e u with | .isNull _ :: qs => qs | qs => qs) with
          | some q => [.bin "&&" (.un "!" (.isNull e)) q]
          | none => []
        | .pair, [(_, [(_, a), (_, b)])] => .isNull e :: ([(a, "first"), (b, "second")].filterMap fun (t, f) => orAll (bad W I n ys deep true (dot e f) t))
        | .struct, _ | .union, _ => .isNull e :: (if deep then insideBad W I (bad W I n ys true true) d e else [])
        | _, _ => [.isNull e]

/-- The class of the objects of `t`, where one is checked for more than not being `null`. -/
def boxOf (W : W) (t : Ty) : Option String :=
  let one : Ty → Option String := fun t => match t with
    | .nat | .int => some "BigInteger" | .str => some "String" | .char => some "Integer" | .u _ => some "Long"
    | .arr _ => some "Rt.Array"
    | t => (W.data t).bind fun d => if d.shape = .pair then some "Rt.Pair" else none
  match (W.data t).bind fun d => match d.shape, d.ctors with | .opt, [_, (_, [(_, u)])] => some u | _, _ => none with
  | some u => one u | none => one t

variable [JHost] {W : W} {I : Data → List String} {R : String → Prop} {M : Module} {σ : Dyn.Env} {t u : Ty} {d : Data} {w j k : J} {v a b : Val} {x y q : X} {f : String} {xs : List X} {vs : List Val}

omit [JHost] in
theorem ors_no : ∀ {qs : List X} {q}, Evals M σ q (.bool false) → (∀ q ∈ qs, Evals M σ q (.bool false)) → Evals M σ (ors q qs) (.bool false)
  | [], _, h, _ => h
  | q1 :: qs, _, h, hs => ors_no (qs := qs) (ev_or h (fun _ => hs q1 (.head _)) (by simp)) fun q2 hq => hs q2 (.tail _ hq)
omit [JHost] in
theorem all_no {qs : List X} (h : orAll qs = some q) (hs : ∀ q ∈ qs, Evals M σ q (.bool false)) : Evals M σ q (.bool false) := by
  unfold orAll at h; split at h <;> cases h
  exact ors_no (hs _ (.head _)) fun q hq => hs q (.tail _ hq)
omit [JHost] in
theorem tooBig_no {n w : Nat} (hw : w = 8 ∨ w = 16 ∨ w = 32) (h : n < 2 ^ w) (hx : Evals M σ x (.fix 64 n)) : Evals M σ (tooBig w x) (.bool false) := by
  have hp : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  have p1 := Nat.two_pow_pos w
  have mask : Evals M σ (.un "~" (.int (2 ^ w - 1) "L")) (.fix 64 (2 ^ 64 - 1 - (2 ^ w - 1))) := ev_un (long_ev (by omega)) rfl
  have none : n &&& (2 ^ 64 - 1 - (2 ^ w - 1)) = 0 := by
    have e : 2 ^ 64 - 1 - (2 ^ w - 1) = 2 ^ w * (2 ^ (64 - w) - 1) := by rcases hw with rfl | rfl | rfl <;> decide
    rw [e]
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.zero_testBit]
    by_cases hi : w ≤ i
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hi)), Bool.false_and]
    · simp [hi]
  refine ev_op ⟨by decide, by decide⟩ (ev_op (v := .fix 64 0) ⟨by decide, by decide⟩ hx mask ?_) (int_ev (n := 0) (by decide)) ?_
  · rw [b_long (by decide)]; show some (Val.fix 64 (n &&& _)) = _; rw [none]
  · rw [b_mix' (by decide) (by decide)]; rfl
omit [JHost] in
theorem heads_of : ∀ vs : List Val, heads (Dyn.Tree.ofItems vs) = (vs, true)
  | [] => rfl
  | v :: vs => by show heads (Model.cons v (Dyn.Tree.ofItems vs)) = _; rw [Model.cons, heads, heads_of vs]
omit [JHost] in
theorem no_any {α} (l : List α) : bools? (l.map fun _ => Val.bool false) = some (l.map fun _ => false) := by
  induction l with | nil => rfl | cons a l ih => simp only [List.map_cons, bools?, ih, Option.map_some]
omit [JHost] in
theorem no_any' {α} (l : List α) : (l.map fun _ => false).any id = false := by induction l with | nil => rfl | cons a l ih => simp
omit [JHost] in
theorem free_each {y} (hy : y ∈ eachs) (h : Free σ) : Free ((y, v) :: σ) := fun f hf => by
  have no : ∀ y ∈ eachs, ∀ f ∈ builtins, f ≠ y := by decide
  rw [look_cons_ne (no y hy f hf)]; exact h f hf
omit [JHost] in
theorem fields_no (hE : Env0 W R M) {f : X → Ty → List X} (hf : ∀ {x t w v}, Evals M σ x v → Same W t w v → ∀ q ∈ f x t, Evals M σ q (.bool false))
    (hx : Evals M σ x v) (hd : W.data t = some d) {k fs js vs cl} (hm : (k, fs) ∈ d.ctors) (sv : SameL W (fs.map (·.2)) js vs) (e : v = .data cl ((fs.map (W.field ·.1)).zip vs)) :
    ∀ q ∈ fieldsBad W I f d x fs, Evals M σ q (.bool false) := by
  intro q hq
  obtain ⟨⟨g, u⟩, hg, hq⟩ := List.mem_filterMap.1 hq
  obtain ⟨j, z, hl, s⟩ := looked_at (W.fine hE.types hd) hm sv hg
  exact all_no hq (hf (get_ev hx (fun _ h => by rw [e] at h; cases h) (by subst e; exact hl)) s)
omit [JHost] in
/-- No check of its fields refuses an object. -/
theorem inside_no (hE : Env0 W R M) {f : X → Ty → List X} (hf : ∀ {x t w v}, Evals M σ x v → Same W t w v → ∀ q ∈ f x t, Evals M σ q (.bool false))
    (hx : Evals M σ x v) (hv : Same W t w v) (hd : W.data t = some d) (hs : d.shape = .struct ∨ d.shape = .union) : ∀ q ∈ insideBad W I f d x, Evals M σ q (.bool false) := by
  have F := W.fine hE.types hd
  have fields : ∀ {x k fs js vs cl}, Evals M σ x v → (k, fs) ∈ d.ctors → SameL W (fs.map (·.2)) js vs → v = .data cl ((fs.map (W.field ·.1)).zip vs) → ∀ q ∈ fieldsBad W I f d x fs, Evals M σ q (.bool false) := by
    intro x k fs js vs cl hx hm sv e q hq
    obtain ⟨⟨g, u⟩, hg, hq⟩ := List.mem_filterMap.1 hq
    obtain ⟨j, z, hl, s⟩ := looked_at F hm sv hg
    exact all_no hq (hf (get_ev hx (fun _ h => by rw [e] at h; cases h) (by subst e; exact hl)) s)
  intro q hq
  unfold insideBad at hq
  rcases hs with hs | hs
  · obtain ⟨k, fs, js, vs, hct, sv, _, e⟩ := same_struct hE.types hv hd hs
    rw [hs, hct] at hq; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hq
    exact fields hx (by rw [hct]; exact .head _) sv e q hq
  · obtain ⟨k, fs, js, vs, hl, sv, _, e, _⟩ := same_union hE.types hv hd hs
    rw [hs] at hq
    obtain ⟨⟨k', fs'⟩, hm, hq⟩ := List.mem_filterMap.1 hq
    obtain ⟨q0, hq0, rfl⟩ := Option.map_eq_some_iff.1 hq
    have ht : Evals M σ (.isA x [W.ctor d k'] none) (.bool (decide (k = k'))) := by
      have := ev_is (ts := [W.ctor d k']) hx
      rwa [e, List.any_cons, List.any_nil, Bool.or_false, is_ctor hE hd hs (mem_lookup hl) (List.mem_map_of_mem (f := (·.1)) hm)] at this
    refine ev_and ht (fun ek => ?_) fun _ => rfl
    have ek := of_decide_eq_true ek; subst ek
    have := lookup_of_mem F.ctors hm; rw [hl] at this; cases this
    exact all_no hq0 (fields (ev_cast hx (by rw [e]; exact cast_cls)) hm sv e)
omit [JHost] in
theorem bad_no (hE : Env0 W R M) : ∀ {n I ys deep box x t σ w v}, (∀ y ∈ ys, y ∈ eachs) → Free σ → Evals M σ x v → Same W t w v → ∀ q ∈ bad W I n ys deep box x t, Evals M σ q (.bool false)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => nofun
  | n + 1, I, ys, deep, box, x, t, σ, w, v, hy, hc, hx, hv => by
    have ih := @bad_no hE n
    have args : EvalsL M σ [x] [v] := evl_cons hx (not_dots hx) evl_nil
    have there : v ≠ .nil → Evals M σ (.isNull x) (.bool false) := fun h => by
      have := ev_null hx; cases v <;> first | exact absurd rfl h | exact this
    have miss : v ≠ .nil → ∀ q ∈ (if box then [.isNull x] else [] : List X), Evals M σ q (.bool false) := fun h q hq => by
      split at hq
      · cases List.mem_singleton.1 hq; exact there h
      · cases hq
    have fn : ∀ {f}, f ∈ builtins → Model.fn f [v] = some (.bool false) → Evals M σ (.call (.id f) [x]) (.bool false) := fun hf h => hE.call hc hf args h
    -- what is in a list or an array
    have lam : ∀ {f u vs js q}, (if !deep then none else match ys with
        | y :: ys => (orAll (bad W Data.made n ys true true (.id y) u)).map fun q => rt f [x, .obj "lambda" [(y, q)]]
        | [] => none) = some q → Alls W u js vs → Dy.parts ("Rt." ++ f) v = some vs → Dy.whole ("Rt." ++ f) v (vs.map fun _ => .bool false) = some (.bool false) → Evals M σ q (.bool false) := by
      intro f u vs js q hq sv h1 h2
      split at hq
      · cases hq
      split at hq
      · rename_i y ys
        obtain ⟨q, hq', rfl⟩ := Option.map_eq_some_iff.1 hq
        refine ev_with hx h1 (maps_all (f := fun _ => .bool false) fun u hu => ?_) h2
        obtain ⟨_, s⟩ := alls_mem sv u hu
        exact all_no hq' (ih (fun y hy' => hy y (.tail _ hy')) (free_each (hy y (.head _)) hc) (ev_var look_cons_eq (same_held s)) s)
      · cases hq
    unfold bad; dsimp only; split
    · -- a function
      have : ∃ k, v = .fn k := by cases hv <;> first | exact ⟨_, rfl⟩ | (simp_all [Dyn.W.nullable, Dyn.W.data]; done)
      obtain ⟨k, rfl⟩ := this
      intro q hq; cases List.mem_singleton.1 hq; exact there nofun
    · obtain ⟨i, rfl, rfl⟩ := same_int hv
      intro q hq; cases List.mem_singleton.1 hq; exact there nofun
    · obtain ⟨i, rfl, rfl⟩ := same_nat hv
      intro q hq; cases List.mem_singleton.1 hq; exact fn (by decide) (by show some (Val.bool _) = _; simp)
    · obtain ⟨i, rfl, rfl⟩ := same_str hv
      intro q hq; cases List.mem_singleton.1 hq; exact fn (by decide) rfl
    · obtain ⟨i, hi, rfl, rfl⟩ := same_chr hv
      intro q hq; cases List.mem_singleton.1 hq; exact fn (by decide) (by show some (Val.bool _) = _; simp [hi])
    · obtain ⟨i, hi, rfl, rfl⟩ := same_u hv
      split
      · rename_i hw
        intro q hq
        rcases List.mem_append.1 hq with hq | hq
        · exact miss nofun q hq
        · cases List.mem_singleton.1 hq; exact tooBig_no hw hi hx
      · exact miss nofun
    · -- an array
      obtain ⟨js, vs, rfl, rfl, sv⟩ := same_arr hv
      intro q hq; cases List.mem_singleton.1 hq
      cases ho : (if !deep then none else _ : Option X) with
      | none => exact there nofun
      | some q => exact lam ho sv rfl (by show (bools? _).bind _ = _; rw [no_any, Option.bind_some]; simp only [no_any']; rfl)
    · split
      · split
        · rename_i e; obtain ⟨b, _, rfl⟩ := same_bool hE.types (e ▸ hv); exact miss nofun
        · nofun
      · rename_i d hd
        have F := W.fine hE.types hd
        split
        · rename_i hsh; obtain ⟨b, _, rfl⟩ := same_bool hE.types (F.bool.2 hsh ▸ hv); exact miss nofun
        · rename_i _ _ hsh
          split
          · rename_i hk
            obtain ⟨n0, k0, u0, hc0⟩ := (F.list hk).2
            split
            · rename_i u _ hct
              rw [hc0] at hct; cases hct
              obtain ⟨js, vs, _, rfl, sv⟩ := list_each hE.types hd hk hc0 hv
              intro q hq
              refine lam (Option.mem_toList.1 hq) sv (by show some (heads _).1 = _; rw [heads_of]) ?_
              show (bools? _).bind _ = _
              rw [no_any, Option.bind_some]; simp only [no_any', heads_of]; rfl
            · nofun
          · rename_i hk
            split
            · split
              · split
                · rename_i y ys _ _ fs hct
                  split
                  · rename_i hn
                    intro q' hq'
                    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hq')
                    obtain ⟨us, hu, all⟩ := nodes_same hE.types hd ⟨hsh, hk⟩ hct hn.2 _ (Nat.lt_succ_self _) hv
                    refine ev_with hx (us := us) (by show some (nodes _ _).1 = _; rw [← hn.1, hu]) (maps_all (f := fun _ => .bool false) fun u hm => ?_) ?_
                    · obtain ⟨_, s, no⟩ := all u hm
                      rcases same_boxed hE.types s hd ⟨hsh, hk⟩ with ⟨_, rfl⟩ | ⟨_, _, _, _, _, hct', _, rfl, sv⟩
                      · exact absurd rfl no
                      · rw [hct] at hct'; cases hct'
                        exact all_no hq (fields_no (I := fun _ => ["size", "key", "val"]) (f := bad W Data.made n ys true true) hE
                          (fun hx hs => ih (fun y hy' => hy y (.tail _ hy')) (free_each (hy y (.head _)) hc) hx hs) (ev_var look_cons_eq (same_held s)) hd (by rw [hct]; exact .tail _ (.head _)) sv rfl)
                    · show (bools? _).bind _ = _
                      rw [no_any, Option.bind_some, ← hn.1]; simp only [no_any', hu]; rfl
                  · nofun
                · nofun
              · nofun
            · split
              · rename_i f u hct
                intro q' hq'
                obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hq')
                refine ev_and (ev_un (o := "!") (ev_null hx) rfl) (fun h => ?_) fun _ => rfl
                rcases same_boxed hE.types hv hd ⟨hsh, hk⟩ with ⟨_, rfl⟩ | ⟨_, _, _, _, _, hct', _, rfl, sv⟩
                · cases h
                · rw [hct] at hct'; cases hct'
                  obtain _ | ⟨h1, _ | _⟩ := sv
                  exact all_no hq (ih hy hc (get_ev hx (fun _ h => by cases h) (show List.lookup (W.field f) [(W.field f, _)] = _ from look_cons_eq)) h1)
              · nofun
        · -- an option
          rename_i u hsh hct
          split
          · rename_i q hq
            intro q' hq'; cases List.mem_singleton.1 hq'
            refine ev_and (ev_un (o := "!") (ev_null hx) rfl) (fun h => ?_) fun _ => rfl
            rcases same_opt hE.types hv hd hsh hct with ⟨_, rfl⟩ | ⟨_, s⟩
            · cases h
            · have := ih (I := I) (deep := deep) (box := true) hy hc hx s
              refine all_no hq fun q hq => this q ?_
              split at hq
              · rename_i e; rw [e]; exact .tail _ hq
              · exact hq
          · nofun
        · -- a pair
          rename_i k0 n1 t1 n2 t2 hsh hct
          obtain ⟨_, f1, f2, js, vs, hct', sf, _, rfl⟩ := same_pair hE.types hv hd hsh
          rw [hct] at hct'; cases hct'
          cases sf with | cons s1 sf => cases sf with | cons s2 sf =>
          cases sf
          intro q hq
          rcases List.mem_cons.1 hq with rfl | hq
          · exact there nofun
          · simp only [List.filterMap_cons, List.filterMap_nil] at hq
            have h1 : ∀ q, orAll (bad W I n ys deep true (dot x "first") t1) = some q → Evals M σ q (.bool false) := fun q h => all_no h (ih hy hc (dot_ev (by decide) hx nofun rfl) s1)
            have h2 : ∀ q, orAll (bad W I n ys deep true (dot x "second") t2) = some q → Evals M σ q (.bool false) := fun q h => all_no h (ih hy hc (dot_ev (by decide) hx nofun rfl) s2)
            split at hq <;> (try rcases List.mem_cons.1 hq with rfl | hq) <;> (try split at hq) <;> (try rcases List.mem_cons.1 hq with rfl | hq) <;> first | (exact h1 _ (by assumption)) | (exact h2 _ (by assumption)) | cases hq
        all_goals first
          | (rename_i _ _ hsh
             have hs : d.shape = .struct ∨ d.shape = .union := by first | exact .inl hsh | exact .inr hsh
             have nn : v ≠ .nil := by
               rcases hs with h | h
               · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := same_struct hE.types hv hd h; nofun
               · obtain ⟨_, _, _, _, _, _, _, rfl, _⟩ := same_union hE.types hv hd h; nofun
             intro q hq
             rcases List.mem_cons.1 hq with rfl | hq
             · exact there nn
             · split at hq
               · exact inside_no hE (fun hx hs => ih hy hc hx hs) hx hv hd hs q hq
               · cases hq
             done)
          | skip
        · -- an object that is never `null`
          rename_i n1 n2 n3 n4 n5 n6
          have : v ≠ .nil := by
            cases hsh : d.shape with
            | bool => exact absurd hsh n1
            | nul => exact absurd hsh n2
            | opt => obtain ⟨_, _, _, hc', _⟩ := F.bare hsh; exact (n5 _ _ _ _ hsh hc').elim
            | pair => obtain ⟨_, _, _, hc'⟩ := F.pair hsh; exact (n6 _ _ _ _ _ hsh hc').elim
            | enum => obtain ⟨_, _, _, rfl⟩ := same_enum hE.types hv hd hsh; nofun
            | struct => exact absurd hsh n3
            | union => exact absurd hsh n4
          intro q hq; cases List.mem_singleton.1 hq; exact there this
omit [JHost] in
theorem cast_object (v : Val) : Model.cast "Object" v = some v := by cases v <;> rfl
omit [JHost] in
theorem self_field {fs p c} (h : fs.lookup p = some v) : Evals M [("self", .data c fs)] (.mem (.id "self") p) v := ev_field (ev_var look_cons_eq rfl) h
omit [JHost] in
/-- What is said to be of the class is. -/
theorem box_is (hW : W.okTypes = true) {b} (h : boxOf W t = some b) (hv : Same W t w v) : Model.cast b v = some v := by
  have one : ∀ {t w v b}, (match t with
    | .nat | .int => some "BigInteger" | .str => some "String" | .char => some "Integer" | .u _ => some "Long"
    | .arr _ => some "Rt.Array"
    | t => (W.data t).bind fun d => if d.shape = .pair then some "Rt.Pair" else none : Option String) = some b → Same W t w v → Model.cast b v = some v := by
    intro t w v b h hv
    split at h
    · cases h; obtain ⟨_, _, rfl⟩ := same_nat hv; rfl
    · cases h; obtain ⟨_, _, rfl⟩ := same_int hv; rfl
    · cases h; obtain ⟨_, _, rfl⟩ := same_str hv; rfl
    · cases h; obtain ⟨_, _, _, rfl⟩ := same_chr hv; rfl
    · cases h; obtain ⟨_, _, _, rfl⟩ := same_u hv; rfl
    · cases h; obtain ⟨_, _, _, rfl, _⟩ := same_arr hv; rfl
    · obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.1 h
      split at h <;> cases h
      rename_i hs
      obtain ⟨_, _, _, _, _, _, sf, _, rfl⟩ := same_pair hW hv hd hs
      cases sf with | cons _ sf => cases sf with | cons _ sf =>
      cases sf; rfl
  unfold boxOf at h; dsimp only at h; split at h
  · rename_i u hu
    obtain ⟨d, hd, hu⟩ := Option.bind_eq_some_iff.1 hu
    split at hu <;> cases hu
    rename_i hs hc
    rcases same_opt hW hv hd hs hc with ⟨_, rfl⟩ | ⟨_, h'⟩
    · have : ∀ {o : Option String}, o = some b → (∀ b', o = some b' → b' ∈ ["BigInteger", "String", "Integer", "Long", "Rt.Array", "Rt.Pair"]) → Model.cast b .nil = some .nil := fun h h' => by
        have := h' _ h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      refine this h fun b' hb => ?_
      split at hb <;> try (cases hb; decide)
      obtain ⟨_, _, hb⟩ := Option.bind_eq_some_iff.1 hb
      split at hb <;> cases hb; decide
    · exact one h h'
  · exact one h hv
end Leanto.Backend.Java.Tree
