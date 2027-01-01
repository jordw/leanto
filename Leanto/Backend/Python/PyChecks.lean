import Leanto.Backend.Python.PyLaws
/-!
# What a function of the files and a class refuse

The checks of what other code passes in: `bad` is the condition of one. Of a value of its type it is false (`bad_no`), so that no
check refuses what the theorem is about. That a check refuses all that it should is not said here.
-/
namespace Leanto.Backend.Python.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Check.Read hiding Lang
open Leanto.Backend.Tree Leanto.Backend.Dyn Leanto.Backend.Dyn.Tree Leanto.Backend.Python.Model
attribute [local instance] pyLang pyDy pyHold

/-- `a or b or …` -/
def ors (q : X) (qs : List X) : X := qs.foldl (.bin "||") q
def some? (e : X) : X := .un "!" (.isNull e)
def lam (q : X) : X := .obj "lambda" [("v", q)]
/-- The class of a tuple's elements, where that is all that is asked of them. -/
def classOf? (W : W) (t : Ty) : Option String := match W.data t with | some d => if d.kind = .user ∧ d.shape = .struct ∧ d.made.isEmpty then some d.base else none | none => none
/-- The checks of a tuple's parts: `f` gives that of one. -/
def partsBad (f : X → Ty → Option X) (e : X) : Nat → List (String × Ty) → List X
  | _, [] => []
  | i, (_, t) :: ts => match f (.idx e (.int i)) t with | some q => q :: partsBad f e (i + 1) ts | none => partsBad f e (i + 1) ts
/-- The checks of the fields of `e`, one of the objects with the fields `fs`, that a function looks at; `f` has that of one. -/
def fieldsBad (W : W) (I : Data → List String) (f : X → Ty → Option X) (d : Data) (e : X) (fs : List (String × Ty)) : List X := (looked (I d) fs).filterMap fun (g, t) => f (.mem e (W.field g)) t
/-- Those of the fields of `e`, a `d`. -/
def insideBad (W : W) (I : Data → List String) (f : X → Ty → Option X) (d : Data) (e : X) : List X := match d.shape with
  | .union => d.ctors.filterMap fun (k, fs) => match fieldsBad W I f d e fs with | [] => none | q :: qs => some (.bin "&&" (.isA e [W.ctor d k] none) (ors q qs))
  | _ => d.ctors.flatMap fun (_, fs) => fieldsBad W I f d e fs
/-- `e`, whose fields are asked for: a type checker would take an element for a `Box` of who knows what, and complain of its fields. -/
def known (un : Bool) (d : Data) (e : X) : X := if un && !d.args.isEmpty then rt "untyped" [e] else e
/-- That `e` is no `t`. `deep`: what is in a list or a tuple is checked too, and those fields of an object that no constructor has checked
(`Data.inside`): those that `I` says. In a list or a tuple it is as a constructor has it (`Data.made`), so that no function goes through
one for more than that. `un`: `e` is in a tuple's element, of which a type checker knows no more than what is asked here. -/
def bad (W : W) (I : Data → List String) : Nat → Bool → Bool → X → Ty → Option X
  | 0, _, _, _, _ => none
  | n + 1, un, deep, e, t => match t with
    | .fn .. => some (.un "!" (.call (.id "callable") [e]))
    | .arr t =>
      if !deep then some (.un "!" (.isA e ["tuple"] none)) else
      if t = .nat then some (rt "bad_nats" [e]) else match classOf? W t with
        | some b => some (rt "bad_types" [e, .str b])
        | none => do some (rt "bad_array" [e, lam (← bad W Data.made n true deep (.id "v") t)])
    | t => match W.data t with
      | none => badOne e t
      | some d => match d.shape, d.ctors with
        | .bool, _ => badOne e t
        | .nul, cs => if d.kind = .list then match cs with
            | [_, (_, (_, u) :: _)] => if deep then do some (rt "bad_list" [e, lam (← bad W Data.made n un deep (.id "v") u)]) else some (.bin "&&" (some? e) (.un "!" (.isA e ["tuple"] none)))
            | _ => none
          else if d.kind = .map then
            if deep then match cs with
              -- (of what is in a node, but for the nodes below it)
              | [_, (_, fs)] => if d.base = "rt.Node" ∧ isNode W t fs = true then match fieldsBad W (fun _ => ["size", "key", "val"]) (bad W Data.made n true true) d (.id "v") fs with
                  | q :: qs => some (rt "bad_map" [e, lam (ors q qs), .str d.mark]) | [] => none
                else none
              | _ => none
            else some (.bin "&&" (some? e) (.un "!" (.isA e [d.base] none)))
          else match cs with
            | [_, (_, [(f, u)])] => do some (.bin "&&" (some? e) (ors (.un "!" (.isA e [d.base] none)) [← bad W I n un deep (.mem (known un d e) (W.field f)) u]))
            | _ => none
        | .opt, [_, (_, [(_, u)])] => do some (.bin "&&" (some? e) (← bad W I n un deep e u))
        | .pair, [(_, fs)] => some (ors (.un "!" (.isA e ["tuple"] none)) (.bin "!=" (.call (.id "len") [e]) (.int fs.length) :: partsBad (bad W I n un deep) e 0 fs))
        | .enum, cs => some (.un "!" (.call (.id "in") (e :: cs.map fun (k, _) => .str (W.word k))))
        | .union, cs => some (ors (.un "!" (.isA e (cs.map fun (k, _) => W.ctor d k) none)) (if deep then insideBad W I (bad W I n un true) d (known un d e) else []))
        | .struct, _ => some (ors (.un "!" (.isA e [d.base] none)) (if deep then insideBad W I (bad W I n un true) d (known un d e) else []))
        | _, _ => none

variable [JHost] {W : W} {I : Data → List String} {R : String → Prop} {M : Module} {σ : Dyn.Env} {t u : Ty} {d : Data} {w j k : J} {v a b : Val} {x y q : X} {f : String} {xs : List X} {vs : List Val}

omit [JHost] in
theorem ors_no : ∀ {qs : List X} {q}, Evals M σ q (.bool false) → (∀ q ∈ qs, Evals M σ q (.bool false)) → Evals M σ (ors q qs) (.bool false)
  | [], _, h, _ => h
  | q1 :: qs, _, h, hs => ors_no (qs := qs) (or_no h (hs q1 (.head _))) fun q2 hq => hs q2 (.tail _ hq)
omit [JHost] in
/-- With each part right, so are the parts. -/
theorem parts_no {f : X → Ty → Option X} (hx : Evals M σ x (.tup vs)) : ∀ {ts : List (String × Ty)} {js us i},
    (∀ {e t q w v}, f e t = some q → Evals M σ e v → Same W t w v → Evals M σ q (.bool false)) → SameL W (ts.map (·.2)) js us → (∀ k v, us[k]? = some v → vs[i + k]? = some v) →
    ∀ q ∈ partsBad f x i ts, Evals M σ q (.bool false)
  | [], _, _, _, _, _, _ => nofun
  | (_, t) :: ts, _, _, i, hf, .cons h1 h2, hv => by
    have rest := parts_no (f := f) hx (i := i + 1) hf h2 (fun k v h => by have := hv (k + 1) v (by simpa using h); rwa [show i + (k + 1) = i + 1 + k by omega] at this)
    have at_ : Evals M σ (.idx x (.int i)) _ := ev_index hx int_ev ((p_index _ _).trans (hv 0 _ rfl))
    unfold partsBad; split
    · rename_i q hq
      intro q' hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact hf hq at_ h1
      · exact rest _ hm
    · exact rest
omit [JHost] in
theorem strs_ev : ∀ cs : List (String × List (String × Ty)), EvalsL M σ (cs.map fun (k, _) => X.str (W.word k)) ((cs.map (W.word ·.1)).map Val.str)
  | [] => evl_nil
  | _ :: cs => evl_cons ev_str nofun (strs_ev cs)
omit [JHost] in
theorem heads_of : ∀ vs : List Val, heads (Dyn.Tree.ofItems vs) = (vs, true)
  | [] => rfl
  | v :: vs => by show heads (.tup [v, Dyn.Tree.ofItems vs]) = _; rw [heads, heads_of vs]
omit [JHost] in
theorem no_any {α} (l : List α) : bools? (l.map fun _ => Val.bool false) = some (l.map fun _ => false) := by
  induction l with | nil => rfl | cons a l ih => simp only [List.map_cons, bools?, ih, Option.map_some]
omit [JHost] in
theorem no_any' {α} (l : List α) : (l.map fun _ => false).any id = false := by induction l with | nil => rfl | cons a l ih => simp
omit [JHost] in
theorem fields_no (hE : Env0 W R M) {f : X → Ty → Option X} (hf : ∀ {x t q w v}, f x t = some q → Evals M σ x v → Same W t w v → Evals M σ q (.bool false))
    (hx : Evals M σ x v) (hd : W.data t = some d) {k fs js vs cl} (hm : (k, fs) ∈ d.ctors) (sv : SameL W (fs.map (·.2)) js vs) (e : v = .data cl ((fs.map (W.field ·.1)).zip vs)) :
    ∀ q ∈ fieldsBad W I f d x fs, Evals M σ q (.bool false) := by
  intro q hq
  obtain ⟨⟨g, u⟩, hg, hq⟩ := List.mem_filterMap.1 hq
  obtain ⟨j, z, hl, s⟩ := looked_at (W.fine hE.types hd) hm sv hg
  exact hf hq (ev_field hx (by subst e; exact hl)) s
omit [JHost] in
/-- No check of its fields refuses an object. -/
theorem inside_no (hE : Env0 W R M) {f : X → Ty → Option X} (hf : ∀ {x t q w v}, f x t = some q → Evals M σ x v → Same W t w v → Evals M σ q (.bool false))
    (hx : Evals M σ x v) (hv : Same W t w v) (hd : W.data t = some d) (hs : d.shape = .struct ∨ d.shape = .union) : ∀ q ∈ insideBad W I f d x, Evals M σ q (.bool false) := by
  have F := W.fine hE.types hd
  have fields : ∀ {k fs js vs cl}, (k, fs) ∈ d.ctors → SameL W (fs.map (·.2)) js vs → v = .data cl ((fs.map (W.field ·.1)).zip vs) → ∀ q ∈ fieldsBad W I f d x fs, Evals M σ q (.bool false) := by
    intro k fs js vs cl hm sv e q hq
    obtain ⟨⟨g, u⟩, hg, hq⟩ := List.mem_filterMap.1 hq
    obtain ⟨j, z, hl, s⟩ := looked_at F hm sv hg
    exact hf hq (ev_field hx (by subst e; exact hl)) s
  intro q hq
  unfold insideBad at hq
  rcases hs with hs | hs
  · obtain ⟨k, fs, js, vs, hct, sv, _, e⟩ := same_struct hE.types hv hd hs
    rw [hs, hct] at hq; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hq
    exact fields (by rw [hct]; exact .head _) sv e q hq
  · obtain ⟨k, fs, js, vs, hl, sv, _, e, _⟩ := same_union hE.types hv hd hs
    rw [hs] at hq
    obtain ⟨⟨k', fs'⟩, hm, hq⟩ := List.mem_filterMap.1 hq
    dsimp only at hq
    split at hq <;> cases hq
    rename_i q0 qs hqs
    have ht : Evals M σ (.isA x [W.ctor d k'] none) (.bool (decide (k = k'))) := by
      have := ev_is (ts := [W.ctor d k']) hx
      rwa [e, List.any_cons, List.any_nil, Bool.or_false, is_ctor hE hd hs (mem_lookup hl) (List.mem_map_of_mem (f := (·.1)) hm)] at this
    refine ev_and ht (fun ek => ?_) fun _ => rfl
    have ek := of_decide_eq_true ek; subst ek
    have := lookup_of_mem F.ctors hm; rw [hl] at this; cases this
    have all := fields hm sv e; rw [hqs] at all
    exact ors_no (all _ (.head _)) fun q hq => all q (.tail _ hq)
omit [JHost] in
theorem bad_no (hE : Env0 W R M) : ∀ {n I un deep x t q σ w v}, bad W I n un deep x t = some q → Free σ → Evals M σ x v → Same W t w v → Evals M σ q (.bool false)
  | 0, _, _, _, _, _, _, _, _, _, h, _, _, _ => by cases h
  | n + 1, I, un, deep, x, t, q, σ, w, v, h, hc, hx, hv => by
    have ih := @bad_no hE n
    have args : EvalsL M σ [x] [v] := evl_cons hx (not_dots hx) evl_nil
    unfold bad at h; split at h
    · -- a function
      cases h
      have : ∃ k, v = .fn k := by cases hv <;> first | exact ⟨_, rfl⟩ | (simp_all [Dyn.W.nullable, Dyn.W.data]; done)
      obtain ⟨k, rfl⟩ := this
      exact ev_un (v := .bool true) (hE.call hc (by decide) args rfl) rfl
    · -- a tuple
      obtain ⟨js, vs, rfl, rfl, sv⟩ := same_arr hv
      split at h
      · cases h; exact isn_ok hx rfl
      · split at h
        · rename_i e; subst e; cases h
          refine hE.call hc (by decide) args ?_
          have : vs.all isNat = true := List.all_eq_true.2 fun v hv => by
            obtain ⟨_, s⟩ := alls_mem sv v hv; obtain ⟨n, rfl, rfl⟩ := same_nat s; exact decide_eq_true (Int.natCast_nonneg n)
          exact congrArg (fun b => some (Val.bool !b)) this
        · split at h
          · rename_i b hb; cases h
            refine hE.call hc (by decide) (evl_cons hx (not_dots hx) (evl_cons ev_str nofun evl_nil)) ?_
            have : vs.all (typeIs · b) = true := by
              unfold classOf? at hb; split at hb
              · rename_i d hd; split at hb <;> cases hb
                rename_i hk
                refine List.all_eq_true.2 fun v hv => ?_
                obtain ⟨_, s⟩ := alls_mem sv v hv
                obtain ⟨_, _, _, _, hct, sf, _, rfl⟩ := same_struct hE.types s hd hk.2.1
                have := hE.named _ (hE.there (.struct hd hk.2.1 hct))
                simp only [typeIs, this, beq_self_eq_true, Bool.not_false, Bool.and_self]
              · cases hb
            exact congrArg (fun b => some (Val.bool !b)) this
          · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
            obtain ⟨q, hq, rfl⟩ := h
            refine ev_with hx (us := vs) rfl (maps_all (f := fun _ => .bool false) fun u hu => ?_) ?_
            · obtain ⟨_, s⟩ := alls_mem sv u hu; exact ih hq (hc.add (by decide)) (ev_var look_cons_eq (same_held s)) s
            · show (bools? _).bind _ = _
              rw [no_any, Option.bind_some]; simp only [no_any', Bool.or_false]; rfl
    · split at h
      · exact one_ok hE hc h hx hv
      · rename_i d hd
        have F := W.fine hE.types hd
        have opt : ∀ {q}, (v ≠ .nil → Evals M σ q (.bool false)) → Evals M σ (.bin "&&" (some? x) q) (.bool false) := fun {q} hq => by
          have h1 : Evals M σ (some? x) (.bool !(isNil v)) := ev_un (ev_null hx) rfl
          refine ev_and h1 (fun h => hq fun e => by subst e; cases h) fun _ => rfl
        have inside : d.shape = .struct ∨ d.shape = .union → ∀ q ∈ (if deep then insideBad W I (bad W I n un true) d (known un d x) else []), Evals M σ q (.bool false) := fun hs => by
          split
          · have hk : Evals M σ (known un d x) v := by unfold known; split; exact hE.call hc (by decide) args rfl; exact hx
            exact inside_no hE (fun h hx hs => ih h hc hx hs) hk hv hd hs
          · nofun
        split at h
        · exact one_ok hE hc h hx hv
        · rename_i _ _ hsh
          split at h
          · rename_i hk
            obtain ⟨n0, k0, u0, hc0⟩ := (F.list hk).2
            split at h
            · rename_i u _ hct
              rw [hc0] at hct; cases hct
              obtain ⟨js, vs, _, rfl, sv⟩ := list_each hE.types hd hk hc0 hv
              split at h
              · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
                obtain ⟨q, hq, rfl⟩ := h
                refine ev_with hx (us := vs) (by show some (heads _).1 = _; rw [heads_of]) (maps_all (f := fun _ => .bool false) fun u hu => ?_) ?_
                · obtain ⟨_, s⟩ := alls_mem sv u hu; exact ih hq (hc.add (by decide)) (ev_var look_cons_eq (same_held s)) s
                · show (bools? _).bind _ = _
                  rw [no_any, Option.bind_some]; simp only [no_any', heads_of]; rfl
              · cases h
                refine opt fun hn => isn_ok hx ?_
                cases vs with
                | nil => exact absurd rfl hn
                | cons v vs => rfl
            · cases h
          · rename_i hk
            have is : v ≠ .nil → Evals M σ (.un "!" (.isA x [d.base] none)) (.bool false) := fun hn => isn_ok hx (by
              rcases same_boxed hE.types hv hd ⟨hsh, hk⟩ with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl, _⟩
              · exact absurd rfl hn
              · simp [isOf])
            split at h
            · split at h
              · split at h
                · rename_i fs hct
                  split at h
                  · rename_i hn
                    split at h
                    · rename_i q0 qs hqs; cases h
                      obtain ⟨us, hu, all⟩ := nodes_same hE.types hd ⟨hsh, hk⟩ hct hn.2 _ (Nat.lt_succ_self _) hv
                      refine ev_with hx (us := us) (by show some (nodes _ _).1 = _; rw [← hn.1, hu]) (maps_all (f := fun _ => .bool false) fun u hm => ?_) ?_
                      · obtain ⟨_, s, no⟩ := all u hm
                        rcases same_boxed hE.types s hd ⟨hsh, hk⟩ with ⟨_, rfl⟩ | ⟨_, _, _, _, _, hct', _, rfl, sv⟩
                        · exact absurd rfl no
                        · rw [hct] at hct'; cases hct'
                          have := fields_no (I := fun _ => ["size", "key", "val"]) (f := bad W Data.made n true true) hE (σ := ("v", _) :: σ) (fun h hx hs => ih h (hc.add (y := "v") (by decide)) hx hs) (ev_var look_cons_eq (same_held s)) hd (by rw [hct]; exact .tail _ (.head _)) sv rfl
                          rw [hqs] at this
                          exact ors_no (this _ (.head _)) fun q hq => this q (.tail _ hq)
                      · show (bools? _).bind _ = _
                        rw [no_any, Option.bind_some]; rw [← hn.1]; simp only [no_any', hu]; rfl
                    · cases h
                  · cases h
                · cases h
              · cases h; exact opt is
            · split at h
              · rename_i f u hct
                simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
                obtain ⟨q, hq, rfl⟩ := h
                refine opt fun hn => ors_no (is hn) fun q' hq' => ?_
                obtain rfl := List.mem_singleton.1 hq'
                have hk' : Evals M σ (known un d x) v := by unfold known; split; exact hE.call hc (by decide) args rfl; exact hx
                rcases same_boxed hE.types hv hd ⟨hsh, hk⟩ with ⟨_, rfl⟩ | ⟨_, _, _, _, _, hct', _, rfl, sv⟩
                · exact absurd rfl hn
                · rw [hct] at hct'; cases hct'
                  obtain _ | ⟨h1, _ | _⟩ := sv
                  exact ih hq hc (ev_field hk' (show List.lookup (W.field f) [(W.field f, _)] = _ from look_cons_eq)) h1
              · cases h
        · rename_i u hsh hct
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
          obtain ⟨q, hq, rfl⟩ := h
          refine opt fun hn => ?_
          rcases same_opt hE.types hv hd hsh hct with ⟨_, rfl⟩ | ⟨_, s⟩
          · exact absurd rfl hn
          · exact ih hq hc hx s
        · rename_i k0 fs hsh hct; cases h
          obtain ⟨_, f1, f2, js, vs, hct', sf, _, rfl⟩ := same_pair hE.types hv hd hsh
          rw [hct] at hct'; cases hct'
          have hl := SameL.length sf
          refine ors_no (isn_ok hx rfl) fun q hq => ?_
          rcases List.mem_cons.1 hq with rfl | hq
          · refine ev_op ⟨by decide, by decide⟩ (hE.call hc (by decide) args rfl) int_ev ?_
            show some (Val.bool _) = _
            have := hl.1.trans hl.2; simp at this
            simp [← this]
          · exact parts_no (ts := [f1, f2]) hx (fun hq he hv => ih hq hc he hv) sf (fun k v h => by simpa using h) q hq
        · rename_i _ _ hsh; cases h
          obtain ⟨s, hs, _, rfl⟩ := same_enum hE.types hv hd hsh
          refine ev_un (v := .bool true) (hE.call hc (by decide) (evl_cons hx (not_dots hx) (strs_ev _)) ?_) rfl
          show (strs? _).map _ = _
          rw [strs_ok]
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hs
          exact congrArg (fun b => some (Val.bool b)) (List.contains_iff_mem.2 (List.mem_map_of_mem (f := (W.word ·.1)) hp))
        · rename_i _ _ hsh; cases h
          obtain ⟨k, fs, _, _, hl, _, _, rfl, _⟩ := same_union hE.types hv hd hsh
          refine ors_no (isn_ok hx (List.any_eq_true.2 ⟨W.ctor d k, ?_, by simp [isOf]⟩)) (inside (.inr hsh))
          exact List.mem_map_of_mem (f := fun p : String × List (String × Ty) => W.ctor d p.1) (lookup_mem hl)
        · rename_i _ _ hsh; cases h
          obtain ⟨_, _, _, _, _, _, _, rfl⟩ := same_struct hE.types hv hd hsh
          exact ors_no (isn_ok hx (by simp [isOf])) (inside (.inl hsh))
        · cases h
end Leanto.Backend.Python.Tree
