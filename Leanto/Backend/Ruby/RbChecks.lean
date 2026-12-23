import Leanto.Backend.Ruby.RbLaws
/-!
# What a method of the files and a class refuse

The checks of what other code passes in: `chk` is one, an expression that gives what it is given or raises. A value of its type it
gives back (`chk_ok`), so that no check refuses what the theorem is about. That a check refuses all that it should is not said here.
-/
namespace Leanto.Backend.Ruby.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Check.Read hiding Lang
open Leanto.Backend.Tree Leanto.Backend.Dyn Leanto.Backend.Dyn.Tree Leanto.Backend.Ruby.Model
attribute [local instance] rbLang rbDy rbHold

def lam (q : X) : X := .obj "lambda" [("v", q)]
/-- The class, or module, of an array's elements, where that is all that is asked of them. -/
def classOf? (W : W) (t : Ty) : Option String := match W.data t with | some d => if d.kind = .user ∧ (d.shape = .struct ∨ d.shape = .union) then some d.base else none | none => none
/-- `e`, checked to be a `t`. `deep`: what is in a list or an array is checked too. (What an object holds was checked when it was made.) -/
def chk (W : W) (place : String) : Nat → Bool → X → Ty → Option X
  | 0, _, _, _ => none
  | n + 1, deep, e, t => match t with
    | .fn .. => some (rt "is" [e, .cls "::Proc", .str place])
    | .arr t =>
      if !deep then some (rt "is" [e, .cls "::Array", .str place]) else
      if t = .nat then some (rt "nats" [e, .str place]) else match classOf? W t with
        | some b => some (rt "all" [e, .cls b, .str place])
        | none => do some (rt "array_of" [e, lam (← chk W place n deep (.id "v") t), .str place])
    | t => match W.data t with
      | none => checkOne place e t
      | some d => match d.shape, d.ctors with
        | .bool, _ => checkOne place e t
        | .nul, cs => if d.kind = .list then match cs with
            | [_, (_, (_, u) :: _)] => if deep then do some (rt "list_of" [e, lam (← chk W place n deep (.id "v") u), .str place]) else some (rt "optional" [e, .cls "Rt::Cons", .str place])
            | _ => none
          else some (rt "optional" [e, .cls d.base, .str place])
        | .opt, [_, (_, [(_, u)])] => do some (.cond (.isNull e) (.id "nil") (← chk W place n deep e u))
        | .pair, [(_, [(_, t), (_, u)])] => do some (rt "pair" [e, lam (.arr [← chk W place n deep (.idx (.id "v") (.int 0)) t, ← chk W place n deep (.idx (.id "v") (.int 1)) u]), .str place])
        | .enum, cs => some (rt "one_of" [e, .arr (cs.map fun (k, _) => .sym (W.word k)), .str place])
        | .union, _ | .struct, _ => some (rt "is" [e, .cls d.base, .str place])
        | _, _ => none

variable [JHost] {W : W} {R : String → Prop} {M : Module} {σ : Dyn.Env} {t u : Ty} {d : Data} {w j k : J} {v a b : Val} {x y q : X} {f : String} {xs : List X} {vs : List Val}

omit [JHost] in
theorem syms_ev : ∀ cs : List (String × List (String × Ty)), EvalsL M σ (cs.map fun (k, _) => X.sym (W.word k)) ((cs.map (W.word ·.1)).map Val.sym)
  | [] => evl_nil
  | _ :: cs => evl_cons ev_sym nofun (syms_ev cs)
theorem syms_ok : ∀ ns : List String, syms? (ns.map Val.sym) = some ns
  | [] => rfl
  | n :: ns => by rw [List.map_cons, syms?, syms_ok ns]; rfl
omit [JHost] in
theorem is_self {c : String} {fs} : isOf M (.data c fs) c = true := by simp [isOf]
/-- A check of a class. -/
theorem is_ok (hE : Env0 W R M) (hc : Free σ) {c p} (hx : Evals M σ x v) (h : isOf M v c = true) : Evals M σ (rt "is" [x, .cls c, .str p]) v :=
  fn_free hE hc (by decide) (evl_cons hx (not_dots hx) (evl_cons ev_cls nofun (evl_cons ev_str nofun evl_nil))) (pass_ok h)
theorem opt_ok (hE : Env0 W R M) (hc : Free σ) {c p} (hx : Evals M σ x v) (h : v = .nil ∨ isOf M v c = true) : Evals M σ (rt "optional" [x, .cls c, .str p]) v :=
  fn_free hE hc (by decide) (evl_cons hx (not_dots hx) (evl_cons ev_cls nofun (evl_cons ev_str nofun evl_nil))) (pass_ok (by
    rcases h with rfl | h
    · rfl
    · rw [h, Bool.or_true]))
/-- An object of a user's type is of its class, or its module. -/
theorem user_is (hE : Env0 W R M) (hv : Same W t w v) (hd : W.data t = some d) (h : d.shape = .struct ∨ d.shape = .union) : isOf M v d.base = true := by
  rcases h with h | h
  · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := same_struct hE.types hv hd h; exact is_self
  · obtain ⟨k, fs, _, _, hl, _, _, rfl, _⟩ := same_union hE.types hv hd h
    obtain ⟨_, c, hc, hk⟩ := hE.kinds hd h (mem_lookup hl)
    simp [isOf, hc, hk]
theorem chk_ok (hE : Env0 W R M) : ∀ {p n deep x t q σ w v}, chk W p n deep x t = some q → Free σ → Evals M σ x v → Same W t w v → Evals M σ q v
  | _, 0, _, _, _, _, _, _, _, h, _, _, _ => by cases h
  | p, n + 1, deep, x, t, q, σ, w, v, h, hc, hx, hv => by
    have ih := @chk_ok hE p n
    unfold chk at h; split at h
    · -- a function
      cases h
      have : ∃ k, v = .fn k := by cases hv <;> first | exact ⟨_, rfl⟩ | (simp_all [Dyn.W.nullable, Dyn.W.data]; done)
      obtain ⟨k, rfl⟩ := this
      exact is_ok hE hc hx rfl
    · -- an array
      obtain ⟨js, vs, rfl, rfl, sv⟩ := same_arr hv
      split at h
      · cases h; exact is_ok hE hc hx rfl
      · split at h
        · rename_i e; subst e; cases h
          refine fn_free hE hc (by decide) (evl_cons hx (not_dots hx) (evl_cons ev_str nofun evl_nil)) (pass_ok ?_)
          exact List.all_eq_true.2 fun v hv => by
            obtain ⟨_, s⟩ := alls_mem sv v hv; obtain ⟨n, rfl, rfl⟩ := same_nat s; exact decide_eq_true (Int.natCast_nonneg n)
        · split at h
          · rename_i b hb; cases h
            refine fn_free hE hc (by decide) (evl_cons hx (not_dots hx) (evl_cons ev_cls nofun (evl_cons ev_str nofun evl_nil))) (pass_ok ?_)
            unfold classOf? at hb; split at hb
            · rename_i d hd; split at hb <;> cases hb
              rename_i hk
              refine List.all_eq_true.2 fun v hv => ?_
              obtain ⟨_, s⟩ := alls_mem sv v hv
              exact user_is hE s hd hk.2
            · cases hb
          · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
            obtain ⟨q, hq, rfl⟩ := h
            refine ev_with hx (us := vs) rfl (maps_all (f := id) fun u hu => ?_) rfl
            obtain ⟨_, s⟩ := alls_mem sv u hu; exact ih hq (free_v hc) (ev_var look_cons_eq (same_held s)) s
    · split at h
      · exact one_ok hE hc h hx hv
      · rename_i d hd
        have F := W.fine hE.types hd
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
                refine ev_with hx (us := vs) (items_of vs) (maps_all (f := id) fun u hu => ?_) rfl
                obtain ⟨_, s⟩ := alls_mem sv u hu; exact ih hq (free_v hc) (ev_var look_cons_eq (same_held s)) s
              · cases h
                refine opt_ok hE hc hx ?_
                cases vs with
                | nil => exact .inl rfl
                | cons v vs => exact .inr is_self
            · cases h
          · rename_i hk; cases h
            refine opt_ok hE hc hx ?_
            rcases same_boxed hE.types hv hd ⟨hsh, hk⟩ with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl, _⟩
            · exact .inl rfl
            · exact .inr is_self
        · rename_i u hsh hct
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
          obtain ⟨q, hq, rfl⟩ := h
          rcases same_opt hE.types hv hd hsh hct with ⟨_, rfl⟩ | ⟨hn, s⟩
          · exact ev_cond (t := true) (ev_null hx) (ev_name (hc _ (by decide)) rfl)
          · refine ev_cond (t := false) (by have := ev_null hx; rwa [show isNil v = false by cases v <;> first | rfl | exact absurd ((same_nil_iff s).1.1 rfl) hn] at this) (ih hq hc hx s)
        · rename_i _ _ t u hsh hct
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
          obtain ⟨q1, h1, q2, h2, rfl⟩ := h
          obtain ⟨_, f1, f2, js, vs, hct', sf, _, rfl⟩ := same_pair hE.types hv hd hsh
          rw [hct] at hct'; cases hct'
          cases sf with | cons s1 sf => cases sf with | cons s2 sf => cases sf with | nil =>
          rename_i j1 v1 j2 v2 _
          have at_ : ∀ (us : List Val) (i : Nat) z, us[i]? = some z → Evals M (("v", Val.tup us) :: σ) (.idx (.id "v") (.int i)) z := fun us i z hz =>
            ev_index (ev_var look_cons_eq rfl) int_ev ((p_index _ _).trans hz)
          refine ev_with hx (us := [_]) rfl (maps_all (f := id) fun u hu => ?_) rfl
          cases List.mem_singleton.1 hu
          have e1 := ih h1 (free_v hc) (at_ [v1, v2] 0 _ rfl) s1
          have e2 := ih h2 (free_v hc) (at_ [v1, v2] 1 _ rfl) s2
          exact ev_arr (evl_cons e1 (not_dots e1) (evl_cons e2 (not_dots e2) evl_nil))
        · rename_i _ _ hsh; cases h
          obtain ⟨s, hs, _, rfl⟩ := same_enum hE.types hv hd hsh
          refine fn_free hE hc (by decide) (evl_cons hx (not_dots hx) (evl_cons (ev_arr (syms_ev _)) nofun (evl_cons ev_str nofun evl_nil))) ?_
          show (syms? _).bind _ = _
          rw [syms_ok]
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hs
          exact pass_ok (List.contains_iff_mem.2 (List.mem_map_of_mem (f := (W.word ·.1)) hp))
        · rename_i _ _ hsh; cases h; exact is_ok hE hc hx (user_is hE hv hd (.inr hsh))
        · rename_i _ _ hsh; cases h; exact is_ok hE hc hx (user_is hE hv hd (.inl hsh))
        · cases h
end Leanto.Backend.Ruby.Tree
