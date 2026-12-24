import Leanto.Backend.TypeScript.Checks
import Leanto.Backend.TypeScript.HostProof
import Leanto.Backend.TypeScript.SwitchProof
import Leanto.Verification.ToJS
/-!
# The checks of what a caller passes let through what they should

`Checked.passes`: a value that holds one of Lean's is let through. So a function that asks this of its arguments, and else throws, gives
what the one that it calls gives. (That other values are refused is for the tests to say: nothing is promised of them.)
-/
namespace Leanto.Backend.TypeScript
open Leanto.Core Leanto.Verification Correctness.Runtime
attribute [local instance] jsLang
attribute [local instance high] Names.dec

structure Checked (D : Types) (T : Checkers) (M : Module) : Prop where
  rt : M.rt = TypeScript.rt
  shapes : ∀ {l d}, D.lookup l = some d → ToJS.okShape D d = true
  array : find M.own "Array" = none ∧ M.files.lookup "Array" = none
  own : ∀ p ∈ T, ∃ g b, find M.own p.2 = some g ∧ g.params = ["_v"] ∧ checkBody D T p.1 = some b ∧ g.body = b ∧ g.ok M = true ∧ p.2 ≠ "_v" ∧ p.2 ≠ "_i"

/-- No variable has the name of what the checks use. -/
def Apart (T : Checkers) (ρ : Env) : Prop := ρ.lookup "rt" = none ∧ ρ.lookup "Array" = none ∧ ∀ p ∈ T, ρ.lookup p.2 = none

variable {D : Types} {T : Checkers} {M : Module}

theorem rt_call {ρ c e u} (hM : M.rt = TypeScript.rt) (hρ : ρ.lookup "rt" = none) (he : Evals M ρ e u) (h : Calls (rtModule M.host) c [u] (.bool true)) :
    Evals M ρ (.call (.mem (.id "rt") c) [e]) (.bool true) :=
  ev_rt (g := c) (by simp only [callee, hρ, ite_true]) (evs_cons he evs_nil) (by rw [hM]; exact h)

/-- The functions of rt.ts let through what is of their type. -/
theorem rt_passes [JHost] {t c v w u} (hc : rtCheck t = some c) (hr : Rep D t v w) (s : Same w u) {h} : Calls (rtModule h) c [u] (.bool true) := by
  unfold rtCheck at hc
  split at hc
  · cases hc; obtain ⟨n, _, rfl⟩ := ToJS.rep_nat_js hr; cases s; exact isNat_rt n
  · cases hc; obtain ⟨n, _, rfl⟩ := ToJS.rep_int_js hr; cases s; exact isInt_rt n
  · cases hc; cases hr; cases s; exact isStr_rt _
  · cases hc; cases hr; cases s; exact isChar_rt _ ‹_›
  · cases hc; obtain ⟨n, _, hn, rfl⟩ := ToJS.rep_u_js hr; cases s; exact isU8_rt n hn
  · cases hc; obtain ⟨n, _, hn, rfl⟩ := ToJS.rep_u_js hr; cases s; exact isU16_rt n hn
  · cases hc; obtain ⟨n, _, hn, rfl⟩ := ToJS.rep_u_js hr; cases s; exact isU32_rt n hn
  · cases hc; obtain ⟨n, _, hn, rfl⟩ := ToJS.rep_u_js hr; cases s; exact isU64_rt n hn
  · split at hc <;> cases hc
    rename_i l hl; subst hl
    cases hr with | data hd _ _ =>
      simp only [Types.get, ite_true, Option.some.injEq] at hd; subst hd
      simp only [boolDef, build] at s; cases s; exact isBool_rt _
  · cases hc

/-! ### `&&` and `||` -/

theorem ev_ands {ρ} {xs : List X} {a} (h : Evals M ρ a (.bool true)) (hs : ∀ x ∈ xs, Evals M ρ x (.bool true)) : Evals M ρ (ands a xs) (.bool true) := by
  unfold ands
  induction xs generalizing a with
  | nil => exact h
  | cons x xs ih => exact ih (ev_andT h (hs _ (.head _))) fun x hx => hs x (.tail _ hx)
theorem ev_andsF {ρ} {xs : List X} {a} (h : Evals M ρ a (.bool false)) : Evals M ρ (ands a xs) (.bool false) := by
  unfold ands
  induction xs generalizing a with
  | nil => exact h
  | cons x xs ih => exact ih (ev_andF h)
theorem ev_orsT {ρ} {xs : List X} {a} (h : Evals M ρ a (.bool true)) : Evals M ρ (xs.foldl (.bin "||") a) (.bool true) := by
  induction xs generalizing a with
  | nil => exact h
  | cons x xs ih => exact ih (ev_orT h)
/-- The `k`-th is true, and those before it are false. -/
theorem ev_ors {ρ} : ∀ {xs : List X} {k : Nat} {x}, xs[k]? = some x → Evals M ρ x (.bool true) → (∀ j y, j < k → xs[j]? = some y → Evals M ρ y (.bool false)) →
    Evals M ρ (ors xs) (.bool true) := by
  intro xs k x hk hx hs
  have go : ∀ (xs : List X) (k : Nat) (a : X), xs[k]? = some x → Evals M ρ a (.bool false) → (∀ j y, j < k → xs[j]? = some y → Evals M ρ y (.bool false)) →
      Evals M ρ (xs.foldl (.bin "||") a) (.bool true) := by
    intro xs
    induction xs with
    | nil => intro k a h; cases h
    | cons y xs ih =>
      intro k a h ha hs
      cases k with
      | zero => cases h; exact ev_orsT (a := .bin "||" a x) (ev_orF ha hx)
      | succ k => exact ih k _ h (ev_orF ha (hs 0 y (Nat.succ_pos _) rfl)) fun j z hj hz => hs (j + 1) z (Nat.succ_lt_succ hj) hz
  cases xs with
  | nil => cases hk
  | cons a xs =>
    cases k with
    | zero => cases hk; exact ev_orsT hx
    | succ k => exact go xs k a hk (hs 0 a (Nat.succ_pos _) rfl) fun j z hj hz => hs (j + 1) z (Nat.succ_lt_succ hj) hz

theorem str_eq {ρ e} {a c : String} (h : Evals M ρ e (.str (TSString.enc a.toList))) : Evals M ρ (.bin "===" e (.str c)) (.bool (decide (a = c))) :=
  ev_op h ev_str (by
    have : (TSString.enc a.toList = TSString.enc c.toList) ↔ a = c := ⟨fun h => String.toList_inj.1 (enc_inj h), fun h => by rw [h]⟩
    simp only [binop, strictEq, Res.bind, ite_true, this]) (by decide) (by decide)
theorem ev_isObj {ρ u} (hv : ρ.lookup "_v" = some u) (h : u.type = "object") : Evals M ρ isObj (.bool true) := is_type hv h (by decide)
theorem ev_notNull {ρ u} (hv : ρ.lookup "_v" = some u) (h : u ≠ .null) : Evals M ρ notNull (.bool true) :=
  ev_op (ev_id hv) ev_null (by cases u <;> first | exact absurd rfl h | rfl) (by decide) (by decide)
theorem ev_eqNull {ρ u} (hv : ρ.lookup "_v" = some u) (h : u ≠ .null) : Evals M ρ eqNull (.bool false) :=
  ev_op (ev_id hv) ev_null (by cases u <;> first | exact absurd rfl h | rfl) (by decide) (by decide)
theorem ev_vNull {ρ} (hv : ρ.lookup "_v" = some .null) : Evals M ρ eqNull (.bool true) := ev_op (ev_id hv) ev_null rfl (by decide) (by decide)
theorem ev_isArr {ρ xs} (H : Checked D T M) (hρ : ρ.lookup "Array" = none) (hv : ρ.lookup "_v" = some (.arr xs)) : Evals M ρ isArr (.bool true) :=
  ev_static (m := "Array") (g := "isArray") (by simp only [callee, hρ, H.array.1, H.array.2, Option.isSome_none, Bool.false_eq_true, ite_false]; rfl)
    (evs_cons (ev_id hv) evs_nil) (gives_eq (by simp [static]))

/-! ### Values -/

variable [JHost]

/-- What `t`'s values are let through by, at any code that gives one: what is to be shown of those smaller than `n`. -/
def Below (D : Types) (T : Checkers) (M : Module) (n : Nat) : Prop :=
  ∀ {t v w u}, sizeOf v < n → Rep D t v w → Same w u → ∀ {e q ρ}, ask T t e = some q → Apart T ρ → Evals M ρ e u → Evals M ρ q (.bool true)

theorem fields_pass {n ρ} (B : Below D T M n) (hρ : Apart T ρ) {e : X} {gs} (he : Evals M ρ e (.obj gs)) :
    ∀ {fs : List (String × Ty)} {vs js us qs}, RepL D (fs.map (·.2)) vs js → SameAll js us → (∀ v ∈ vs, sizeOf v < n) → asks T e fs = some qs →
      (∀ p ∈ (fs.map (·.1)).zip us, gs.lookup p.1 = some p.2) → ∀ q ∈ qs, Evals M ρ q (.bool true) := by
  intro fs
  induction fs with
  | nil => intro vs js us qs _ _ _ h _; cases h; nofun
  | cons f fs ih =>
    obtain ⟨f, t⟩ := f
    intro vs js us qs hr hs hn h hl
    cases hr with | cons r rs => cases hs with | cons s ss =>
    simp only [asks] at h
    split at h <;> cases h
    rename_i a as ha has
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact B (hn _ (.head _)) r s ha hρ (ev_mem he (by have := hl (f, _) (.head _); simp only [member, this, Res.of]; exact gives_ok))
    · exact ih rs ss (fun v hv => hn v (.tail _ hv)) has (fun p hp => hl p (.tail _ hp)) q hq

omit [JHost] in
theorem asks_ctors {e : X} : ∀ {cs : List (String × List (String × Ty))} {qs}, askCtors T e cs = some qs → ∀ {k : Nat} {c fs}, cs[k]? = some (c, fs) →
    ∃ as, asks T e fs = some as ∧ qs[k]? = some (ands (.bin "===" (.mem e "tag") (.str c)) as) := by
  intro cs
  induction cs with
  | nil => intro _ _ k _ _ h; cases h
  | cons c cs ih =>
    intro qs h k c' fs' hk
    simp only [askCtors] at h
    split at h <;> cases h
    rename_i as r ha hr
    cases k with
    | zero => cases hk; exact ⟨as, ha, rfl⟩
    | succ k => exact ih hr hk
omit [JHost] in
theorem ctors_length {e : X} : ∀ {cs : List (String × List (String × Ty))} {qs}, askCtors T e cs = some qs → qs.length = cs.length := by
  intro cs
  induction cs with
  | nil => intro _ h; cases h; rfl
  | cons c cs ih => intro qs h; simp only [askCtors] at h; split at h <;> cases h; rename_i _ hr; simp [ih hr]

omit [JHost] in
theorem zip_look {gs : List String} {us : List Val} (hn : gs.Nodup) : ∀ p ∈ gs.zip us, (gs.zip us).lookup p.1 = some p.2 := by
  induction gs generalizing us with
  | nil => simp
  | cons g gs ih =>
    cases us with
    | nil => simp
    | cons u us =>
      intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · simp
      · have : p.1 ≠ g := fun e => (List.nodup_cons.1 hn).1 (e ▸ (List.of_mem_zip (a := p.1) (b := p.2) hp).1)
        rw [List.zip_cons_cons, List.lookup_cons, beq_eq_false_iff_ne.2 this]; exact ih (List.nodup_cons.1 hn).2 p hp
omit [JHost] in
theorem sameF_zip {gs : List String} {js gv} (h : SameF (gs.zip js) gv) (hl : js.length = gs.length) : ∃ us, SameAll js us ∧ gv = gs.zip us := by
  induction gs generalizing js gv with
  | nil => cases js with | nil => cases h; exact ⟨[], .nil, rfl⟩ | cons => cases hl
  | cons g gs ih => cases js with
    | nil => cases hl
    | cons j js => cases h with | cons s h => obtain ⟨us, h1, h2⟩ := ih h (by simpa using hl); exact ⟨_ :: us, .cons s h1, by rw [h2]; rfl⟩

omit [JHost] in
theorem apart_one (H : Checked D T M) (u : Val) : Apart T [("_v", u)] := by
  refine ⟨rfl, rfl, fun p hp => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, h, _⟩ := H.own p hp
  simp [List.lookup, beq_eq_false_iff_ne.2 h]
omit [JHost] in
theorem apart_two (H : Checked D T M) (i u : Val) : Apart T [("_i", i), ("_v", u)] := by
  refine ⟨rfl, rfl, fun p hp => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, h, h'⟩ := H.own p hp
  simp [List.lookup, beq_eq_false_iff_ne.2 h, beq_eq_false_iff_ne.2 h']

omit [JHost] in
theorem size_mem {v : V} {vs : List V} {k} (h : v ∈ vs) : sizeOf v < sizeOf (V.con k vs) := by
  have := List.sizeOf_lt_of_mem h; simp only [V.con.sizeOf_spec]; omega
omit [JHost] in
theorem size_arr {v : V} {vs : List V} (h : v ∈ vs) : sizeOf v < sizeOf (V.arr vs) := by
  have := List.sizeOf_lt_of_mem h; simp only [V.arr.sizeOf_spec]; omega

/-- An array. -/
theorem array_passes (H : Checked D T M) {a xs js us q} (B : Below D T M (sizeOf (V.arr xs))) (hr : RepL D (List.replicate xs.length a) xs js) (hs : SameAll js us)
    (hq : ask T a (.idx vX (.id "_i")) = some q) :
    Runs M [("_v", .arr us)] [.ifS (.not isArr) [.ret (.bool false)] none, .letE "_i" (.num 0 false),
      .whileS (.bin "<" (.id "_i") (.mem vX "length")) [.ifS (.not q) [.ret (.bool false)] none, .set "_i" (.bin "+" (.id "_i") (.num 1 false))], .ret (.bool true)]
      (.ret (.bool true)) := by
  refine runs_ifF (ev_not (b := true) (ev_isArr H rfl rfl)) (runs_let (ev_num rfl) ?_)
  by_cases hl : us.length ≤ maxLen
  case neg =>
    exact runs_while_long fun _ => ev_op_long (by decide) (by decide) (ev_id rfl) fun _ =>
      ev_mem (ev_id rfl) (by simp only [member, length, ite_true, hl, ite_false]; exact .inr rfl)
  suffices ∀ (k i : Nat), i + k = us.length → Runs M [("_i", .num i), ("_v", .arr us)] _ (.ret (.bool true)) from this us.length 0 (by omega)
  intro k
  induction k with
  | zero =>
    intro i e
    exact runs_done (ev_op (ev_id rfl) (ev_size rfl) (by rw [num_lt, decide_eq_false (by omega)]) (by decide) (by decide)) (runs_ret ev_bool)
  | succ k ih =>
    intro i e
    have hi : i < us.length := by omega
    have hj : i < js.length := by rw [hs.length]; exact hi
    have hx : i < xs.length := by rw [hr.length.2]; exact hj
    obtain ⟨v, j, hv, hj', r⟩ := hr.get (i := i) (t := a) (by simp [hx])
    obtain ⟨u, hu, s⟩ := hs.get hj'
    refine runs_while (ev_op (ev_id rfl) (ev_size rfl) (by rw [num_lt, decide_eq_true hi]) (by decide) (by decide))
      (r := .next [("_i", .num (i + 1 : Nat)), ("_v", .arr us)]) ?_ (.next (ih (i + 1) (by omega)))
    refine runs_ifF (ev_not (b := true) (B (size_arr (List.mem_of_getElem? hv)) r s hq (apart_two H _ _) (ev_idx (ev_id rfl) (ev_id rfl) ?_))) ?_
    · simp only [element, hl, ite_true, Int.natCast_nonneg, Int.toNat_natCast, hu, Res.of]; exact gives_ok
    · exact runs_set (ev_op (r := .num (i + 1 : Nat)) (ev_id rfl) (ev_num rfl) (num_op (by decide) rfl (by safely)) (by decide) (by decide)) runs_nil

/-- A list, which is gone through. -/
theorem list_passes (H : Checked D T M) {l h r a d q n} (hd : D.get l = some d) (hc : ∃ z y, d.shape = .nul ∧ d.ctors = [(z, []), (y, [(h, a), (r, .data l)])]) (hne : h ≠ r)
    (hq : ask T a (.mem vX h) = some q) (B : Below D T M n) :
    ∀ (v : V) {w u}, sizeOf v ≤ n → Rep D (.data l) v w → Same w u →
      Runs M [("_v", u)] [.whileS notNull [.ifS (.not (.bin "&&" isObj q)) [.ret (.bool false)] none, .set "_v" (.mem vX r)], .ret (.bool true)] (.ret (.bool true)) := by
  obtain ⟨z, y, hsh, hct⟩ := hc
  intro v
  induction hm : sizeOf v using Nat.strongRecOn generalizing v with
  | _ m ih =>
  subst hm
  intro w u hn hr hs
  cases hr with
  | @data _ d' k c fs vs js hd' hk hl =>
    rw [hd] at hd'; cases hd'
    rw [hct] at hk
    match k, hk with
    | 0, hk =>
      cases hk
      simp only [hsh, build, List.map_nil, List.isEmpty_nil, ite_true] at hs; cases hs
      exact runs_done (ev_op (ev_id rfl) ev_null rfl (by decide) (by decide)) (runs_ret ev_bool)
    | 1, hk =>
      cases hk
      cases hl with | @cons _ _ v1 _ j1 _ r1 hl =>
      cases hl with | @cons _ _ v2 _ j2 _ r2 hl =>
      cases hl
      simp only [hsh, build, List.map_cons, List.map_nil, List.isEmpty_cons, Bool.false_eq_true, ite_false, List.zip_cons_cons, List.zip_nil_right] at hs
      cases hs with | obj hs =>
      cases hs with | @cons _ _ u1 _ _ s1 hs =>
      cases hs with | @cons _ _ u2 _ _ s2 hs =>
      cases hs
      have z1 : sizeOf v1 < sizeOf (V.con 1 [v1, v2]) := size_mem (.head _)
      have z2 : sizeOf v2 < sizeOf (V.con 1 [v1, v2]) := size_mem (.tail _ (.head _))
      refine runs_while (r := .next [("_v", u2)]) (ev_notNull rfl nofun) ?_ (.next (ih _ z2 _ rfl (by omega) r2 s2))
      refine runs_ifF (ev_not (b := true) (ev_andT (ev_isObj rfl rfl) (B (by omega) r1 s1 hq (apart_one H _) (ev_mem (ev_id rfl) ?_)))) ?_
      · simp only [member, List.lookup, beq_self_eq_true, Res.of]; exact gives_ok
      · refine runs_set (ev_mem (w := u2) (ev_id rfl) ?_) runs_nil
        simp only [member, List.lookup, beq_eq_false_iff_ne.2 hne.symm, beq_self_eq_true, Res.of]; exact gives_ok
    | k + 2, hk => simp at hk

/-- What a type's function is written as, run at one of its values. -/
theorem body_passes (H : Checked D T M) {t b v w u} (hb : checkBody D T t = some b) (B : Below D T M (sizeOf v)) (hr : Rep D t v w) (hs : Same w u) (hB : t ≠ .data "Bool") :
    Runs M [("_v", u)] b (.ret (.bool true)) := by
  unfold checkBody at hb
  dsimp only at hb
  split at hb
  · -- an array
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hb
    cases hr with | arr hr => cases hs with | arr hs => exact array_passes H B hr hs hq
  · rename_i l
    cases hr with
    | @data _ d k c fs vs js hd hk hl =>
    have hlB : l ≠ "Bool" := fun e => hB (by rw [e])
    have hd' : D.lookup l = some d := by simpa only [Types.get, hlB, ite_false] using hd
    have hsh := H.shapes hd'
    rw [Names.look_eq, hd'] at hb
    simp only [ToJS.okShape, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hsh
    have hf := hsh.1.2 _ (List.mem_of_getElem? hk)
    have hlen : js.length = (fs.map (·.1)).length := by have := hl.length; simp only [List.length_map] at this ⊢; omega
    have small : ∀ x ∈ vs, sizeOf x < sizeOf (V.con k vs) := fun x hx => size_mem hx
    have hA := apart_one H
    split at hb
    · -- names
      rename_i cs e; cases e
      cases hb
      simp only [build] at hs; cases hs
      refine runs_ret (ev_ors (k := k) (by rw [List.getElem?_map, hk]; rfl) ?_ ?_)
      · have := str_eq (M := M) (c := c) (ev_id (ρ := [("_v", Val.str (TSString.enc c.toList))]) (x := "_v") rfl); rwa [decide_eq_true rfl] at this
      · intro j y hj hy
        rw [List.getElem?_map, Option.map_eq_some_iff] at hy
        obtain ⟨⟨c', fs'⟩, hj', rfl⟩ := hy
        have hne : c ≠ c' := fun e => by
          have h1 : (cs.map (·.1))[j]? = some c := by rw [List.getElem?_map, hj', e]; rfl
          have h2 : (cs.map (·.1))[k]? = some c := by rw [List.getElem?_map, hk]; rfl
          have hj2 : j < (cs.map (·.1)).length := (List.getElem?_eq_some_iff.1 h1).1
          exact absurd ((List.Nodup.getElem?_inj hj2 hsh.1.1).1 (h1.trans h2.symm)) (by omega)
        have := str_eq (M := M) (c := c') (ev_id (ρ := [("_v", Val.str (TSString.enc c.toList))]) (x := "_v") rfl); rwa [decide_eq_false hne] at this
    · -- an option
      rename_i z y f a e; cases e
      obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hb
      by_cases hu : u = .null
      · subst hu; exact runs_ret (ev_orT (ev_vNull rfl))
      refine runs_ret (ev_orF (ev_eqNull rfl hu) ?_)
      have hz : z.2 = [] := by
        have := hsh.2; revert this; obtain ⟨z, zs⟩ := z; cases zs <;> simp
      match k, hk with
      | 0, hk =>
        obtain ⟨z, zs⟩ := z; cases hz; cases hk; cases hl
        simp only [build, List.headD] at hs; cases hs; exact absurd rfl hu
      | 1, hk =>
        cases hk
        cases hl with | cons r1 hl =>
        cases hl
        simp only [build, List.headD] at hs
        exact B (small _ (.head _)) r1 hs hq (hA _) (ev_id rfl)
      | k + 2, hk => simp at hk
    · -- a pair
      rename_i y f a g b' e; cases e
      match k, hk with
      | 0, hk =>
        cases hk
        split at hb <;> cases hb
        rename_i p q hp hq
        cases hl with | cons r1 hl =>
        cases hl with | cons r2 hl =>
        cases hl
        simp only [build] at hs
        cases hs with | arr hs =>
        cases hs with | cons s1 hs =>
        cases hs with | cons s2 hs =>
        cases hs
        refine runs_ret (ev_ands (ev_isArr H rfl rfl) ?_)
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · exact ev_op (ev_size rfl) (ev_num rfl) rfl (by decide) (by decide)
        · exact B (small _ (.head _)) r1 s1 hp (hA _) (ev_idx (ev_id rfl) (ev_num rfl) (gives_eq rfl))
        · exact B (small _ (.tail _ (.head _))) r2 s2 hq (hA _) (ev_idx (ev_id rfl) (ev_num rfl) (gives_eq rfl))
      | k + 1, hk => simp at hk
    · -- a record
      rename_i y fs' e; cases e
      match k, hk with
      | 0, hk =>
        cases hk
        obtain ⟨qs, hq, rfl⟩ := Option.map_eq_some_iff.1 hb
        simp only [build] at hs
        cases hs with | obj hs =>
        obtain ⟨us, su, rfl⟩ := sameF_zip hs hlen
        refine runs_ret (ev_ands (ev_isObj rfl rfl) ?_)
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ev_notNull rfl nofun
        · exact fields_pass B (hA _) (ev_id rfl) hl su small hq (zip_look hf.1) x hx
      | k + 1, hk => simp at hk
    · -- one of several
      rename_i cs e; cases e
      obtain ⟨qs, hq, rfl⟩ := Option.map_eq_some_iff.1 hb
      simp only [build] at hs
      cases hs with | obj hs =>
      cases hs with | cons st hs =>
      cases st
      obtain ⟨us, su, rfl⟩ := sameF_zip hs hlen
      have htag : Evals M [("_v", .obj (("tag", .str (TSString.enc c.toList)) :: (fs.map (·.1)).zip us))] (.mem vX "tag") (.str (TSString.enc c.toList)) :=
        ev_mem (ev_id rfl) (gives_eq rfl)
      refine runs_ret (ev_ands (ev_isObj rfl rfl) ?_)
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ev_notNull rfl nofun
      obtain ⟨as, ha, hk'⟩ := asks_ctors hq hk
      refine ev_ors hk' (ev_ands (by have := str_eq (c := c) htag; rwa [decide_eq_true rfl] at this) ?_) ?_
      · refine fields_pass B (hA _) (ev_id rfl) hl su small ha fun p hp => ?_
        have : p.1 ≠ "tag" := fun e => hf.2 (e ▸ (List.of_mem_zip (a := p.1) (b := p.2) hp).1)
        rw [List.lookup_cons, beq_eq_false_iff_ne.2 this]; exact zip_look hf.1 p hp
      · intro j y hj hy
        have hjl : j < cs.length := by have : k < cs.length := (List.getElem?_eq_some_iff.1 hk).1; omega
        obtain ⟨⟨c', fs'⟩, hj'⟩ : ∃ p, cs[j]? = some p := ⟨cs[j], List.getElem?_eq_getElem hjl⟩
        obtain ⟨as', _, hy'⟩ := asks_ctors hq hj'
        rw [hy] at hy'; cases hy'
        have hne : c ≠ c' := fun e => by
          have h1 : (cs.map (·.1))[j]? = some c := by rw [List.getElem?_map, hj', e]; rfl
          have h2 : (cs.map (·.1))[k]? = some c := by rw [List.getElem?_map, hk]; rfl
          have hj2 : j < (cs.map (·.1)).length := (List.getElem?_eq_some_iff.1 h1).1
          exact absurd ((List.Nodup.getElem?_inj hj2 hsh.1.1).1 (h1.trans h2.symm)) (by omega)
        refine ev_andsF ?_
        have := str_eq (c := c') htag; rwa [decide_eq_false hne] at this
    · -- `null` or a record
      rename_i z y fs' e; cases e
      have hz : z.2 = [] := by
        have := hsh.2; revert this; obtain ⟨z, zs⟩ := z; cases zs <;> simp
      have plain : ∀ {qs}, asks T vX fs' = some qs → Runs M [("_v", u)] [.ret (.bin "||" eqNull (ands isObj qs))] (.ret (.bool true)) := by
        intro qs hq
        match k, hk with
        | 0, hk =>
          obtain ⟨z, zs⟩ := z; cases hz; cases hk
          simp only [build, List.map_nil, List.isEmpty_nil, ite_true] at hs; cases hs
          exact runs_ret (ev_orT (ev_vNull rfl))
        | 1, hk =>
          cases hk
          have hne : (fs.map (·.1)).isEmpty = false := by
            have := hsh.2; revert this; obtain ⟨z, zs⟩ := z; cases hz; cases fs <;> simp
          simp only [build, hne, Bool.false_eq_true, ite_false] at hs
          cases hs with | obj hs =>
          obtain ⟨us, su, rfl⟩ := sameF_zip hs hlen
          exact runs_ret (ev_orF (ev_eqNull rfl nofun) (ev_ands (ev_isObj rfl rfl) (fields_pass B (hA _) (ev_id rfl) hl su small hq (zip_look hf.1))))
        | k + 2, hk => simp at hk
      split at hb
      · rename_i h a r b'
        split at hb
        · rename_i hrest
          obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hb
          have hb' : b' = .data l := by
            unfold isRest at hrest; split at hrest
            · rw [Names.same_eq] at hrest; rw [eq_of_beq hrest]
            · cases hrest
          subst hb'
          have hne : h ≠ r := by
            have := (hsh.1.2 _ (List.mem_of_getElem? (i := 1) rfl)).1
            simpa using this
          obtain ⟨z, zs⟩ := z; cases hz
          exact list_passes H hd ⟨z, y, rfl, rfl⟩ hne hq B _ (Nat.le_refl _) (.data hd hk hl) hs
        · obtain ⟨qs, hq, rfl⟩ := Option.map_eq_some_iff.1 hb; exact plain hq
      · obtain ⟨qs, hq, rfl⟩ := Option.map_eq_some_iff.1 hb; exact plain hq
    · cases hb
  · cases hb

theorem Checked.below (H : Checked D T M) : ∀ n, Below D T M n := by
  intro n
  induction n with
  | zero => intro _ _ _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro t v w u hn hr hs e q ρ hq hρ he
    unfold ask at hq
    split at hq
    · rename_i c hc; cases hq; exact rt_call H.rt hρ.1 he (rt_passes hc hr hs)
    · rename_i hc
      split at hq
      · cases hq
        cases hr with | fn _ => cases hs; exact type_is he rfl (by decide)
      · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hq
        have ht := Ty.same_eq (List.find?_some (p := fun p : Ty × String => Ty.same p.1 t) hp)
        have hm := List.mem_of_find?_eq_some hp
        obtain ⟨g, b, hg, h1, h2, h3, h4, _, _⟩ := H.own p hm
        refine ev_own (g := p.2) (by simp only [callee, hρ.2.2 p hm, hg, Option.isSome_some, ite_true]) (evs_cons he evs_nil) (calls hg (by rw [h1]; rfl) h4 ?_)
        rw [h1, h3]
        rw [ht] at h2
        refine body_passes H h2 (fun h' => ih (by omega)) hr hs ?_
        rintro rfl; simp [rtCheck] at hc
/-- A value of a type is let through. -/
theorem Checked.passes (H : Checked D T M) {t v w u e q ρ} (hr : Rep D t v w) (hs : Same w u) (hq : ask T t e = some q) (hρ : Apart T ρ) (he : Evals M ρ e u) :
    Evals M ρ q (.bool true) := H.below (sizeOf v + 1) (Nat.lt_succ_self _) hr hs hq hρ he

theorem runs_guarded (H : Checked D T M) {ρ r} (hρ : Apart T ρ) {last : S → Bool} (hl : ∀ s, last s = true → Runs M ρ [s] r) :
    ∀ {ps : List (String × Ty)} {b vs js us}, guarded T last ps b = true → RepL D (ps.map (·.2)) vs js → SameAll js us →
      (∀ p ∈ (ps.map (·.1)).zip us, ρ.lookup p.1 = some p.2) → Runs M ρ b r := by
  intro ps
  induction ps with
  | nil =>
    intro b _ _ _ h _ _ _
    simp only [guarded] at h
    split at h
    · exact hl _ h
    · cases h
  | cons p ps ih =>
    obtain ⟨x, t⟩ := p
    intro b vs js us h hr hs hp
    simp only [guarded] at h
    split at h
    · cases hr with | cons r1 hr =>
      cases hs with | cons s1 hs =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      split at h1
      · rename_i p hq
        rw [X.same_eq _ _ h1] at hq
        exact runs_ifF (ev_not (b := true) (H.passes r1 s1 hq hρ (ev_id (hp (x, _) (.head _))))) (ih h2 hr hs fun p hp' => hp p (.tail _ hp'))
      · cases h1
    · cases h

end Leanto.Backend.TypeScript
