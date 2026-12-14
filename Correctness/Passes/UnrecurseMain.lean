import Correctness.Passes.UnrecurseSim
import Correctness.Passes.UnrecurseSpec
import Correctness.Passes.UnrecurseRenMap
import Correctness.Passes.UnrecurseSoundSelf
import Correctness.Passes.UnrecurseDen

/-!
# Unrecurse: the rewritten function returns what the recursive one returned

`unrecurse_sound`: for a function `unrecurse` rewrites into a loop, if the original returns
`v` on arguments `as` at some fuel, the rewritten one returns `v` at some fuel, in any
program that holds it under the same name (and the same layouts).

The original's run is a `Rec` derivation (`rec_of_run`: the function calls only itself and
the primitives of `pureW`). The rewritten body creates the stacks and the depth
(`preCode`), then runs the loop; `loop_sim` gives the loop's result from the top of its
first trip, with no frame pending. The pass then renames its placeholders (`ren_map`),
and the derivation becomes an evaluator run (`ex_den`).

The function's shape is asked for in decidable hypotheses: it calls only itself, has no
loop, `continue` or `declare`, its binders are distinct from each other and from the
parameters, and the types of its parameters and of the variables its sites save do not
change a value (`coerce` is the identity on them: no list, array or fixed-width integer).
-/

namespace Correctness.Passes.UR

open Leanto.IR Leanto.IR.Eval Correctness.Eval Correctness.Passes

/-! ## Binders are locals -/

mutual
theorem mn_bB : ∀ (bl : List Stmt) (acc : Array String) (x : String), x ∈ bindersB bl →
    x ∈ (localsOfBlock acc bl).toList
  | [], _, _, h => by simp [bindersB] at h
  | s :: bl, acc, x, h => by
    simp only [bindersB, List.mem_append] at h
    simp only [localsOfBlock]
    rcases h with h | h
    · rw [spec_locB]; simp only [Array.toList_append, List.mem_append]
      exact .inl (mn_bS s acc x h)
    · exact mn_bB bl _ x h

theorem mn_bS : ∀ (s : Stmt) (acc : Array String) (x : String), x ∈ bindersS s →
    x ∈ (localsOfStmt acc s).toList
  | .let_ n _ e, acc, x, h => by
    simp only [bindersS, List.mem_singleton] at h; subst h
    simp only [localsOfStmt]; rw [spec_locE]; simp
  | .var_ n _ e, acc, x, h => by
    simp only [bindersS, List.mem_singleton] at h; subst h
    simp only [localsOfStmt]; rw [spec_locE]; simp
  | .declare n _, acc, x, h => by
    simp only [bindersS, List.mem_singleton] at h; subst h
    simp [localsOfStmt]
  | .assign _, _, _, h => by simp [bindersS] at h
  | .return_ _, _, _, h => by simp [bindersS] at h
  | .continue_, _, _, h => by simp [bindersS] at h
  | .unreachable_, _, _, h => by simp [bindersS] at h
  | .loop b, acc, x, h => by
    simp only [bindersS] at h; simp only [localsOfStmt]; exact mn_bB b acc x h
  | .if_ c t e, acc, x, h => by
    simp only [bindersS, List.mem_append] at h
    simp only [localsOfStmt]
    rcases h with h | h
    · rw [spec_locB _ e]; simp only [Array.toList_append, List.mem_append]
      exact .inl (mn_bB t _ x h)
    · exact mn_bB e _ x h
  | .match_ sc _ arms none, acc, x, h => by
    simp only [bindersS, List.append_nil] at h
    simp only [localsOfStmt]; exact mn_bA arms _ x h
  | .match_ sc _ arms (some b), acc, x, h => by
    simp only [bindersS, List.mem_append] at h
    simp only [localsOfStmt]
    rcases h with h | h
    · rw [spec_locB _ b]; simp only [Array.toList_append, List.mem_append]
      exact .inl (mn_bA arms _ x h)
    · exact mn_bB b _ x h

theorem mn_bA : ∀ (arms : List Arm) (acc : Array String) (x : String), x ∈ bindersArms arms →
    x ∈ (localsOfArms acc arms).toList
  | [], _, _, h => by simp [bindersArms] at h
  | .mk _ bs b :: arms, acc, x, h => by
    simp only [bindersArms, List.mem_append] at h
    simp only [localsOfArms]
    rcases h with (h | h) | h
    · rw [spec_locA, spec_locB]; simp only [Array.toList_append, List.mem_append]
      refine .inl (.inl ?_)
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      exact mn_foldl_mem bs acc p hp
    · rw [spec_locA]; simp only [Array.toList_append, List.mem_append]
      exact .inl (mn_bB b _ x h)
    · exact mn_bA arms _ x h

theorem mn_foldl_mem : ∀ (bs : List (String × String)) (acc : Array String) (p : String × String),
    p ∈ bs → p.2 ∈ (bs.foldl (fun a (_, l) => a.push l) acc).toList
  | [], _, _, h => by simp at h
  | q :: bs, acc, p, h => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | h
    · have := spec_foldl_push_eq (fun (q : String × String) => q.2) bs (acc.push p.2)
      rw [show (bs.foldl (fun a (x : String × String) => match x with | (_, l) => a.push l)
          (match p with | (_, l) => acc.push l)) =
          (bs.foldl (fun a (q : String × String) => a.push q.2) (acc.push p.2)) from rfl, this]
      simp
    · exact mn_foldl_mem bs _ p h
end

/-! ## The renaming of placeholders -/

theorem mn_inj_map {α β : Type} (f : α → β) : ∀ {l : List α}, (l.map f).Nodup →
    ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by simp at ha
  | x :: l, hn, a, b, ha, hb, he => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
    rcases List.mem_cons.mp ha with h1 | ha' <;> rcases List.mem_cons.mp hb with h2 | hb'
    · rw [h1, h2]
    · exact (hn.1 b hb' (by rw [← he, h1])).elim
    · exact (hn.1 a ha' (by rw [he, h2])).elim
    · exact mn_inj_map f hn.2 ha' hb' he

theorem mn_lookup_some : ∀ (K : List (String × String)) (x : String), x ∈ K.map (·.1) →
    ∃ y, K.lookup x = some y ∧ (x, y) ∈ K
  | [], x, h => by simp at h
  | (a, b) :: K, x, h => by
    by_cases hx : x = a
    · subst hx; exact ⟨b, by simp [List.lookup], List.mem_cons_self⟩
    · have : x ∈ K.map (·.1) := by
        simp only [List.map_cons, List.mem_cons] at h; exact h.resolve_left hx
      obtain ⟨y, h1, h2⟩ := mn_lookup_some K x this
      exact ⟨y, by simp [List.lookup, beq_false_of_ne hx, h1], List.mem_cons_of_mem _ h2⟩

theorem mn_lookup_none : ∀ (K : List (String × String)) (x : String), x ∉ K.map (·.1) →
    K.lookup x = none
  | [], _, _ => rfl
  | (a, b) :: K, x, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp [List.lookup, beq_false_of_ne h.1, mn_lookup_none K x h.2]

/-- The pass's renaming of its placeholders. -/
def renR (K : List (String × String)) (n : String) : String := (K.lookup n).getD n

theorem mn_renR_inj (K : List (String × String)) (used : Std.HashSet String)
    (hv : (K.map (·.2)).Nodup) (hu : ∀ y ∈ K.map (·.2), ¬ used.contains y) :
    ∀ x y, (x ∈ K.map (·.1) ∨ used.contains x = true) → (y ∈ K.map (·.1) ∨ used.contains y = true) →
      renR K x = renR K y → x = y := by
  intro x y hx hy he
  have val : ∀ z, z ∈ K.map (·.1) → ∃ z', renR K z = z' ∧ (z, z') ∈ K ∧ ¬ used.contains z' := by
    intro z hz
    obtain ⟨z', h1, h2⟩ := mn_lookup_some K z hz
    exact ⟨z', by simp [renR, h1], h2, hu z' (List.mem_map.mpr ⟨_, h2, rfl⟩)⟩
  have idv : ∀ z, z ∉ K.map (·.1) → renR K z = z := by
    intro z hz; simp [renR, mn_lookup_none K z hz]
  by_cases hxk : x ∈ K.map (·.1) <;> by_cases hyk : y ∈ K.map (·.1)
  · obtain ⟨x', hx1, hx2, _⟩ := val x hxk
    obtain ⟨y', hy1, hy2, _⟩ := val y hyk
    have := mn_inj_map (fun p : String × String => p.2) hv hx2 hy2 (by simp only; rw [← hx1, ← hy1, he])
    cases this; rfl
  · obtain ⟨x', hx1, _, hx3⟩ := val x hxk
    have hyu := hy.resolve_left hyk
    rw [hx1, idv y hyk] at he; subst he; exact absurd hyu hx3
  · obtain ⟨y', hy1, _, hy3⟩ := val y hyk
    have hxu := hx.resolve_left hxk
    rw [hy1, idv x hxk] at he; subst he; exact absurd hxu hy3
  · rw [idv x hxk, idv y hyk] at he; exact he

theorem mn_renEnv_id (r : String → String) : ∀ (E : Env), (∀ k ∈ keys E, r k = k) → renEnv r E = E
  | [], _ => rfl
  | (k, v) :: E, h => by
    simp only [renEnv, List.map_cons] at h ⊢
    rw [h k (by simp [keys])]
    exact congrArg _ (mn_renEnv_id r E (fun k' hk => h k' (by simp [keys] at hk ⊢; exact .inr hk)))

/-! ## The code before the loop -/

/-- The stacks `preCode` creates, the last one first. -/
def stkEnv (L : List String) : Env := (L.map fun v => (stackOf v, Val.list [])).reverse

/-- The loop's environment at its first trip, before the parameters. -/
def preEnv (c : Ctx) (L : List String) : Env :=
  (c.depth, .nat 0) :: ((if c.single then [] else [("site·stack", .list [])]) ++ stkEnv L)

theorem mn_ex_new {lay : Layouts} {E : Env} : Ex lay (.e E (.prim .stack_new [])) (.v (.list [])) :=
  Ex.prim (by simp [Strict]) Ex.lnil
    (fun ap q st _ => runM_evalPrim_pure ap _ _ _ (arms_stack_new ap) q st)
    (fun _ => DD.list _ (fun w hw => by simp at hw))

theorem mn_stacks (lay : Layouts) (ty : String → Ty) : ∀ (L : List String) (E : Env),
    Ex lay (.b E (L.map fun v => Stmt.var_ (stackOf v) (.list (ty v)) (.prim .stack_new [])))
      (.fl (.next (stkEnv L ++ E)))
  | [], E => by simpa [stkEnv] using (Ex.bnil (lay := lay) (E := E))
  | v :: L, E => by
    have h := mn_stacks lay ty L ((stackOf v, Val.list []) :: E)
    have e : stkEnv (v :: L) ++ E = stkEnv L ++ (stackOf v, Val.list []) :: E := by simp [stkEnv]
    rw [e]
    exact Ex.bnext (Ex.var_ mn_ex_new) h

theorem mn_pre {lay : Layouts} (c : Ctx) (L : List String) (E : Env) (B : List Stmt) (R : Val)
    (hlp : Ex lay (.lp (preEnv c L ++ E) B) (.fl (.ret R))) :
    Ex lay (.b E (preCode c L ++ [.loop B])) (.fl (.ret R)) := by
  have h1 := mn_stacks lay (fun v => (c.tyOf v).get!) L E
  have hD : ∀ E2, preEnv c L ++ E = (c.depth, .nat 0) :: E2 →
      Ex lay (.b E2 [.var_ c.depth .nat (nat 0), .loop B]) (.fl (.ret R)) := by
    intro E2 he
    rw [he] at hlp
    exact Ex.bnext (Ex.var_ Ex.lit) (Ex.bstop (Ex.loop hlp) (by simp))
  simp only [preCode, List.append_assoc]
  refine bse_app_next _ h1 ?_
  cases hs : c.single
  · simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append]
    exact Ex.bnext (Ex.var_ mn_ex_new)
      (hD (("site·stack", .list []) :: (stkEnv L ++ E)) (by simp [preEnv, hs]))
  · simp only [↓reduceIte, List.nil_append, List.cons_append]
    exact hD (stkEnv L ++ E) (by simp [preEnv, hs])

/-! ## The top of the first trip -/

theorem mn_eraseDups_nodup : ∀ (n : Nat) (l : List String), l.length ≤ n → l.eraseDups.Nodup
  | _, [], _ => by rw [show ([] : List String).eraseDups = [] from rfl]; exact List.nodup_nil
  | 0, _ :: _, h => by simp at h
  | n + 1, a :: l, h => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, mn_eraseDups_nodup n _ ?_⟩
    · have := List.mem_filter.mp (List.mem_eraseDups.mp hm)
      simp at this
    · have := List.length_filter_le (fun b => !b == a) l
      simp only [List.length_cons] at h; omega

theorem mn_lookup_const (w : Val) : ∀ (A E : Env) (k : String), (∀ p ∈ A, p.2 = w) → k ∈ keys A →
    (A ++ E).lookup k = some w
  | [], _, _, _, h => by simp [keys] at h
  | (a, b) :: A, E, k, hA, hk => by
    by_cases e : k = a
    · subst e
      have : b = w := hA _ List.mem_cons_self
      subst this
      exact lookup_eq _ _ _
    · simp only [List.cons_append]
      rw [lookup_ne k a e]
      exact mn_lookup_const w A E k (fun p hp => hA p (List.mem_cons_of_mem _ hp))
        (by simp only [keys, List.map_cons, List.mem_cons] at hk; exact hk.resolve_left e)

theorem mn_keys_stk (L : List String) : keys (stkEnv L) = (L.map stackOf).reverse := by
  simp [keys, stkEnv, List.map_reverse]

theorem mn_keys_pre (c : Ctx) (L : List String) :
    keys (preEnv c L) = c.depth :: ((if c.single then [] else ["site·stack"]) ++ (L.map stackOf).reverse) := by
  cases hs : c.single <;> simp [preEnv, keys, hs, ← mn_keys_stk]

theorem mn_site_ne {v : String} (h : v ≠ "site") : "site·stack" ≠ stackOf v := fun e =>
  h (spec_stackOf_inj (e.symm.trans (show "site·stack" = stackOf "site" from rfl)))

theorem mn_nodup_rev {l : List String} (h : l.Nodup) : l.reverse.Nodup :=
  List.pairwise_reverse.mpr (h.imp fun h e => h e.symm)

theorem mn_dot_site : '·' ∈ "site·stack".toList := by decide

theorem mn_pre_nodup (c : Ctx) (L : List String) (hdot : '·' ∉ c.depth.toList) (hL : L.Nodup)
    (hsite : "site" ∉ L) : (keys (preEnv c L)).Nodup := by
  rw [mn_keys_pre]
  have hst : ((L.map stackOf).reverse).Nodup :=
    mn_nodup_rev (List.pairwise_map.mpr (hL.imp fun h e => h (spec_stackOf_inj e)))
  have hdS : c.depth ≠ "site·stack" := fun e => hdot (by rw [e]; exact mn_dot_site)
  have hdT : ∀ v, c.depth ≠ stackOf v := fun v e => hdot (by rw [e]; exact spec_dot_stack v)
  refine List.nodup_cons.mpr ⟨fun hm => ?_, ?_⟩
  · cases hs : c.single <;> simp only [hs, ↓reduceIte, Bool.false_eq_true,
      List.nil_append, List.singleton_append, List.mem_cons, List.mem_reverse, List.mem_map] at hm
    · rcases hm with hm | ⟨v, _, hv⟩
      · exact hdS hm
      · exact hdT v hv.symm
    · obtain ⟨v, _, hv⟩ := hm; exact hdT v hv.symm
  · cases hs : c.single
    · simp only [Bool.false_eq_true, ↓reduceIte, List.singleton_append, List.nodup_cons,
        List.mem_reverse, List.mem_map, not_exists, not_and]
      exact ⟨fun v hv e => mn_site_ne (fun h => hsite (h ▸ hv)) e.symm, hst⟩
    · simpa using hst

/-- The loop's environment at its first trip is a `TopInv` with no frame. -/
theorem mn_topinv {c : Ctx} {K : CoeK} {L : List String} (sh : SimHyp c (keys (preEnv c L)))
    (hnd : (keys (preEnv c L)).Nodup) (hLs : ∀ (i : Nat) (st : Site) (v : String), c.sites[i]? = some st → v ∈ st.saved → v ∈ L)
    (hsite : "site" ∉ L) (hdot : '·' ∉ c.depth.toList)
    (vs : List Val) (hdd : ∀ x ∈ vs, DD x) (hlen : vs.length = c.fd.params.length)
    (hL : ∀ (j : Nat) (pt : String × Ty) (v : Val), c.fd.params[j]? = some pt → vs[j]? = some v →
      pt.1 ∈ K.LV → ∃ xs, coerce pt.2 v = .list xs) :
    TopInv c K (keys (preEnv c L)) (preEnv c L ++ bindParams c.fd.params vs) vs [] := by
  have hkE : keys (bindParams c.fd.params vs) = c.P := si_bindParams_keys _ _ hlen
  have hOff : ∀ x, c.On x = true → x ∉ keys (preEnv c L) := fun x hx hm => by
    rw [sh.mkOff x hm] at hx; cases hx
  have hdS : c.depth ≠ "site·stack" := fun e => hdot (by rw [e]; exact mn_dot_site)
  have hH : Holds c.sites c.single c.depth (preEnv c L ++ bindParams c.fd.params vs) [] := by
    refine ⟨?_, fun i st v hi hv => ?_, fun hs => ?_⟩
    · exact lookup_eq _ _ _
    · have hvL := hLs i st v hi hv
      have hvs : v ≠ "site" := fun e => hsite (e ▸ hvL)
      simp only [preEnv, List.cons_append]
      rw [lookup_ne _ _ (fun e => hdot (by rw [← e]; exact spec_dot_stack v))]
      have hst : (stkEnv L ++ bindParams c.fd.params vs).lookup (stackOf v) = some (.list []) :=
        mn_lookup_const _ _ _ _ (fun p hp => by
          simp only [stkEnv, List.mem_reverse, List.mem_map] at hp
          obtain ⟨_, _, rfl⟩ := hp; rfl) (by rw [mn_keys_stk]; simp; exact ⟨v, hvL, rfl⟩)
      cases hs : c.single
      · simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append]
        rw [lookup_ne _ _ (mn_site_ne hvs).symm]; simp only [List.nil_append]; rw [hst]; rfl
      · simp only [↓reduceIte]
        rw [List.nil_append, hst]; rfl
    · simp only [preEnv, hs, Bool.false_eq_true, ↓reduceIte, List.cons_append]
      rw [lookup_ne _ _ hdS.symm, lookup_eq]; rfl
  refine ⟨by rw [rt_keys_append, hkE], ?_, fun x hx => ?_, hH,
    fun _ h => absurd h List.not_mem_nil, hdd, hlen, hL⟩
  · rw [rt_keys_append, hkE]
    refine List.nodup_append.mpr ⟨hnd, sh.pNd, fun a ha b hb e => ?_⟩
    subst e; exact hOff a (sh.pOn a hb) ha
  · show (preEnv c L ++ _).lookup x = _
    rw [ren_lookup_app x _ _ (hOff x hx)]

/-! ## The theorem -/

/-- If `unrecurse` rewrites `f` into `f'`, and `f` has the shape the proof covers, then
wherever the original program `p` returns `v` from `f` on arguments `as` at some fuel, a
program `q` holding `f'` under `f`'s name returns `v` at some fuel. -/
theorem unrecurse_sound (f f' : FnDecl) (tys : Std.HashMap String Ty)
    (h : unrecurse f tys = some f')
    (hself : selfB f.name f.body = true) (hloop : loopFreeB f.body = true)
    (hcont : noContB f.body = true) (hdecl : noDeclB f.body = true)
    (hclean : cleanSelfB pureW f.name f.body = true)
    (huniq : (f.params.map (·.1) ++ bindersB f.body).Nodup)
    (hclosed : ∀ x ∈ refsB f.body, x ∈ origNames f)
    (hdot : ∀ n ∈ origNames f, '·' ∉ n.toList)
    (hsite : ∀ st ∈ passSites f, "site" ∉ st.saved)
    (hsnd : ∀ st ∈ passSites f, st.saved.Nodup)
    (hlist : ∀ p t, (p, Ty.list t) ∈ f.params → ∃ st ∈ passSites f, p ∈ st.saved)
    (K : CoeK)
    (hpSL : ∀ pt ∈ f.params, ∀ t, (pt.1, t) ∈ K.SL → cls t = cls pt.2 ∨ stableAt K.LV t pt.1 = true)
    (hsSL : ∀ st ∈ passSites f, ∀ y ∈ st.saved,
      (∃ t, (y, t) ∈ K.SL ∧ cls t = cls (tyOfFn f tys y).get!) ∨
        stableAt K.LV (tyOfFn f tys y).get! y = true)
    (hiok : invOkB K.LV K.SL f.body = true)
    (hcok : callsOkB (argsOk f.params K.LV K.SL) f.name f.body = true)
    (p q : Program) (hfn : p.fns[f.name]? = some f) (hq : q.fns[f.name]? = some f')
    (hlay : q.layouts = p.layouts)
    (as : List Val) (hdd : ∀ a ∈ as, DD a)
    (hargL : ∀ (j : Nat) (pt : String × Ty) (a : Val), f.params[j]? = some pt → as[j]? = some a →
      pt.1 ∈ K.LV → ∃ xs, coerce pt.2 a = .list xs)
    (v : Val) (fuel : Nat)
    (hrun : evalCall p f.name as fuel = .ok v) :
    ∃ fuel', evalCall q f.name as fuel' = .ok v := by
  -- the original's run, as a derivation
  rw [evalCall_some p _ as fuel f hfn] at hrun
  obtain ⟨s1, hrun⟩ : ∃ s1, runM (callFnD (depthBound p fuel) f as) p { fuel := fuel } = .ok (v, s1) := by
    cases hr : runM (callFnD (depthBound p fuel) f as) p { fuel := fuel } with
    | error e => rw [hr] at hrun; simp [projV] at hrun
    | ok x =>
      obtain ⟨v', s'⟩ := x
      rw [hr] at hrun
      simp only [projV, Except.ok.injEq] at hrun
      subst hrun
      exact ⟨s', rfl⟩
  obtain ⟨n, w, hrec, rfl, hlen, _⟩ := rec_of_run pureW pureW_pure f hclean _ p _ as v s1 hfn hrun
  -- the pass
  obtain ⟨c, B, used, renames, hfd, htyOf, hsites, hOn, _, hR, hrv, hdepOn, hdepDot, _, hused, hrest⟩ :=
    unrecurse_spec f f' tys h hself hloop hcont huniq hclosed hdot (fun st hst => hsite st hst)
  subst hfd
  have hlist' : ∀ p t, (p, Ty.list t) ∈ c.fd.params → p ∈ (c.sites.flatMap (·.saved)).eraseDups := by
    intro p t hm
    obtain ⟨st, hst, hp⟩ := hlist p t hm
    exact List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨st, hsites ▸ hst, hp⟩)
  obtain ⟨hf', _, hvnd, hvu, hno, hdot2⟩ := hrest hlist'
  have hOnI : ∀ x, x ∈ origNames c.fd → c.On x = true := fun x hx => by rw [hOn]; simpa using hx
  have hOnE : ∀ x, c.On x = true → x ∈ origNames c.fd := fun x hx => by rw [hOn] at hx; simpa using hx
  have hPorig : ∀ x ∈ c.P, x ∈ origNames c.fd := fun x hx => by
    unfold origNames; rw [spec_locB]; simp only [Array.toList_append, List.mem_append]
    exact .inl (by simpa using hx)
  have hoff : ∀ x, '·' ∈ x.toList → c.On x = false := fun x hx => by
    cases e : c.On x
    · rfl
    · exact absurd hx (hdot x (hOnE x e))
  -- what the simulation assumes
  let L := (c.sites.flatMap (·.saved)).eraseDups
  have hLnd : L.Nodup := mn_eraseDups_nodup _ _ (Nat.le_refl _)
  have hLs : ∀ (i : Nat) (st : Site) (v : String), c.sites[i]? = some st → v ∈ st.saved → v ∈ L := fun i st v hi hv =>
    List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨st, List.mem_of_getElem? hi, hv⟩)
  have hsiteL : "site" ∉ L := fun hm => by
    obtain ⟨st, hst, hv⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hm)
    exact hsite st (hsites ▸ hst) hv
  have hdepth : c.On c.depth = false := by simpa using hdepOn
  have sh : SimHyp c (keys (preEnv c L)) := by
    refine ⟨fun i st hi => ⟨hsnd st (hsites ▸ List.mem_of_getElem? hi), fun _ hm =>
        hsite st (hsites ▸ List.mem_of_getElem? hi) hm⟩,
      ⟨hdepth, hoff _ mn_dot_site, fun v => hoff _ (spec_dot_stack v)⟩,
      fun v e => hdepDot (by rw [e]; exact spec_dot_stack v), fun k hk => ?_,
      fun x hx => hOnI x (hPorig x hx), (List.nodup_append.mp huniq).1,
      fun st hst => by simpa using (hrv st hst).1⟩
    rw [mn_keys_pre] at hk
    cases hs : c.single <;> simp only [hs, ↓reduceIte, Bool.false_eq_true, List.nil_append,
      List.singleton_append, List.mem_cons, List.mem_reverse, List.mem_map] at hk
    · rcases hk with hk | hk | ⟨v, _, hv⟩
      · exact .inl hk
      · exact .inr (.inl hk)
      · exact .inr (.inr ⟨v, hv.symm⟩)
    · rcases hk with hk | ⟨v, _, hv⟩
      · exact .inl hk
      · exact .inr (.inr ⟨v, hv.symm⟩)
  have hb : BodyOk c K := ⟨hloop, hcont, hself, hdecl, huniq,
    fun x hx => hOnI x (mn_bB _ _ x hx), fun x hx => hOnI x (hclosed x hx), hiok, hcok⟩
  have ch : CoeHyp c K := ⟨hpSL, fun st hst y hy => by
    rw [htyOf]; exact hsSL st (hsites ▸ hst) y hy⟩
  -- the loop
  have hnd := mn_pre_nodup c L hdepDot hLnd hsiteL
  have hT := mn_topinv (K := K) sh hnd hLs hsiteL hdepDot as hdd hlen hargL
  have hwdd : DD w := rec_dd n as w hrec hdd
  obtain ⟨R', hlp, hcR⟩ := loop_sim sh ch hb hR n as w hrec _ [] w hT
    (UnwRel.nil (sim_dd_ne hwdd) rfl)
  have hbody := mn_pre c L _ B R' hlp
  -- the renaming
  let r := renR renames
  let N : String → Prop := fun x => x ∈ renames.map (·.1) ∨ used.contains x = true
  have hkeysDot : ∀ x ∈ renames.map (·.1), '·' ∈ x.toList := by
    intro x hx
    rw [‹renames.map (·.1) = _›] at hx
    have := (List.mem_filter.mp (List.mem_eraseDups.mp hx)).2
    simpa [String.contains] using this
  have hP : ∀ k ∈ keys (bindParams c.fd.params as), r k = k ∧ N k := by
    intro k hk
    rw [si_bindParams_keys _ _ hlen] at hk
    have hd := hdot k (hPorig k hk)
    have hnk : k ∉ renames.map (·.1) := fun hm => hd (hkeysDot k hm)
    exact ⟨by simp [r, renR, mn_lookup_none _ _ hnk], .inr (hused k (hOnI k (hPorig k hk)))⟩
  have hren := (rmap_aux r N (mn_renR_inj renames used hvnd hvu) hbody (fun k hk => (hP k hk).2)
    (fun x hx => by
      have hx' : x ∈ (localsOfBlock #[] (preCode c L ++ [.loop B])).toList ++
          refsB (preCode c L ++ [.loop B]) := by
        rcases List.mem_append.mp hx with hx | hx
        · exact List.mem_append_left _ (mn_bB _ _ x hx)
        · exact List.mem_append_right _ hx
      by_cases hd : '·' ∈ x.toList
      · exact .inl (hdot2 x hx' hd)
      · exact .inr (hno x hx' hd))).1
  rw [mn_renEnv_id r _ (fun k hk => (hP k hk).1)] at hren
  -- the evaluator
  obtain ⟨T, hTr⟩ := ex_den hren
  have h7 := runs_runBody p.layouts _ c.fd.ret _ T R' hTr
  have h8 := runs_callFn p.layouts f' as _ _ (by rw [hf']; exact hlen.symm) (by rw [hf']; exact h7)
  obtain ⟨Dd, hD⟩ := h8
  refine ⟨max Dd (1 + T), ?_⟩
  rw [evalCall_some _ _ as _ _ hq]
  have hdep : Dd ≤ depthBound q (max Dd (1 + T)) := by
    unfold depthBound
    have : max Dd (1 + T) + 1 ≤ (max Dd (1 + T) + 1) * (q.nodes + 8) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have := Nat.le_max_left Dd (1 + T)
    omega
  have hres := hD _ hdep q { fuel := max Dd (1 + T) } (max Dd (1 + T)) hlay (Nat.le_max_right _ _)
  have hres' : runM (callFnD (depthBound q (max Dd (1 + T))) f' as) q { fuel := max Dd (1 + T) } =
      .ok (coerce c.fd.ret R', _) := hres
  rw [hres']
  simp only [projV, hcR]

#print axioms unrecurse_sound

/-! ## The shape, as one check -/

/-! ### The names the analysis tracks, computed -/

mutual
/-- The `let`s and `var`s of a block, with their types and values. -/
def letsB : List Stmt → List (String × Ty × Expr)
  | [] => []
  | s :: r => letsS s ++ letsB r

def letsS : Stmt → List (String × Ty × Expr)
  | .let_ n t e | .var_ n t e => [(n, t, e)]
  | .if_ _ t e => letsB t ++ letsB e
  | .match_ _ _ arms d => letsArms arms ++ (match d with | some b => letsB b | none => [])
  | .loop b => letsB b
  | _ => []

def letsArms : List Arm → List (String × Ty × Expr)
  | [] => []
  | .mk _ _ b :: arms => letsB b ++ letsArms arms
end

mutual
/-- The names `match` arms bind to the field `tail` of a variable, with the variable. -/
def tailsB : List Stmt → List (String × String)
  | [] => []
  | s :: r => tailsS s ++ tailsB r

def tailsS : Stmt → List (String × String)
  | .if_ _ t e => tailsB t ++ tailsB e
  | .match_ sc _ arms d =>
    (match sc with
      | .var y => arms.flatMap fun a => match a with
        | .mk _ bs _ => (bs.filter (·.1 == "tail")).map fun b => (y, b.2)
      | _ => []) ++
    tailsArms arms ++ (match d with | some b => tailsB b | none => [])
  | .loop b => tailsB b
  | _ => []

def tailsArms : List Arm → List (String × String)
  | [] => []
  | .mk _ _ b :: arms => tailsB b ++ tailsArms arms
end

/-- One round of adding names that hold lists. -/
def lvStep (f : FnDecl) (LV : List String) : List String :=
  LV ++ ((letsB f.body).filter (fun q => listy LV q.2.2 && notArrTy q.2.1 && !LV.contains q.1)).map (·.1) ++
    ((tailsB f.body).filter (fun q => LV.contains q.1 && !LV.contains q.2)).map (·.2)

/-- The analysis' names: the list parameters, and what holds lists because of them. -/
def coeK (f : FnDecl) : CoeK :=
  let lv0 := (f.params.filter (fun pt => isListTy pt.2)).map (·.1)
  { LV := (List.range ((letsB f.body).length + (tailsB f.body).length + 1)).foldl
      (fun LV _ => lvStep f LV) lv0
    SL := f.params ++ (letsB f.body).map (fun q => (q.1, q.2.1)) }

/-- The functions `unrecurse_sound` covers, as a computable check. -/
def shapeOk (f : FnDecl) (tys : Std.HashMap String Ty) : Bool :=
  let K := coeK f
  selfB f.name f.body && loopFreeB f.body && noContB f.body && noDeclB f.body &&
  cleanSelfB pureW f.name f.body && decide ((f.params.map (·.1) ++ bindersB f.body).Nodup) &&
  (refsB f.body).all (fun x => decide (x ∈ origNames f)) &&
  (origNames f).all (fun n => decide ('·' ∉ n.toList)) &&
  (passSites f).all (fun st => decide ("site" ∉ st.saved) && decide st.saved.Nodup &&
    st.saved.all fun y =>
      K.SL.any (fun q => q.1 == y && cls q.2 == cls (tyOfFn f tys y).get!) ||
      stableAt K.LV (tyOfFn f tys y).get! y) &&
  f.params.all (fun pt => !isListTy pt.2 || (passSites f).any (fun st => st.saved.contains pt.1)) &&
  f.params.all (fun pt => !K.LV.contains pt.1 || isListTy pt.2) &&
  f.params.all (fun pt => K.SL.all (fun q => q.1 != pt.1 || cls q.2 == cls pt.2 ||
    stableAt K.LV q.2 pt.1)) &&
  invOkB K.LV K.SL f.body && callsOkB (argsOk f.params K.LV K.SL) f.name f.body

theorem mn_list_arg {t : Ty} {a : Val} (ht : isListTy t = true)
    (ha : (∃ xs, a = .list xs) ∨ ∃ arr, a = .array arr) : ∃ xs, coerce t a = .list xs := by
  cases t <;> simp [isListTy] at ht
  rcases ha with ⟨xs, rfl⟩ | ⟨arr, rfl⟩
  · exact ⟨xs, rfl⟩
  · exact ⟨arr.toList, rfl⟩

/-- `unrecurse_sound` for a function that passes `shapeOk`, called with lists or arrays for its
list parameters. -/
theorem unrecurse_sound_of_shapeOk (f f' : FnDecl) (tys : Std.HashMap String Ty)
    (h : unrecurse f tys = some f') (hok : shapeOk f tys = true)
    (p q : Program) (hfn : p.fns[f.name]? = some f) (hq : q.fns[f.name]? = some f')
    (hlay : q.layouts = p.layouts)
    (as : List Val) (hdd : ∀ a ∈ as, DD a)
    (hargL : ∀ (j : Nat) (pt : String × Ty) (a : Val), f.params[j]? = some pt → as[j]? = some a →
      isListTy pt.2 = true → (∃ xs, a = .list xs) ∨ ∃ arr, a = .array arr)
    (v : Val) (fuel : Nat)
    (hrun : evalCall p f.name as fuel = .ok v) :
    ∃ fuel', evalCall q f.name as fuel' = .ok v := by
  simp only [shapeOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hself, hloop⟩, hcont⟩, hdecl⟩, hclean⟩, huniq⟩, hclosed⟩, hdot⟩, hsites⟩,
    hlist⟩, hpLV⟩, hpSL⟩, hiok⟩, hcok⟩ := hok
  refine unrecurse_sound f f' tys h hself hloop hcont hdecl hclean huniq hclosed hdot
    (fun st hst => (hsites st hst).1.1) (fun st hst => (hsites st hst).1.2)
    (fun p t hm => ?_) (coeK f)
    (fun pt hpt t ht => ?_) (fun st hst y hy => ?_) hiok hcok
    p q hfn hq hlay as hdd (fun j pt a hj ha hn => ?_) v fuel hrun
  · have := hlist _ hm
    simp only [isListTy, Bool.not_true, Bool.false_or, List.any_eq_true,
      List.contains_iff_mem] at this
    obtain ⟨st, hst, hp⟩ := this
    exact ⟨st, hst, hp⟩
  · have := hpSL pt hpt _ ht
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
    rcases this with (h1 | h1) | h1
    · exact absurd trivial h1
    · exact .inl h1
    · exact .inr h1
  · have := (hsites st hst).2 y hy
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at this
    rcases this with ⟨⟨y', t⟩, hm, rfl, hc⟩ | h1
    · exact .inl ⟨t, hm, hc⟩
    · exact .inr h1
  · have hl := hpLV pt (List.mem_of_getElem? hj)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hl
    have ht : isListTy pt.2 = true := by
      rcases hl with h1 | h1
      · rw [List.contains_iff_mem.mpr hn] at h1; cases h1
      · exact h1
    exact mn_list_arg ht (hargL j pt a hj ha ht)

#print axioms unrecurse_sound_of_shapeOk

end Correctness.Passes.UR
