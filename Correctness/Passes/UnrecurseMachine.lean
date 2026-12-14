import Correctness.Passes.UnrecurseRename
import Correctness.Passes.UnrecurseReturns

/-!
# Unrecurse: the unwinding loop

The rewritten function keeps, for each recursive call in progress, a *frame*: the call
site and the environment of the original function at that site. `UnwRel x Fs R` says what
the frames still owe: running the continuations of the frames `Fs`, innermost first, from a
callee result `x` ends in `R`. The loop keeps the frames in its own variables: the depth
`Fs.length`, one stack per saved variable (`stackVal`), and the stack of site numbers.

`copyBlock` is the code `unwindFrom` writes at a base case (Leanto/Unrecurse.lean), with
its fresh names as arguments, and `unw_copy` says it computes `UnwRel`.
-/

namespace Correctness.Passes.UR

open Leanto.IR Leanto.IR.Eval Correctness.Eval Correctness.Passes

/-- A recursive call in progress: the site it was made from, and the environment of the
original function there. -/
structure Frame where
  site : Nat
  env : Env

/-- The placeholder name of a saved variable's stack (renamed at the end of the pass). -/
def stackOf (v : String) : String := s!"{v}·stack"

/-- What the frames `Fs` owe: running the continuation of each, innermost first, from a
result `x` (the callee's, as the original returns it) ends in `R` (equal up to the
function's return coercion). -/
inductive UnwRel (lay : Layouts) (τ : Ty) (sites : List Site) : Val → List Frame → Val → Prop
  | nil {x R : Val} : x ≠ .undef → coerce τ x = coerce τ R → UnwRel lay τ sites x [] R
  | cons {x w R : Val} {fr : Frame} {Fs : List Frame} {st : Site} : x ≠ .undef →
      sites[fr.site]? = some st →
      Ex lay (.b ((st.rv, coerce τ x) :: fr.env) st.cont) (.fl (.ret w)) →
      UnwRel lay τ sites w Fs R → UnwRel lay τ sites x (fr :: Fs) R

/-- The stack of a saved variable `v`: its value in each frame whose site saves it,
innermost first. -/
def stackVal (sites : List Site) (v : String) (Fs : List Frame) : Val :=
  .list (Fs.filterMap fun fr => match sites[fr.site]? with
    | some st => if v ∈ st.saved then fr.env.lookup v else none
    | none => none)

/-- The stack of site numbers. -/
def siteVal (Fs : List Frame) : Val := .list (Fs.map fun fr => .nat fr.site)

/-- The code of one frame in a copy of the unwinding loop (`unwindFrom`'s `frames`): pop
the saved variables into fresh names, bind the call's result, run the continuation with
its locals renamed and its returns as `result := w; continue`. -/
def frameCode (tyOf : String → Option Ty) (τ : Ty) (result : String) (s : Site)
    (fresh renames : List (String × String)) : List Stmt :=
  let pops := fresh.flatMap fun (v, v') =>
    [Stmt.let_ v' (tyOf v).get! (.prim .stack_top [.var (stackOf v)]),
     .assign [(stackOf v, .prim .stack_pop [.var (stackOf v)])]]
  let block := [Stmt.let_ s.rv τ (.var result)] ++ returnsTo result [] s.cont
  let r (n : String) : String := (renames.lookup n <|> fresh.lookup n).getD n
  pops ++ renameBlock r block

/-- A copy of the unwinding loop from the base value `v` (`unwindFrom v`), its names given:
`result`, `site`, and for frame `i` the fresh names of its saved variables and locals. -/
def copyBlock (tyOf : String → Option Ty) (τ : Ty) (depth : String) (sites : List Site)
    (single : Bool) (v : Expr) (result site : String)
    (names : List (List (String × String) × List (String × String))) : List Stmt :=
  let frames := (sites.zip names).zipIdx.map fun ((s, fresh, renames), i) =>
    (i, frameCode tyOf τ result s fresh renames)
  let dispatch := frames.foldr (init := [Stmt.unreachable_]) fun (i, b) els =>
    if single then b else [.if_ (.prim .nat_eq [.var site, nat i]) b els]
  let popSite := if single then [] else
    [Stmt.let_ site .nat (.prim .stack_top [.var "site·stack"]),
     .assign [("site·stack", .prim .stack_pop [.var "site·stack"])]]
  [.var_ result τ v, .loop
    [.if_ (.prim .nat_eq [.var depth, nat 0]) [.return_ (.var result)]
      ([.assign [(depth, .prim .nat_sub [.var depth, nat 1])]] ++ popSite ++ dispatch)]]

/-- The block a frame's code renames (`unwindFrom`'s `block`). -/
def frameBlock (τ : Ty) (result : String) (s : Site) : List Stmt :=
  [Stmt.let_ s.rv τ (.var result)] ++ returnsTo result [] s.cont

/-- The names of copy `i` are what `unwindFrom` gives them: one fresh name per saved variable
and per local of the frame's block, in order. -/
def NamesFit (τ : Ty) (result : String) (sites : List Site)
    (names : List (List (String × String) × List (String × String))) : Prop :=
  names.length = sites.length ∧ ∀ (i : Nat) (s : Site) (fresh renames : List (String × String)),
    sites[i]? = some s →
    names[i]? = some (fresh, renames) →
    fresh.map (·.1) = s.saved ∧
    renames.map (·.1) = (localsOfBlock #[] (frameBlock τ result s)).toList.eraseDups

/-- The names a copy makes up. -/
def copyNames (result site : String)
    (names : List (List (String × String) × List (String × String))) : List String :=
  result :: site :: names.flatMap fun (fresh, renames) => fresh.map (·.2) ++ renames.map (·.2)

/-- A frame as the original function leaves it at a site: the continuation's names (those it
reads in the environment are saved, the ones it binds are new), and its saved values (bound,
not `undef`, unchanged by the coercion to their type). `On` holds of every name of the
original function. -/
def FrameOk (tyOf : String → Option Ty) (sites : List Site) (On : String → Prop)
    (fr : Frame) : Prop :=
  ∃ st : Site, sites[fr.site]? = some st ∧ (keys fr.env).Nodup ∧ (∀ k ∈ keys fr.env, On k) ∧
    On st.rv ∧ st.rv ∉ keys fr.env ∧ st.rv ∉ bindersB st.cont ∧
    (bindersB st.cont).Nodup ∧ (∀ x ∈ bindersB st.cont, On x ∧ x ∉ keys fr.env) ∧
    (∀ x ∈ refsB st.cont, On x ∧
      (x = st.rv ∨ x ∈ st.saved ∨ x ∈ bindersB st.cont ∨ x ∉ keys fr.env)) ∧
    loopFreeB st.cont = true ∧ cleanB (fun _ => true) st.cont = true ∧
    ∀ v ∈ st.saved, ∃ a, fr.env.lookup v = some a ∧ a ≠ .undef ∧ coerce (tyOf v).get! a = a

/-- The machine's environment holds the frames: the depth, a stack per saved variable, the
stack of sites (with more than one site). -/
def Holds (sites : List Site) (single : Bool) (depth : String) (M : Env) (Fs : List Frame) :
    Prop :=
  M.lookup depth = some (.nat Fs.length) ∧
  (∀ (i : Nat) (st : Site) (v : String), sites[i]? = some st → v ∈ st.saved → M.lookup (stackOf v) = some (stackVal sites v Fs)) ∧
  (single = false → M.lookup "site·stack" = some (siteVal Fs))

/-! ## Syntax: the identity renaming, `returnsTo`, the locals of call-free code -/

mutual
theorem unw_ren_id_e : ∀ e : Expr, renameExpr id e = e
  | .var _ => rfl
  | .lit _ => rfl
  | .call f as => by simp only [renameExpr, unw_ren_id_es as]
  | .prim op as => by simp only [renameExpr, unw_ren_id_es as]
  | .apply f as => by simp only [renameExpr, unw_ren_id_e f, unw_ren_id_es as]
  | .field e f => by simp only [renameExpr, unw_ren_id_e e]
  | .construct t c as => by simp only [renameExpr, unw_ren_id_fs as]
  | .lambda ps t b => by simp [renameExpr, unw_ren_id_b b]

theorem unw_ren_id_es : ∀ es : List Expr, renameExprs id es = es
  | [] => rfl
  | e :: es => by simp only [renameExprs, unw_ren_id_e e, unw_ren_id_es es]

theorem unw_ren_id_fs : ∀ fs : List (String × Expr), renameFields id fs = fs
  | [] => rfl
  | (n, e) :: fs => by simp only [renameFields, unw_ren_id_e e, unw_ren_id_fs fs]

theorem unw_ren_id_ts : ∀ fs : List (String × Expr), renameTargets id fs = fs
  | [] => rfl
  | (n, e) :: fs => by simp only [renameTargets, id, unw_ren_id_e e, unw_ren_id_ts fs]

theorem unw_ren_id_s : ∀ s : Stmt, renameStmt id s = s
  | .let_ n t e => by simp only [renameStmt, id, unw_ren_id_e e]
  | .var_ n t e => by simp only [renameStmt, id, unw_ren_id_e e]
  | .declare n t => rfl
  | .assign ts => by simp only [renameStmt, unw_ren_id_ts ts]
  | .match_ s t arms none => by simp only [renameStmt, unw_ren_id_e s, unw_ren_id_arms arms]
  | .match_ s t arms (some b) => by
    simp only [renameStmt, unw_ren_id_e s, unw_ren_id_arms arms, unw_ren_id_b b]
  | .if_ c t e => by simp only [renameStmt, unw_ren_id_e c, unw_ren_id_b t, unw_ren_id_b e]
  | .loop b => by simp only [renameStmt, unw_ren_id_b b]
  | .return_ e => by simp only [renameStmt, unw_ren_id_e e]
  | .continue_ => rfl
  | .unreachable_ => rfl

theorem unw_ren_id_b : ∀ bl : List Stmt, renameBlock id bl = bl
  | [] => rfl
  | s :: bl => by simp only [renameBlock, unw_ren_id_s s, unw_ren_id_b bl]

theorem unw_ren_id_arms : ∀ arms : List Arm, renameArms id arms = arms
  | [] => rfl
  | .mk c bs b :: arms => by simp [renameArms, unw_ren_id_b b, unw_ren_id_arms arms]
end

theorem unw_bindersB_append : ∀ A B : List Stmt, bindersB (A ++ B) = bindersB A ++ bindersB B
  | [], _ => rfl
  | s :: A, B => by simp [bindersB, unw_bindersB_append A B]

theorem unw_refsB_append : ∀ A B : List Stmt, refsB (A ++ B) = refsB A ++ refsB B
  | [], _ => rfl
  | s :: A, B => by simp [refsB, unw_refsB_append A B]

theorem unw_cleanB_append (W : Prim → Bool) : ∀ A B : List Stmt,
    cleanB W (A ++ B) = (cleanB W A && cleanB W B)
  | [], _ => rfl
  | s :: A, B => by simp [cleanB, unw_cleanB_append W A B, Bool.and_assoc]

mutual
theorem unw_rt_bind_b (result : String) : ∀ bl : List Stmt,
    bindersB (returnsTo result [] bl) = bindersB bl
  | [] => rfl
  | s :: bl => by
    simp only [returnsTo, unw_bindersB_append, bindersB, unw_rt_bind_s result s, unw_rt_bind_b result bl]

theorem unw_rt_bind_s (result : String) : ∀ s : Stmt,
    bindersB (returnsToStmt result [] s) = bindersS s
  | .return_ v => by simp [returnsToStmt, bindersB, bindersS]
  | .if_ c t e => by
    simp [returnsToStmt, bindersB, bindersS, unw_rt_bind_b result t, unw_rt_bind_b result e]
  | .match_ sc ty arms none => by
    simp [returnsToStmt, returnsToOpt, bindersB, bindersS, unw_rt_bind_arms result arms]
  | .match_ sc ty arms (some b) => by
    simp [returnsToStmt, returnsToOpt, bindersB, bindersS, unw_rt_bind_arms result arms,
      unw_rt_bind_b result b]
  | .let_ _ _ _ | .var_ _ _ _ | .declare _ _ | .assign _ | .loop _ | .continue_ | .unreachable_ => by
    simp [returnsToStmt, bindersB]

theorem unw_rt_bind_arms (result : String) : ∀ arms : List Arm,
    bindersArms (returnsToArms result [] arms) = bindersArms arms
  | [] => rfl
  | .mk c bs b :: arms => by
    simp [returnsToArms, bindersArms, unw_rt_bind_b result b, unw_rt_bind_arms result arms]
end

mutual
theorem unw_rt_refs_b (result : String) : ∀ bl : List Stmt, ∀ z ∈ refsB (returnsTo result [] bl),
    z = result ∨ z ∈ refsB bl
  | [], z, hz => by simp [returnsTo, refsB] at hz
  | s :: bl, z, hz => by
    simp only [returnsTo, unw_refsB_append, List.mem_append] at hz
    simp only [refsB, List.mem_append]
    rcases hz with hz | hz
    · exact (unw_rt_refs_s result s z hz).imp id Or.inl
    · exact (unw_rt_refs_b result bl z hz).imp id Or.inr

theorem unw_rt_refs_s (result : String) : ∀ s : Stmt, ∀ z ∈ refsB (returnsToStmt result [] s),
    z = result ∨ z ∈ refsS s
  | .return_ v, z, hz => by
    simp [returnsToStmt, refsB, refsS, refsFs] at hz ⊢; exact hz
  | .if_ c t e, z, hz => by
    simp only [returnsToStmt, refsB, refsS, List.append_nil, List.mem_append] at hz ⊢
    rcases hz with (hz | hz) | hz
    · exact Or.inr (Or.inl (Or.inl hz))
    · exact (unw_rt_refs_b result t z hz).imp id (fun h => Or.inl (Or.inr h))
    · exact (unw_rt_refs_b result e z hz).imp id Or.inr
  | .match_ sc ty arms none, z, hz => by
    simp only [returnsToStmt, returnsToOpt, refsB, refsS, List.append_nil, List.mem_append] at hz ⊢
    rcases hz with hz | hz
    · exact Or.inr (Or.inl hz)
    · exact (unw_rt_refs_arms result arms z hz).imp id Or.inr
  | .match_ sc ty arms (some b), z, hz => by
    simp only [returnsToStmt, returnsToOpt, refsB, refsS, List.append_nil, List.mem_append] at hz ⊢
    rcases hz with (hz | hz) | hz
    · exact Or.inr (Or.inl (Or.inl hz))
    · exact (unw_rt_refs_arms result arms z hz).imp id (fun h => Or.inl (Or.inr h))
    · exact (unw_rt_refs_b result b z hz).imp id Or.inr
  | .let_ _ _ _, z, hz | .var_ _ _ _, z, hz | .declare _ _, z, hz | .assign _, z, hz
  | .loop _, z, hz | .continue_, z, hz | .unreachable_, z, hz => by
    simp [returnsToStmt, refsB] at hz ⊢; exact Or.inr hz

theorem unw_rt_refs_arms (result : String) : ∀ arms : List Arm,
    ∀ z ∈ refsArms (returnsToArms result [] arms), z = result ∨ z ∈ refsArms arms
  | [], z, hz => by simp [returnsToArms, refsArms] at hz
  | .mk c bs b :: arms, z, hz => by
    simp only [returnsToArms, refsArms, List.mem_append] at hz ⊢
    rcases hz with hz | hz
    · exact (unw_rt_refs_b result b z hz).imp id Or.inl
    · exact (unw_rt_refs_arms result arms z hz).imp id Or.inr
end

mutual
theorem unw_rt_clean_b (W : Prim → Bool) (result : String) : ∀ bl : List Stmt,
    cleanB W bl = true → cleanB W (returnsTo result [] bl) = true
  | [], _ => rfl
  | s :: bl, h => by
    simp only [cleanB, Bool.and_eq_true] at h
    simp only [returnsTo, unw_cleanB_append, Bool.and_eq_true]
    exact ⟨unw_rt_clean_s W result s h.1, unw_rt_clean_b W result bl h.2⟩

theorem unw_rt_clean_s (W : Prim → Bool) (result : String) : ∀ s : Stmt,
    cleanS W s = true → cleanB W (returnsToStmt result [] s) = true
  | .return_ v, h => by
    simp only [cleanS] at h
    simp [returnsToStmt, cleanB, cleanS, cleanFs, h]
  | .if_ c t e, h => by
    simp only [cleanS, Bool.and_eq_true] at h
    simp [returnsToStmt, cleanB, cleanS, h.1.1, unw_rt_clean_b W result t h.1.2,
      unw_rt_clean_b W result e h.2]
  | .match_ sc ty arms none, h => by
    simp only [cleanS, Bool.and_eq_true] at h
    simp [returnsToStmt, returnsToOpt, cleanB, cleanS, h.1.1, unw_rt_clean_arms W result arms h.1.2]
  | .match_ sc ty arms (some b), h => by
    simp only [cleanS, Bool.and_eq_true] at h
    simp [returnsToStmt, returnsToOpt, cleanB, cleanS, h.1.1, unw_rt_clean_arms W result arms h.1.2,
      unw_rt_clean_b W result b h.2]
  | .let_ _ _ _, h | .var_ _ _ _, h | .declare _ _, h | .assign _, h
  | .loop _, h | .continue_, h | .unreachable_, h => by
    simp [returnsToStmt, cleanB, h]

theorem unw_rt_clean_arms (W : Prim → Bool) (result : String) : ∀ arms : List Arm,
    cleanArms W arms = true → cleanArms W (returnsToArms result [] arms) = true
  | [], _ => rfl
  | .mk c bs b :: arms, h => by
    simp only [cleanArms, Bool.and_eq_true] at h
    simp [returnsToArms, cleanArms, unw_rt_clean_b W result b h.1,
      unw_rt_clean_arms W result arms h.2]
end

theorem unw_foldl_push : ∀ (bs : List (String × String)) (acc : Array String),
    (bs.foldl (fun a (x : String × String) => a.push x.2) acc).toList = acc.toList ++ bs.map (·.2)
  | [], acc => by simp
  | (f, l) :: bs, acc => by
    simp only [List.foldl_cons]
    rw [unw_foldl_push bs]; simp

mutual
theorem unw_loc_e (W : Prim → Bool) : ∀ (e : Expr) (acc : Array String),
    cleanE W e = true → localsOfExpr acc e = acc
  | .var _, _, _ => by simp [localsOfExpr]
  | .lit _, _, _ => by simp [localsOfExpr]
  | .prim op as, acc, h => by
    simp only [cleanE, Bool.and_eq_true] at h
    simp only [localsOfExpr]; exact unw_loc_es W as acc h.2
  | .field e _, acc, h => by
    simp only [cleanE] at h; simp only [localsOfExpr]; exact unw_loc_e W e acc h
  | .construct _ _ as, acc, h => by
    simp only [cleanE] at h; simp only [localsOfExpr]; exact unw_loc_fs W as acc h
  | .call _ _, _, h | .apply _ _, _, h | .lambda _ _ _, _, h => by simp [cleanE] at h

theorem unw_loc_es (W : Prim → Bool) : ∀ (es : List Expr) (acc : Array String),
    cleanEs W es = true → localsOfExprs acc es = acc
  | [], _, _ => rfl
  | e :: es, acc, h => by
    simp only [cleanEs, Bool.and_eq_true] at h
    simp only [localsOfExprs, unw_loc_e W e acc h.1]; exact unw_loc_es W es acc h.2

theorem unw_loc_fs (W : Prim → Bool) : ∀ (es : List (String × Expr)) (acc : Array String),
    cleanFs W es = true → localsOfFields acc es = acc
  | [], _, _ => rfl
  | (_, e) :: es, acc, h => by
    simp only [cleanFs, Bool.and_eq_true] at h
    simp only [localsOfFields, unw_loc_e W e acc h.1]; exact unw_loc_fs W es acc h.2

theorem unw_loc_s (W : Prim → Bool) : ∀ (s : Stmt) (acc : Array String),
    cleanS W s = true → (localsOfStmt acc s).toList = acc.toList ++ bindersS s
  | .let_ n _ e, acc, h => by
    simp only [cleanS] at h; simp [localsOfStmt, bindersS, unw_loc_e W e _ h]
  | .var_ n _ e, acc, h => by
    simp only [cleanS] at h; simp [localsOfStmt, bindersS, unw_loc_e W e _ h]
  | .declare n _, acc, _ => by simp [localsOfStmt, bindersS]
  | .assign ts, acc, h => by
    simp only [cleanS] at h; simp [localsOfStmt, bindersS, unw_loc_fs W ts _ h]
  | .return_ e, acc, h => by
    simp only [cleanS] at h; simp [localsOfStmt, bindersS, unw_loc_e W e _ h]
  | .continue_, acc, _ => by simp [localsOfStmt, bindersS]
  | .unreachable_, acc, _ => by simp [localsOfStmt, bindersS]
  | .loop b, acc, h => by
    simp only [cleanS] at h; simp only [localsOfStmt, bindersS]; exact unw_loc_b W b acc h
  | .if_ c t e, acc, h => by
    simp only [cleanS, Bool.and_eq_true] at h
    simp only [localsOfStmt, bindersS, unw_loc_e W c _ h.1.1]
    rw [unw_loc_b W e _ h.2, unw_loc_b W t _ h.1.2, List.append_assoc]
  | .match_ sc _ arms none, acc, h => by
    simp only [cleanS, Bool.and_eq_true] at h
    simp only [localsOfStmt, bindersS, unw_loc_e W sc _ h.1.1, List.append_nil]
    exact unw_loc_arms W arms acc h.1.2
  | .match_ sc _ arms (some b), acc, h => by
    simp only [cleanS, Bool.and_eq_true] at h
    simp only [localsOfStmt, bindersS, unw_loc_e W sc _ h.1.1]
    rw [unw_loc_b W b _ h.2, unw_loc_arms W arms acc h.1.2, List.append_assoc]

theorem unw_loc_b (W : Prim → Bool) : ∀ (bl : List Stmt) (acc : Array String),
    cleanB W bl = true → (localsOfBlock acc bl).toList = acc.toList ++ bindersB bl
  | [], acc, _ => by simp [localsOfBlock, bindersB]
  | s :: bl, acc, h => by
    simp only [cleanB, Bool.and_eq_true] at h
    simp only [localsOfBlock, bindersB]
    rw [unw_loc_b W bl _ h.2, unw_loc_s W s acc h.1, List.append_assoc]

theorem unw_loc_arms (W : Prim → Bool) : ∀ (arms : List Arm) (acc : Array String),
    cleanArms W arms = true → (localsOfArms acc arms).toList = acc.toList ++ bindersArms arms
  | [], acc, _ => by simp [localsOfArms, bindersArms]
  | .mk _ bs b :: arms, acc, h => by
    simp only [cleanArms, Bool.and_eq_true] at h
    simp only [localsOfArms, bindersArms]
    rw [unw_loc_arms W arms _ h.2, unw_loc_b W b _ h.1, unw_foldl_push]
    simp
end

/-! ## The primitives of the loop -/

theorem unw_stackOf_inj {v u : String} (h : stackOf v = stackOf u) : v = u := by
  have h' : toString v = toString u := by simpa [stackOf] using h
  exact h'

theorem unw_ex_top {lay : Layouts} {E : Env} {n : String} {a : Val} {l : List Val}
    (h : E.lookup n = some (.list (a :: l))) :
    Ex lay (.e E (.prim .stack_top [.var n])) (.v a) :=
  Ex.prim (by simp [Strict]) (Ex.lcons (Ex.var h (by simp)) Ex.lnil)
    (fun ap q s _ => runM_evalPrim_pure ap _ _ _ (arms_stack_top ap a l) q s)
    (fun hd => by
      have := hd _ (List.mem_singleton_self _)
      cases this with | list _ h => exact h _ List.mem_cons_self)

theorem unw_ex_pop {lay : Layouts} {E : Env} {n : String} {a : Val} {l : List Val}
    (h : E.lookup n = some (.list (a :: l))) :
    Ex lay (.e E (.prim .stack_pop [.var n])) (.v (.list l)) :=
  Ex.prim (by simp [Strict]) (Ex.lcons (Ex.var h (by simp)) Ex.lnil)
    (fun ap q s _ => runM_evalPrim_pure ap _ _ _ (arms_stack_pop ap a l) q s)
    (fun hd => by
      have := hd _ (List.mem_singleton_self _)
      cases this with | list _ h => exact DD.list _ (fun v hv => h v (List.mem_cons_of_mem _ hv)))

theorem unw_ex_eq {lay : Layouts} {E : Env} {n : String} {a : Nat} (b : Nat)
    (h : E.lookup n = some (.nat a)) :
    Ex lay (.e E (.prim .nat_eq [.var n, Leanto.IR.nat b])) (.v (.bool (decide (a = b)))) :=
  Ex.prim (by simp [Strict]) (Ex.lcons (Ex.var h (by simp)) (Ex.lcons Ex.lit Ex.lnil))
    (fun ap q s _ => runM_evalPrim_pure ap _ _ _ (arms_nat_eq ap a b) q s)
    (fun _ => DD.bool _)

theorem unw_ex_sub {lay : Layouts} {E : Env} {n : String} {a : Nat} (b : Nat)
    (h : E.lookup n = some (.nat a)) :
    Ex lay (.e E (.prim .nat_sub [.var n, Leanto.IR.nat b])) (.v (.nat (a - b))) :=
  Ex.prim (by simp [Strict]) (Ex.lcons (Ex.var h (by simp)) (Ex.lcons Ex.lit Ex.lnil))
    (fun ap q s _ => runM_evalPrim_pure ap _ _ _ (arms_nat_sub ap a b) q s)
    (fun _ => DD.nat _)

theorem unw_mem_keys {E : Env} {n : String} {v : Val} (h : E.lookup n = some v) : n ∈ keys E := by
  by_cases hn : n ∈ keys E
  · exact hn
  · rw [(ren_lookup_none n E).mpr hn] at h; cases h

/-- One assignment `n := e`, its value known. -/
theorem unw_ex_assign1 {lay : Layouts} {E : Env} {n : String} {e : Expr} {x old : Val}
    (he : Ex lay (.e E e) (.v x)) (hn : E.lookup n = some old) :
    Ex lay (.s E (.assign [(n, e)])) (.fl (.next (assignVar.go n x E))) :=
  Ex.assign (vs := [(n, x)]) (Ex.fcons he Ex.fnil) (by
    intro nv hnv
    simp only [List.mem_singleton] at hnv
    subst hnv; exact unw_mem_keys hn)

theorem unw_lookup_go_eq {E : Env} {n : String} {x old : Val} (hn : E.lookup n = some old) :
    (assignVar.go n x E).lookup n = some x := by
  rw [ren_lookup_go]; simp [hn]

theorem unw_lookup_go_ne {E : Env} {n k : String} {x : Val} (hk : k ≠ n) :
    (assignVar.go n x E).lookup k = E.lookup k := by
  rw [ren_lookup_go]; simp [hk]

/-! ## Trimming -/

theorem unw_trim_idem (V : Env) (fl : Flow) : trimFlow V (trimFlow V fl) = trimFlow V fl := by
  cases fl with
  | ret v => rfl
  | next X =>
    simp only [trimFlow, List.drop_drop, List.length_drop, Flow.next.injEq]
    congr 1; omega
  | cont X =>
    simp only [trimFlow, List.drop_drop, List.length_drop, Flow.cont.injEq]
    congr 1; omega

theorem unw_trim2 (L L3 X : Env) (h1 : L.length ≤ L3.length) (h2 : L3.length ≤ X.length) :
    trimFlow L (trimFlow L3 (.cont X)) = trimFlow L (.cont X) := by
  simp only [trimFlow, List.drop_drop, List.length_drop, Flow.cont.injEq]
  congr 1; omega

/-! ## Popping the saved variables -/

/-- The pops of a frame's code. -/
def unw_pops (tyOf : String → Option Ty) (fl : List (String × String)) : List Stmt :=
  fl.flatMap fun (v, v') =>
    [Stmt.let_ v' (tyOf v).get! (.prim .stack_top [.var (stackOf v)]),
     .assign [(stackOf v, .prim .stack_pop [.var (stackOf v)])]]

theorem unw_pops_ex {lay : Layouts} (tyOf : String → Option Ty) :
    ∀ (fl : List (String × String)) (V : Env),
      (∀ p ∈ fl, ∃ a t, V.lookup (stackOf p.1) = some (.list (a :: t)) ∧
        coerce (tyOf p.1).get! a = a) →
      (fl.map (·.1)).Nodup → (fl.map (·.2)).Nodup →
      (∀ p ∈ fl, ∀ q ∈ fl, stackOf p.1 ≠ q.2) →
      ∃ V2, Ex lay (.b V (unw_pops tyOf fl)) (.fl (.next V2)) ∧
        keys V2 = (fl.map (·.2)).reverse ++ keys V ∧
        (∀ p ∈ fl, ∀ a t, V.lookup (stackOf p.1) = some (.list (a :: t)) →
          V2.lookup p.2 = some a ∧ V2.lookup (stackOf p.1) = some (.list t)) ∧
        (∀ k, (∀ p ∈ fl, k ≠ p.2 ∧ k ≠ stackOf p.1) → V2.lookup k = V.lookup k)
  | [], V, _, _, _, _ => ⟨V, Ex.bnil, by simp, by simp, fun _ _ => rfl⟩
  | (v, v') :: fl, V, hst, hn1, hn2, hd => by
    obtain ⟨a, t, hlk, hco⟩ := hst (v, v') List.mem_cons_self
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn1 hn2
    have hvv : stackOf v ≠ v' := hd (v, v') List.mem_cons_self (v, v') List.mem_cons_self
    let V' : Env := (v', a) :: V
    have hlk' : V'.lookup (stackOf v) = some (.list (a :: t)) := by
      simp only [V']; rw [lookup_ne _ _ hvv]; exact hlk
    let V'' := assignVar.go (stackOf v) (.list t) V'
    have hV'' : ∀ k, k ≠ stackOf v → V''.lookup k = V'.lookup k := fun k hk => unw_lookup_go_ne hk
    have hst' : ∀ p ∈ fl, ∃ a t, V''.lookup (stackOf p.1) = some (.list (a :: t)) ∧
        coerce (tyOf p.1).get! a = a := by
      intro p hp
      obtain ⟨a1, t1, h1, h2⟩ := hst p (List.mem_cons_of_mem _ hp)
      have hpv : p.1 ≠ v := fun e => hn1.1 ⟨p, hp, e⟩
      have hne1 : stackOf p.1 ≠ stackOf v := fun e => hpv (unw_stackOf_inj e)
      have hne2 : stackOf p.1 ≠ v' := hd p (List.mem_cons_of_mem _ hp) (v, v') List.mem_cons_self
      refine ⟨a1, t1, ?_, h2⟩
      rw [hV'' _ hne1]; simp only [V']; rw [lookup_ne _ _ hne2]; exact h1
    obtain ⟨V2, hex, hk, hab, hc⟩ := unw_pops_ex tyOf fl V'' hst' hn1.2 hn2.2
      (fun p hp q hq => hd p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq))
    refine ⟨V2, ?_, ?_, ?_, ?_⟩
    · have e : unw_pops tyOf ((v, v') :: fl) =
          Stmt.let_ v' (tyOf v).get! (.prim .stack_top [.var (stackOf v)]) ::
          Stmt.assign [(stackOf v, .prim .stack_pop [.var (stackOf v)])] :: unw_pops tyOf fl := rfl
      rw [e]
      have h1 := Ex.let_ (lay := lay) (n := v') (t := (tyOf v).get!) (unw_ex_top hlk)
      rw [hco] at h1
      exact Ex.bnext h1 (Ex.bnext (unw_ex_assign1 (unw_ex_pop hlk') hlk') hex)
    · rw [hk, ren_keys_go]; simp [keys, V']
    · intro p hp a1 t1 h1
      rcases List.mem_cons.mp hp with rfl | hp
      · rw [hlk] at h1; simp only [Option.some.injEq, Val.list.injEq, List.cons.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        have hq : ∀ q ∈ fl, v' ≠ q.2 ∧ v' ≠ stackOf q.1 := fun q hq =>
          ⟨fun e => hn2.1 ⟨q, hq, e.symm⟩,
           fun e => hd q (List.mem_cons_of_mem _ hq) (v, v') List.mem_cons_self e.symm⟩
        have hq2 : ∀ q ∈ fl, stackOf v ≠ q.2 ∧ stackOf v ≠ stackOf q.1 := fun q hq =>
          ⟨hd (v, v') List.mem_cons_self q (List.mem_cons_of_mem _ hq),
           fun e => hn1.1 ⟨q, hq, (unw_stackOf_inj e).symm⟩⟩
        refine ⟨?_, ?_⟩
        · rw [hc _ hq, hV'' _ hvv.symm]; simp only [V']; exact lookup_eq _ _ _
        · rw [hc _ hq2]; exact unw_lookup_go_eq hlk'
      · have hpv : p.1 ≠ v := fun e => hn1.1 ⟨p, hp, e⟩
        have hne1 : stackOf p.1 ≠ stackOf v := fun e => hpv (unw_stackOf_inj e)
        have hne2 : stackOf p.1 ≠ v' := hd p (List.mem_cons_of_mem _ hp) (v, v') List.mem_cons_self
        apply hab p hp
        rw [hV'' _ hne1]; simp only [V']; rw [lookup_ne _ _ hne2]; exact h1
    · intro k hk
      have h0 := hk (v, v') List.mem_cons_self
      rw [hc k (fun p hp => hk p (List.mem_cons_of_mem _ hp)), hV'' _ h0.2]
      simp only [V']; exact lookup_ne _ _ h0.1 _ _

/-! ## The dispatch on the site number -/

theorem unw_disp {lay : Layouts} (site : String) (g : Nat × List Stmt → List Stmt → List Stmt)
    (hg : ∀ j b els, g (j, b) els = [Stmt.if_ (.prim .nat_eq [.var site, Leanto.IR.nat j]) b els])
    (V : Env) (i : Nat) (b : List Stmt) (X : Env) (hs : V.lookup site = some (.nat i))
    (hb : Ex lay (.b V b) (.fl (.cont X))) :
    ∀ fs : List (Nat × List Stmt), (i, b) ∈ fs → (∀ p ∈ fs, p.1 = i → p.2 = b) →
      Ex lay (.b V (fs.foldr g [Stmt.unreachable_])) (.fl (trimFlow V (.cont X)))
  | [], h, _ => absurd h (List.not_mem_nil)
  | (j, b') :: fs, hm, hu => by
    rw [List.foldr_cons, hg]
    by_cases hj : j = i
    · subst hj
      have e : b' = b := hu _ List.mem_cons_self rfl
      subst e
      have hc := unw_ex_eq (lay := lay) j hs
      rw [decide_eq_true rfl] at hc
      exact Ex.bstop (Ex.if_t hc hb) (by simp [trimFlow])
    · have hc := unw_ex_eq (lay := lay) j hs
      rw [decide_eq_false (Ne.symm hj)] at hc
      have hm' : (i, b) ∈ fs := by
        rcases List.mem_cons.mp hm with h | h
        · exact absurd (congrArg Prod.fst h).symm hj
        · exact h
      have ih := unw_disp site g hg V i b X hs hb fs hm' (fun p hp => hu p (List.mem_cons_of_mem _ hp))
      have h2 := Ex.if_f (t := b') hc ih
      rw [unw_trim_idem] at h2
      exact Ex.bstop h2 (by simp [trimFlow])

/-! ## Lookups in a list of name pairs -/

theorem unw_lk_mem : ∀ (l : List (String × String)) (z : String), z ∈ l.map (·.1) →
    ∃ z', l.lookup z = some z' ∧ (z, z') ∈ l
  | [], _, h => by simp at h
  | (a, b) :: l, z, h => by
    by_cases hz : z = a
    · subst hz; exact ⟨b, by simp [List.lookup], List.mem_cons_self⟩
    · have h' : z ∈ l.map (·.1) := by
        simp only [List.map_cons, List.mem_cons] at h; exact h.resolve_left hz
      obtain ⟨z', h1, h2⟩ := unw_lk_mem l z h'
      exact ⟨z', by simp [List.lookup, beq_false_of_ne hz, h1], List.mem_cons_of_mem _ h2⟩

theorem unw_lk_none : ∀ (l : List (String × String)) (z : String), z ∉ l.map (·.1) →
    l.lookup z = none
  | [], _, _ => rfl
  | (a, b) :: l, z, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp [List.lookup, beq_false_of_ne h.1, unw_lk_none l z h.2]

theorem unw_snd_inj : ∀ (l : List (String × String)) (a b c : String), (l.map (·.2)).Nodup →
    (a, c) ∈ l → (b, c) ∈ l → a = b
  | [], _, _, _, _, h, _ => absurd h List.not_mem_nil
  | p :: l, a, b, c, hn, ha, hb => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rcases List.mem_cons.mp ha with ha | ha <;> rcases List.mem_cons.mp hb with hb | hb
    · rw [← ha] at hb; exact (Prod.mk.inj hb).1.symm
    · exact absurd ⟨(b, c), hb, by rw [← ha]⟩ hn.1
    · exact absurd ⟨(a, c), ha, by rw [← hb]⟩ hn.1
    · exact unw_snd_inj l a b c hn.2 ha hb

theorem unw_mem_snd {l : List (String × String)} {a c : String} (h : (a, c) ∈ l) :
    c ∈ l.map (·.2) := List.mem_map.mpr ⟨_, h, rfl⟩

theorem unw_mem_fst {l : List (String × String)} {a c : String} (h : (a, c) ∈ l) :
    a ∈ l.map (·.1) := List.mem_map.mpr ⟨_, h, rfl⟩

theorem unw_nodup_rev {l : List String} (h : l.Nodup) : l.reverse.Nodup :=
  (List.reverse_perm l).nodup_iff.mpr h

/-! ## One frame's code -/

theorem unw_fb_binders (τ : Ty) (result : String) (st : Site) :
    bindersB (frameBlock τ result st) = st.rv :: bindersB st.cont := by
  simp [frameBlock, bindersB, bindersS, unw_rt_bind_b]

theorem unw_fb_locals (τ : Ty) (result : String) (st : Site)
    (hcl : cleanB (fun _ => true) st.cont = true) :
    (localsOfBlock #[] (frameBlock τ result st)).toList = st.rv :: bindersB st.cont := by
  rw [unw_loc_b (fun _ => true), unw_fb_binders]
  · rfl
  · simp [frameBlock, cleanB, cleanS, cleanE, unw_rt_clean_b _ result _ hcl]

theorem unw_frame {lay : Layouts} {τ : Ty} {tyOf : String → Option Ty} {On : String → Prop}
    {result : String} {st : Site} {env : Env} {fresh renames : List (String × String)}
    {x y w : Val} {V : Env}
    (hfresh : fresh.map (·.1) = st.saved)
    (hren : renames.map (·.1) = (localsOfBlock #[] (frameBlock τ result st)).toList.eraseDups)
    (hsnd : (result :: (fresh.map (·.2) ++ renames.map (·.2))).Nodup)
    (hres : ¬ On result)
    (hkeys : (keys env).Nodup) (hOn : ∀ k ∈ keys env, On k) (hrvOn : On st.rv)
    (hrv1 : st.rv ∉ keys env) (hrv2 : st.rv ∉ bindersB st.cont) (hbn : (bindersB st.cont).Nodup)
    (hb : ∀ z ∈ bindersB st.cont, On z ∧ z ∉ keys env)
    (hr : ∀ z ∈ refsB st.cont, On z ∧
      (z = st.rv ∨ z ∈ st.saved ∨ z ∈ bindersB st.cont ∨ z ∉ keys env))
    (hlf : loopFreeB st.cont = true) (hcl : cleanB (fun _ => true) st.cont = true)
    (hsv : ∀ v ∈ st.saved, ∃ a, env.lookup v = some a ∧ a ≠ .undef ∧ coerce (tyOf v).get! a = a)
    (hsnd' : st.saved.Nodup)
    (hV : (keys V).Nodup) (hVres : V.lookup result = some y) (hy : y ≠ .undef)
    (hyx : coerce τ y = coerce τ x)
    (hVnew : ∀ k ∈ fresh.map (·.2) ++ renames.map (·.2), k ∉ keys V)
    (hVst : ∀ v ∈ st.saved, ∀ a, env.lookup v = some a →
      ∃ t, V.lookup (stackOf v) = some (.list (a :: t)))
    (hstres : ∀ v ∈ st.saved, stackOf v ≠ result)
    (H : Ex lay (.b ((st.rv, coerce τ x) :: env) st.cont) (.fl (.ret w))) :
    ∃ X, Ex lay (.b V (frameCode tyOf τ result st fresh renames)) (.fl (.cont X)) ∧
      (keys X).Nodup ∧ (∃ T, keys X = T ++ keys V) ∧ X.lookup result = some w ∧
      (∀ k ∈ keys V, k ≠ result → (∀ v ∈ st.saved, k ≠ stackOf v) → X.lookup k = V.lookup k) ∧
      (∀ v ∈ st.saved, ∀ a t, V.lookup (stackOf v) = some (.list (a :: t)) →
        X.lookup (stackOf v) = some (.list t)) := by
  -- names
  have hsnd1 : result ∉ fresh.map (·.2) ++ renames.map (·.2) := (List.nodup_cons.mp hsnd).1
  have hsnd2 := List.nodup_append.mp (List.nodup_cons.mp hsnd).2
  have hsavedOn : ∀ v ∈ st.saved, On v ∧ v ∈ keys env := by
    intro v hv
    obtain ⟨a, ha, _, _⟩ := hsv v hv
    have := unw_mem_keys ha
    exact ⟨hOn v this, this⟩
  have hOnne : ∀ z, On z → z ≠ result := fun z hz e => hres (e ▸ hz)
  have hkR : ∀ z, z ∈ renames.map (·.1) ↔ z = st.rv ∨ z ∈ bindersB st.cont := by
    intro z; rw [hren, List.mem_eraseDups, unw_fb_locals τ result st hcl]; simp
  let r : String → String := fun n => (renames.lookup n <|> fresh.lookup n).getD n
  let S : String → Bool := fun z => decide (z = result ∨ z = st.rv ∨ z ∈ st.saved ∨ z ∈ bindersB st.cont)
  have hr_res : r result = result := by
    have h1 : renames.lookup result = none := unw_lk_none _ _ (by
      rw [hkR]; rintro (h | h)
      · exact hOnne _ hrvOn h.symm
      · exact hOnne _ (hb _ h).1 rfl)
    have h2 : fresh.lookup result = none := unw_lk_none _ _ (by
      rw [hfresh]; intro h; exact hOnne _ (hsavedOn _ h).1 rfl)
    simp [r, h1, h2]
  have hr_R : ∀ z, z = st.rv ∨ z ∈ bindersB st.cont → (z, r z) ∈ renames := by
    intro z hz
    obtain ⟨z', h1, h2⟩ := unw_lk_mem renames z ((hkR z).mpr hz)
    simpa [r, h1] using h2
  have hr_F : ∀ z ∈ st.saved, (z, r z) ∈ fresh := by
    intro z hz
    have h1 : renames.lookup z = none := unw_lk_none _ _ (by
      rw [hkR]; rintro (h | h)
      · exact hrv1 (h ▸ (hsavedOn z hz).2)
      · exact (hb _ h).2 (hsavedOn z hz).2)
    obtain ⟨z', h2, h3⟩ := unw_lk_mem fresh z (hfresh ▸ hz)
    simpa [r, h1, h2] using h3
  have hS : ∀ z, S z = true ↔ (z = result ∨ z = st.rv ∨ z ∈ st.saved ∨ z ∈ bindersB st.cont) := by
    intro z; simp [S]
  -- where `r` sends the names of `S`
  have himg : ∀ z, S z = true → r z = result ∨ r z ∈ fresh.map (·.2) ∨ r z ∈ renames.map (·.2) := by
    intro z hz
    rcases (hS z).mp hz with h | h | h | h
    · subst h; exact Or.inl hr_res
    · exact Or.inr (Or.inr (unw_mem_snd (hr_R z (Or.inl h))))
    · exact Or.inr (Or.inl (unw_mem_snd (hr_F z h)))
    · exact Or.inr (Or.inr (unw_mem_snd (hr_R z (Or.inr h))))
  have hinj : ∀ a b, S a = true → S b = true → r a = r b → a = b := by
    have hdisj := hsnd2.2.2
    have key : ∀ z, S z = true →
        (z = result ∧ r z = result) ∨ ((z = st.rv ∨ z ∈ bindersB st.cont) ∧ (z, r z) ∈ renames) ∨
        (z ∈ st.saved ∧ (z, r z) ∈ fresh) := by
      intro z hz
      rcases (hS z).mp hz with h | h | h | h
      · subst h; exact Or.inl ⟨rfl, hr_res⟩
      · exact Or.inr (Or.inl ⟨Or.inl h, hr_R z (Or.inl h)⟩)
      · exact Or.inr (Or.inr ⟨h, hr_F z h⟩)
      · exact Or.inr (Or.inl ⟨Or.inr h, hr_R z (Or.inr h)⟩)
    intro a b ha hb' e
    rcases key a ha with ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;>
      rcases key b hb' with ⟨g1, g2⟩ | ⟨_, g2⟩ | ⟨_, g2⟩
    · rw [h1, g1]
    · exact absurd (List.mem_append_right _ (unw_mem_snd g2)) (by rw [← e, h2]; exact hsnd1)
    · exact absurd (List.mem_append_left _ (unw_mem_snd g2)) (by rw [← e, h2]; exact hsnd1)
    · exact absurd (List.mem_append_right _ (unw_mem_snd h2)) (by rw [e, g2]; exact hsnd1)
    · rw [e] at h2; exact unw_snd_inj _ _ _ _ hsnd2.2.1 h2 g2
    · rw [e] at h2; exact absurd rfl (hdisj _ (unw_mem_snd g2) _ (unw_mem_snd h2))
    · exact absurd (List.mem_append_left _ (unw_mem_snd h2)) (by rw [e, g2]; exact hsnd1)
    · rw [e] at h2; exact absurd rfl (hdisj _ (unw_mem_snd h2) _ (unw_mem_snd g2))
    · rw [e] at h2; exact unw_snd_inj _ _ _ _ hsnd2.1 h2 g2
  -- the original continuation, with `result` bound, then rewritten by `returnsTo`
  have hresenv : result ∉ keys env := fun h => hres (hOn _ h)
  have hrvres : st.rv ≠ result := hOnne _ hrvOn
  let U1 : Env := (st.rv, coerce τ x) :: (result, y) :: env
  have hU1n : (keys U1).Nodup := by
    simp only [U1, keys, List.map_cons, List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨hrvres, hrv1⟩, hresenv, hkeys⟩
  obtain ⟨fl1, hex1, hfl1⟩ := ren_sim id (fun z => decide (z ≠ result)) (fun a b _ _ h => h)
    _ _ _ H U1
    (by
      intro z hz
      simp only [decide_eq_true_eq] at hz
      by_cases h : z = st.rv
      · subst h; simp [U1]
      · simp [U1, List.lookup, beq_false_of_ne h, beq_false_of_ne hz])
    (by simp only [keys, List.map_cons, List.nodup_cons]; exact ⟨hrv1, hkeys⟩) hU1n
    (by
      intro z hz
      refine ⟨by simpa using hOnne _ (hb z hz).1, ?_⟩
      simp only [keys, List.map_cons, List.mem_cons, not_or]
      exact ⟨fun e => hrv2 (e ▸ hz), (hb z hz).2⟩)
    hbn
    (fun z hz => Or.inl (by simpa using hOnne _ (hr z hz).1))
  have hfl1' : fl1 = .ret w := by
    cases fl1 <;> simp [FlRel] at hfl1; rw [hfl1]
  subst hfl1'
  rw [unw_ren_id_b] at hex1
  obtain ⟨_, E', hex2, _, hE'res, _⟩ := rt_block result U1 st.cont w hex1
    (by simp [U1, keys]) hU1n (fun h => hOnne _ (hr _ h).1 rfl) (fun h => hOnne _ (hb _ h).1 rfl) hlf
  let E0 : Env := (result, y) :: env
  have hE0 : Ex lay (.b E0 (frameBlock τ result st)) (.fl (.cont E')) := by
    have h1 := Ex.let_ (lay := lay) (n := st.rv) (t := τ) (Ex.var (E := E0) (lookup_eq _ _ _) hy)
    rw [hyx] at h1
    exact Ex.bnext h1 hex2
  -- the pops
  obtain ⟨V2, hpops, hkV2, hpab, hpc⟩ := unw_pops_ex (lay := lay) tyOf fresh V
    (by
      intro p hp
      have hp1 : p.1 ∈ st.saved := hfresh ▸ unw_mem_fst (a := p.1) (c := p.2) hp
      obtain ⟨a, ha, _, hco⟩ := hsv _ hp1
      obtain ⟨t, ht⟩ := hVst _ hp1 a ha
      exact ⟨a, t, ht, hco⟩)
    (hfresh ▸ hsnd')
    hsnd2.1
    (by
      intro p hp q hq e
      have hp1 : p.1 ∈ st.saved := hfresh ▸ unw_mem_fst (a := p.1) (c := p.2) hp
      obtain ⟨a, ha, _, _⟩ := hsv _ hp1
      obtain ⟨t, ht⟩ := hVst _ hp1 a ha
      exact hVnew q.2 (List.mem_append_left _ (unw_mem_snd (a := q.1) hq)) (e ▸ unw_mem_keys ht))
  have hV2n : (keys V2).Nodup := by
    rw [hkV2]
    refine List.nodup_append.mpr ⟨unw_nodup_rev hsnd2.1, hV, ?_⟩
    intro a ha b hb' e
    exact hVnew a (List.mem_append_left _ (List.mem_reverse.mp ha)) (e ▸ hb')
  have hnotV2 : ∀ k ∈ renames.map (·.2), V2.lookup k = none := by
    intro k hk
    apply (ren_lookup_none k V2).mpr
    rw [hkV2]; intro hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hsnd2.2.2 _ (List.mem_reverse.mp hm) _ hk rfl
    · exact hVnew k (List.mem_append_right _ hk) hm
  have hV2res : V2.lookup result = some y := by
    rw [hpc]; exact hVres
    intro p hp
    have hp1 : p.1 ∈ st.saved := hfresh ▸ unw_mem_fst (a := p.1) (c := p.2) hp
    exact ⟨fun e => hsnd1 (List.mem_append_left _ (e ▸ unw_mem_snd (a := p.1) hp)),
      fun e => hstres _ hp1 e.symm⟩
  -- the renamed block
  have hpre : ren_Pre r S E0 V2 (bindersB (frameBlock τ result st)) (refsB (frameBlock τ result st)) := by
    rw [unw_fb_binders]
    refine ⟨?_, ?_, hV2n, ?_, ?_, ?_⟩
    · intro z hz
      rcases (hS z).mp hz with h | h | h | h
      · subst h; rw [hr_res, hV2res]; simp [E0]
      · have e1 : E0.lookup z = none := by
          subst h; simp only [E0]; rw [lookup_ne _ _ hrvres]
          exact (ren_lookup_none _ _).mpr hrv1
        rw [e1]; exact hnotV2 _ (unw_mem_snd (hr_R z (Or.inl h)))
      · obtain ⟨a, ha, _, _⟩ := hsv z h
        obtain ⟨t, ht⟩ := hVst z h a ha
        have e1 : E0.lookup z = some a := by
          simp only [E0]; rw [lookup_ne _ _ (hOnne _ (hsavedOn z h).1)]; exact ha
        rw [e1]; exact (hpab _ (hr_F z h) a t ht).1
      · have e1 : E0.lookup z = none := by
          simp only [E0]; rw [lookup_ne _ _ (hOnne _ (hb z h).1)]
          exact (ren_lookup_none _ _).mpr (hb z h).2
        rw [e1]; exact hnotV2 _ (unw_mem_snd (hr_R z (Or.inr h)))
    · simp only [E0, keys, List.map_cons, List.nodup_cons]; exact ⟨hresenv, hkeys⟩
    · intro z hz
      have hzE : z ∉ keys E0 := by
        simp only [E0, keys, List.map_cons, List.mem_cons, not_or]
        rcases List.mem_cons.mp hz with h | h
        · subst h; exact ⟨hrvres, hrv1⟩
        · exact ⟨hOnne _ (hb z h).1, (hb z h).2⟩
      rcases List.mem_cons.mp hz with h | h
      · exact ⟨(hS z).mpr (Or.inr (Or.inl h)), hzE⟩
      · exact ⟨(hS z).mpr (Or.inr (Or.inr (Or.inr h))), hzE⟩
    · exact List.nodup_cons.mpr ⟨hrv2, hbn⟩
    · intro z hz
      by_cases hin : z = result ∨ z = st.rv ∨ z ∈ st.saved ∨ z ∈ bindersB st.cont
      · exact Or.inl ((hS z).mpr hin)
      · right
        simp only [not_or] at hin
        obtain ⟨h1, h2, h3, h4⟩ := hin
        have hzc : z ∈ refsB st.cont := by
          simp only [frameBlock, List.singleton_append, refsB, refsS, refsE] at hz
          rcases List.mem_cons.mp hz with h | h
          · exact absurd h h1
          · exact (unw_rt_refs_b result _ z h).resolve_left h1
        have hk : z ∉ keys env := by
          rcases (hr z hzc).2 with h | h | h | h
          · exact absurd h h2
          · exact absurd h h3
          · exact absurd h h4
          · exact h
        refine ⟨?_, ?_⟩
        · simp only [E0, keys, List.map_cons, List.mem_cons, not_or]; exact ⟨h1, hk⟩
        · simp only [List.mem_cons, not_or]; exact ⟨h2, h4⟩
  obtain ⟨fl', hex3, hFR⟩ := (ren_aux r S hinj hE0) V2 hpre
  cases fl' with
  | ret _ => exact hFR.elim
  | next _ => exact hFR.elim
  | cont X =>
  obtain ⟨hLk, _, hXn, hJunk, kP, _, hkX, _⟩ := hFR
  have hcode : frameCode tyOf τ result st fresh renames =
      unw_pops tyOf fresh ++ renameBlock r (frameBlock τ result st) := rfl
  have hnotimg : ∀ k ∈ keys V, k ≠ result → ∀ z, S z = true → r z ≠ k := by
    intro k hk hkr z hz e
    rcases himg z hz with h | h | h
    · exact hkr (e ▸ h)
    · exact hVnew k (List.mem_append_left _ (e ▸ h)) hk
    · exact hVnew k (List.mem_append_right _ (e ▸ h)) hk
  refine ⟨X, ?_, hXn, ⟨kP.map r ++ (fresh.map (·.2)).reverse, ?_⟩, ?_, ?_, ?_⟩
  · rw [hcode]; exact rt_append_next _ _ _ _ _ hpops hex3
  · rw [hkX, hkV2, List.append_assoc]
  · have := hLk result ((hS result).mpr (Or.inl rfl))
    rw [hr_res] at this; rw [this]; exact hE'res
  · intro k hk hkr hks
    rw [hJunk k (hnotimg k hk hkr)]
    apply hpc
    intro p hp
    have hp1 : p.1 ∈ st.saved := hfresh ▸ unw_mem_fst (a := p.1) (c := p.2) hp
    exact ⟨fun e => hVnew p.2 (List.mem_append_left _ (unw_mem_snd (a := p.1) hp)) (e ▸ hk),
      hks _ hp1⟩
  · intro v hv a t ht
    have hk := unw_mem_keys ht
    rw [hJunk _ (hnotimg _ hk (hstres v hv))]
    exact (hpab _ (hr_F v hv) a t ht).2

/-! ## The names of a copy -/

theorem unw_flatMap_nodup {f : (List (String × String) × List (String × String)) → List String} :
    ∀ (l : List (List (String × String) × List (String × String))) p, p ∈ l →
      (l.flatMap f).Nodup → (f p).Nodup
  | [], _, h, _ => absurd h List.not_mem_nil
  | a :: l, p, hp, hn => by
    rw [List.flatMap_cons] at hn
    have := List.nodup_append.mp hn
    rcases List.mem_cons.mp hp with rfl | hp
    · exact this.1
    · exact unw_flatMap_nodup l p hp this.2.1

theorem unw_names_frame {result site : String}
    {names : List (List (String × String) × List (String × String))} {i : Nat}
    {fresh renames : List (String × String)} (h : names[i]? = some (fresh, renames))
    (hn : (copyNames result site names).Nodup) :
    (result :: (fresh.map (·.2) ++ renames.map (·.2))).Nodup ∧
      site ∉ fresh.map (·.2) ++ renames.map (·.2) ∧
      ∀ k ∈ fresh.map (·.2) ++ renames.map (·.2), k ∈ copyNames result site names := by
  have hm := List.mem_of_getElem? h
  have hin : ∀ k ∈ fresh.map (·.2) ++ renames.map (·.2),
      k ∈ names.flatMap fun (p : List (String × String) × List (String × String)) =>
        p.1.map (·.2) ++ p.2.map (·.2) :=
    fun k hk => List.mem_flatMap.mpr ⟨_, hm, hk⟩
  simp only [copyNames, List.nodup_cons, List.mem_cons, not_or] at hn
  refine ⟨List.nodup_cons.mpr ⟨fun hk => hn.1.2 (hin _ hk), ?_⟩, fun hk => hn.2.1 (hin _ hk), ?_⟩
  · exact unw_flatMap_nodup (f := fun p => p.1.map (·.2) ++ p.2.map (·.2)) _ _ hm hn.2.2
  · intro k hk
    simp only [copyNames, List.mem_cons]
    exact Or.inr (Or.inr (hin k hk))

/-- The loop's body in a copy. -/
def unw_body (tyOf : String → Option Ty) (τ : Ty) (depth : String) (sites : List Site)
    (single : Bool) (result site : String)
    (names : List (List (String × String) × List (String × String))) : List Stmt :=
  let frames := (sites.zip names).zipIdx.map fun ((s, fresh, renames), i) =>
    (i, frameCode tyOf τ result s fresh renames)
  let dispatch := frames.foldr (init := [Stmt.unreachable_]) fun (i, b) els =>
    if single then b else [.if_ (.prim .nat_eq [.var site, nat i]) b els]
  let popSite := if single then [] else
    [Stmt.let_ site .nat (.prim .stack_top [.var "site·stack"]),
     .assign [("site·stack", .prim .stack_pop [.var "site·stack"])]]
  [.if_ (.prim .nat_eq [.var depth, nat 0]) [.return_ (.var result)]
    ([.assign [(depth, .prim .nat_sub [.var depth, nat 1])]] ++ popSite ++ dispatch)]

theorem unw_copy_eq (tyOf : String → Option Ty) (τ : Ty) (depth : String) (sites : List Site)
    (single : Bool) (v : Expr) (result site : String)
    (names : List (List (String × String) × List (String × String))) :
    copyBlock tyOf τ depth sites single v result site names =
      [.var_ result τ v, .loop (unw_body tyOf τ depth sites single result site names)] := rfl

/-! ## The loop -/

theorem unw_sv_in (sites : List Site) (v : String) (fr : Frame) (Fs : List Frame)
    {st : Site} (hst : sites[fr.site]? = some st) (hv : v ∈ st.saved) {a : Val}
    (ha : fr.env.lookup v = some a) :
    ∃ l, stackVal sites v Fs = .list l ∧ stackVal sites v (fr :: Fs) = .list (a :: l) := by
  refine ⟨_, rfl, ?_⟩
  simp [stackVal, hst, hv, ha]

theorem unw_sv_out (sites : List Site) (v : String) (fr : Frame) (Fs : List Frame)
    {st : Site} (hst : sites[fr.site]? = some st) (hv : v ∉ st.saved) :
    stackVal sites v (fr :: Fs) = stackVal sites v Fs := by
  simp [stackVal, hst, hv]

theorem unw_loop {lay : Layouts} {τ : Ty} {depth : String} {sites : List Site} {single : Bool}
    {tyOf : String → Option Ty} {On : String → Prop} {result site : String}
    {names : List (List (String × String) × List (String × String))}
    (hsingle : single = true ↔ sites.length = 1)
    (hsaved : ∀ (i : Nat) (st : Site), sites[i]? = some st →
      st.saved.Nodup ∧ (single = false → "site" ∉ st.saved))
    (hnames : NamesFit τ result sites names)
    (hnodup : (copyNames result site names).Nodup)
    (hnew : ∀ k ∈ copyNames result site names, ¬ On k) :
    ∀ (Fs : List Frame) (M : Env) (x y R : Val), (keys M).Nodup →
      (∀ k ∈ copyNames result site names, k ∉ keys M) →
      Holds sites single depth M Fs → (∀ fr ∈ Fs, FrameOk tyOf sites On fr) →
      y ≠ .undef → coerce τ y = coerce τ x → UnwRel lay τ sites x Fs R →
      ∃ R', Ex lay (.lp ((result, y) :: M) (unw_body tyOf τ depth sites single result site names))
        (.fl (.ret R')) ∧ coerce τ R' = coerce τ R := by
  have hres : ¬ On result := hnew result (by simp [copyNames])
  intro Fs
  induction Fs with
  | nil =>
    intro M x y R hM hcn hH _ hy hyx hU
    cases hU with
    | nil hx hxR =>
    have hresM : result ∉ keys M := hcn result (by simp [copyNames])
    have hdM : M.lookup depth = some (.nat 0) := hH.1
    have hdr : depth ≠ result := fun e => hresM (e ▸ unw_mem_keys hdM)
    have hc := unw_ex_eq (lay := lay) 0 (E := (result, y) :: M) (by rw [lookup_ne _ _ hdr]; exact hdM)
    rw [decide_eq_true rfl] at hc
    refine ⟨y, ?_, hyx.trans hxR⟩
    exact Ex.lp_ret (fl := .ret y)
      (Ex.bstop (Ex.if_t hc (Ex.bstop (Ex.ret (Ex.var (lookup_eq _ _ _) hy)) (by simp)))
        (by simp))
      rfl
  | cons fr Fs ih =>
    intro M x y R hM hcn hH hF hy hyx hU
    cases hU with
    | @cons _ w _ _ _ _ hx hst H hrest =>
    -- the frame and its names
    obtain ⟨st', hst', hkeys, hOn, hrvOn, hrv1, hrv2, hbn, hb, hr, hlf, hcl, hsv⟩ :=
      hF fr List.mem_cons_self
    have e := hst'.symm.trans hst
    simp only [Option.some.injEq] at e
    subst e
    have hlt : fr.site < names.length := by
      rw [hnames.1]; exact (List.getElem?_eq_some_iff.mp hst).1
    obtain ⟨⟨fresh, renames⟩, hnm⟩ : ∃ p, names[fr.site]? = some p :=
      ⟨names[fr.site], List.getElem?_eq_getElem hlt⟩
    obtain ⟨hfresh, hren⟩ := hnames.2 fr.site st' fresh renames hst hnm
    obtain ⟨hfn, hsitefr, hfin⟩ := unw_names_frame hnm hnodup
    have hsnd' := (hsaved fr.site st' hst).1
    -- the machine's names
    have hresM : result ∉ keys M := hcn result (by simp [copyNames])
    have hsiteM : site ∉ keys M := hcn site (by simp [copyNames])
    have hsiter : site ≠ result := by
      intro e; simp only [copyNames, List.nodup_cons, List.mem_cons] at hnodup
      exact hnodup.1 (Or.inl e.symm)
    have hdM : M.lookup depth = some (.nat (Fs.length + 1)) := hH.1
    have hdkeys : depth ∈ keys M := unw_mem_keys hdM
    have hdr : depth ≠ result := fun e => hresM (e ▸ hdkeys)
    have hds : depth ≠ site := fun e => hsiteM (e ▸ hdkeys)
    have hstM : ∀ (i : Nat) (st : Site) (u : String), sites[i]? = some st → u ∈ st.saved →
        M.lookup (stackOf u) = some (stackVal sites u (fr :: Fs)) := hH.2.1
    have hstd : ∀ (i : Nat) (st : Site) (u : String), sites[i]? = some st → u ∈ st.saved →
        stackOf u ≠ depth := by
      intro i st u h1 h2 e
      have := hstM i st u h1 h2; rw [e, hdM] at this; simp [stackVal] at this
    have hstss : ∀ (i : Nat) (st : Site) (u : String), sites[i]? = some st → u ∈ st.saved →
        single = false → stackOf u ≠ "site·stack" := by
      intro i st u h1 h2 hs e
      have : u = "site" := unw_stackOf_inj (e.trans rfl)
      exact (hsaved i st h1).2 hs (this ▸ h2)
    have hssd : single = false → "site·stack" ≠ depth := by
      intro hs e
      have := hH.2.2 hs; rw [e, hdM] at this; simp [siteVal] at this
    have hssk : single = false → "site·stack" ∈ keys M := fun hs => unw_mem_keys (hH.2.2 hs)
    let L : Env := (result, y) :: M
    have hLn : (keys L).Nodup := by
      simp only [L, keys, List.map_cons, List.nodup_cons]; exact ⟨hresM, hM⟩
    have hdL : L.lookup depth = some (.nat (Fs.length + 1)) := by
      simp only [L]; rw [lookup_ne _ _ hdr]; exact hdM
    let L1 := assignVar.go depth (.nat Fs.length) L
    have hA1 : Ex lay (.s L (.assign [(depth, .prim .nat_sub [.var depth, Leanto.IR.nat 1])]))
        (.fl (.next L1)) := by
      have := unw_ex_assign1 (unw_ex_sub (lay := lay) 1 hdL) hdL
      rw [Nat.add_sub_cancel] at this; exact this
    have hL1 : ∀ k, k ≠ depth → L1.lookup k = L.lookup k := fun k hk => unw_lookup_go_ne hk
    have hL1d : L1.lookup depth = some (.nat Fs.length) := unw_lookup_go_eq hdL
    have hkL1 : keys L1 = keys L := ren_keys_go _ _ _
    have hc := unw_ex_eq (lay := lay) 0 hdL
    rw [decide_eq_false (by omega)] at hc
    -- the environment the frame's code starts from, with the site popped
    have hcase : ∃ V : Env, (keys V = keys L ∨ keys V = site :: keys L) ∧
        (∀ k, k ≠ depth → (single = false → k ≠ "site·stack") → k ≠ site →
          V.lookup k = L.lookup k) ∧
        V.lookup depth = some (.nat Fs.length) ∧
        (single = false → V.lookup "site·stack" = some (siteVal Fs)) ∧
        ∀ X, Ex lay (.b V (frameCode tyOf τ result st' fresh renames)) (.fl (.cont X)) →
          V.length ≤ X.length →
          Ex lay (.b L (unw_body tyOf τ depth sites single result site names))
            (.fl (trimFlow L (.cont X))) := by
      rcases Bool.eq_false_or_eq_true single with hs | hs
      · -- one site: no site number
        subst hs
        obtain ⟨s0, rfl⟩ := List.length_eq_one_iff.mp (hsingle.mp rfl)
        obtain ⟨n0, rfl⟩ := List.length_eq_one_iff.mp (hnames.1.trans rfl)
        have h0 : fr.site = 0 := by
          have := (List.getElem?_eq_some_iff.mp hst).1; simp at this; omega
        rw [h0] at hst hnm
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hst hnm
        subst hst hnm
        refine ⟨L1, Or.inl hkL1, fun k hk _ _ => hL1 k hk, hL1d, fun h => absurd h (by simp),
          fun X hX _ => ?_⟩
        exact Ex.bstop (Ex.if_f hc (rt_append_next [_] _ L L1 _ (Ex.bnext hA1 Ex.bnil) hX))
          (by simp [trimFlow])
      · -- several sites: pop the site number, dispatch on it
        subst hs
        let L2 : Env := (site, .nat fr.site) :: L1
        have hssL1 : L1.lookup "site·stack" = some (siteVal (fr :: Fs)) := by
          rw [hL1 _ (hssd rfl)]; simp only [L]
          rw [lookup_ne _ _ (fun e => hresM (by rw [← e]; exact hssk rfl))]; exact hH.2.2 rfl
        have hss1 : L1.lookup "site·stack" =
            some (.list (.nat fr.site :: Fs.map fun fr => .nat fr.site)) := by
          rw [hssL1]; rfl
        have hsitess : site ≠ "site·stack" := fun e => hsiteM (e ▸ hssk rfl)
        have hss2 : L2.lookup "site·stack" =
            some (.list (.nat fr.site :: Fs.map fun fr => .nat fr.site)) := by
          simp only [L2]; rw [lookup_ne _ _ hsitess.symm]; exact hss1
        let L3 := assignVar.go "site·stack" (.list (Fs.map fun fr => .nat fr.site)) L2
        have hP1 : Ex lay (.s L1 (.let_ site .nat (.prim .stack_top [.var "site·stack"])))
            (.fl (.next L2)) := Ex.let_ (unw_ex_top hss1)
        have hP2 : Ex lay (.s L2 (.assign [("site·stack", .prim .stack_pop [.var "site·stack"])]))
            (.fl (.next L3)) := unw_ex_assign1 (unw_ex_pop hss2) hss2
        have hL3 : ∀ k, k ≠ "site·stack" → L3.lookup k = L2.lookup k :=
          fun k hk => unw_lookup_go_ne hk
        have hL3site : L3.lookup site = some (.nat fr.site) := by
          rw [hL3 _ hsitess]; exact lookup_eq _ _ _
        refine ⟨L3, Or.inr (by
            simp only [L3]; rw [ren_keys_go]; simp only [L2, keys, List.map_cons]
            exact congrArg _ hkL1), ?_, ?_,
          ?_, fun X hX _ => ?_⟩
        · intro k hk hk2 hk3
          rw [hL3 _ (hk2 rfl)]; simp only [L2]; rw [lookup_ne _ _ hk3]; exact hL1 k hk
        · rw [hL3 _ (hssd rfl).symm]; simp only [L2]; rw [lookup_ne _ _ hds]; exact hL1d
        · intro _; exact unw_lookup_go_eq hss2
        · have hd := unw_disp (lay := lay) site
            (fun (i, b) els => if false = true then b else
              [.if_ (.prim .nat_eq [.var site, Leanto.IR.nat i]) b els])
            (fun j b els => rfl) L3 fr.site
            (frameCode tyOf τ result st' fresh renames) X hL3site hX
            ((sites.zip names).zipIdx.map fun ((s, fresh, renames), i) =>
              (i, frameCode tyOf τ result s fresh renames))
            (List.mem_map.mpr ⟨((st', (fresh, renames)), fr.site),
              List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_zip_eq_some, hst, hnm]), rfl⟩)
            (by
              intro p hp hp1
              obtain ⟨⟨⟨s', f', r'⟩, j⟩, hq, rfl⟩ := List.mem_map.mp hp
              simp only at hp1
              subst hp1
              have := List.mem_zipIdx_iff_getElem?.mp hq
              simp only [List.getElem?_zip_eq_some, hst, hnm, Option.some.injEq] at this
              obtain ⟨rfl, h2⟩ := this
              simp only [Prod.mk.injEq] at h2
              obtain ⟨rfl, rfl⟩ := h2
              rfl)
          have hA := rt_append_next [_] _ L L1 _ (Ex.bnext hA1 Ex.bnil)
            (rt_append_next [_, _] _ L1 L3 _ (Ex.bnext hP1 (Ex.bnext hP2 Ex.bnil)) hd)
          have hlen1 : L.length ≤ L3.length := by
            simp only [L3, L2, assignGo_length, L1, List.length_cons]; omega
          have hif := Ex.if_f (t := [.return_ (.var result)]) hc hA
          rw [unw_trim2 _ _ _ hlen1 ‹_›] at hif
          exact Ex.bstop hif (by simp [trimFlow])
    obtain ⟨V, hkV, hVlk, hVd, hVss, hbody⟩ := hcase
    have hsitekL : site ∉ keys L := by
      simp only [L, keys, List.map_cons, List.mem_cons, not_or]; exact ⟨hsiter, hsiteM⟩
    have hVn : (keys V).Nodup := by
      rcases hkV with h | h <;> rw [h]
      · exact hLn
      · exact List.nodup_cons.mpr ⟨hsitekL, hLn⟩
    have hVM : ∀ k ∈ keys M, k ≠ depth → (single = false → k ≠ "site·stack") →
        V.lookup k = M.lookup k := by
      intro k hk h1 h2
      have hkr : k ≠ result := fun e => hresM (by rw [← e]; exact hk)
      rw [hVlk k h1 h2 (fun e => hsiteM (e ▸ hk))]; simp only [L]; exact lookup_ne _ _ hkr _ _
    have hVres : V.lookup result = some y := by
      rw [hVlk result hdr.symm (fun hs e => hresM (e ▸ hssk hs)) hsiter.symm]
      exact lookup_eq _ _ _
    have hkeysV : ∀ k, k ∈ keys V → k ∈ keys L ∨ k = site := by
      intro k hk
      rcases hkV with h | h <;> rw [h] at hk
      · exact Or.inl hk
      · rcases List.mem_cons.mp hk with h' | h'
        · exact Or.inr h'
        · exact Or.inl h'
    have hinV : ∀ k ∈ keys M, k ∈ keys V := by
      intro k hk
      have hkL : k ∈ keys L := by
        simp only [L, keys, List.map_cons, List.mem_cons]; exact Or.inr hk
      rcases hkV with h | h <;> rw [h]
      · exact hkL
      · exact List.mem_cons_of_mem _ hkL
    have hVnew : ∀ k ∈ fresh.map (·.2) ++ renames.map (·.2), k ∉ keys V := by
      intro k hk hkV'
      rcases hkeysV k hkV' with h | h
      · simp only [L, keys, List.map_cons, List.mem_cons] at h
        rcases h with h | h
        · exact (List.nodup_cons.mp hfn).1 (h ▸ hk)
        · exact hcn k (hfin k hk) h
      · exact hsitefr (h ▸ hk)
    have hstk : ∀ (i : Nat) (st : Site) (u : String), sites[i]? = some st → u ∈ st.saved →
        stackOf u ∈ keys M := fun i st u h1 h2 => unw_mem_keys (hstM i st u h1 h2)
    have hVst : ∀ v ∈ st'.saved, ∀ a, fr.env.lookup v = some a →
        ∃ t, V.lookup (stackOf v) = some (.list (a :: t)) := by
      intro v hv a ha
      obtain ⟨l, _, hl⟩ := unw_sv_in sites v fr Fs hst hv ha
      refine ⟨l, ?_⟩
      rw [hVM _ (hstk _ _ _ hst hv) (hstd _ _ _ hst hv) (hstss _ _ _ hst hv), hstM _ _ _ hst hv, hl]
    have hstres : ∀ v ∈ st'.saved, stackOf v ≠ result :=
      fun v hv e => hresM (e ▸ hstk _ _ _ hst hv)
    obtain ⟨X, hX, hXn, ⟨T, hkX⟩, hXres, hXkeep, hXpop⟩ := unw_frame (lay := lay) (On := On)
      hfresh hren hfn hres hkeys hOn hrvOn hrv1 hrv2 hbn hb hr hlf hcl hsv hsnd' hVn hVres hy hyx
      hVnew hVst hstres H
    have hlen : V.length ≤ X.length := by
      have := congrArg List.length hkX
      simp only [keys, List.length_map, List.length_append] at this; omega
    have hb1 := hbody X hX hlen
    -- the environment the next iteration starts from
    obtain ⟨P', hP'⟩ : ∃ P', keys X = P' ++ keys L := by
      rcases hkV with h | h
      · exact ⟨T, by rw [hkX, h]⟩
      · exact ⟨T ++ [site], by rw [hkX, h]; simp⟩
    obtain ⟨T', D, hXD, _, hkD, hdrop⟩ := ren_split P' (keys L) X hP'
    have hLlen : (keys L).length = L.length := by simp [keys]
    have htrim : trimFlow L (.cont X) = .cont D := by
      simp only [trimFlow]; rw [← hLlen, hdrop]
    have hDX : ∀ k ∈ keys D, D.lookup k = X.lookup k := by
      intro k hk
      rw [hXD, ren_lookup_app]
      intro hkT
      rw [hXD, rt_keys_append] at hXn
      exact (List.nodup_append.mp hXn).2.2 k hkT k hk rfl
    obtain ⟨⟨pk, pv⟩, M2, rfl⟩ : ∃ p M2, D = p :: M2 := by
      cases D with
      | nil => simp [L, keys] at hkD
      | cons p M2 => exact ⟨p, M2, rfl⟩
    simp only [L, keys, List.map_cons, List.cons.injEq] at hkD
    obtain ⟨rfl, hkM2⟩ := hkD
    have hkM2' : keys M2 = keys M := hkM2
    have hpv : pv = w := by
      have := hDX pk (by simp [keys])
      rw [lookup_eq, hXres] at this
      exact Option.some.inj this
    subst hpv
    have hM2X : ∀ k ∈ keys M, M2.lookup k = X.lookup k := by
      intro k hk
      have hkr : k ≠ pk := fun e => hresM (e ▸ hk)
      rw [← hDX k (by simp only [keys, List.map_cons, List.mem_cons]; right; rw [← keys, hkM2']; exact hk),
        lookup_ne _ _ hkr]
    have hw : pv ≠ .undef := by cases hrest <;> assumption
    have hH2 : Holds sites single depth M2 Fs := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hM2X _ hdkeys, hXkeep _ (hinV _ hdkeys) hdr (fun v hv e => hstd _ _ _ hst hv e.symm), hVd]
      · intro i st u h1 h2
        rw [hM2X _ (hstk _ _ _ h1 h2)]
        by_cases hus : u ∈ st'.saved
        · obtain ⟨a, ha, _, _⟩ := hsv u hus
          obtain ⟨l, hl1, hl2⟩ := unw_sv_in sites u fr Fs hst hus ha
          rw [hl1]
          apply hXpop u hus a l
          rw [hVM _ (hstk _ _ _ h1 h2) (hstd _ _ _ h1 h2) (hstss _ _ _ h1 h2), hstM _ _ _ h1 h2, hl2]
        · rw [hXkeep _ (hinV _ (hstk _ _ _ h1 h2))
            (fun e => hresM (by rw [← e]; exact hstk _ _ _ h1 h2))
            (fun v hv e => hus (by rw [unw_stackOf_inj e]; exact hv)),
            hVM _ (hstk _ _ _ h1 h2) (hstd _ _ _ h1 h2) (hstss _ _ _ h1 h2), hstM _ _ _ h1 h2,
            unw_sv_out sites u fr Fs hst hus]
      · intro hs
        rw [hM2X _ (hssk hs), hXkeep _ (hinV _ (hssk hs)) (fun e => hresM (e ▸ hssk hs))
          (fun v hv e => hstss _ _ _ hst hv hs e.symm), hVss hs]
    obtain ⟨R', hlp, hR'⟩ := ih M2 pv pv R (hkM2' ▸ hM) (fun k hk => hkM2' ▸ hcn k hk) hH2
      (fun f hf => hF f (List.mem_cons_of_mem _ hf)) hw rfl hrest
    refine ⟨R', Ex.lp_next hb1 (Or.inr ?_) hlp, hR'⟩
    rw [unw_trim_idem, htrim]


/-- A copy of the unwinding loop does what the frames owe: from the base value `x`, it
returns (up to the return coercion) what `UnwRel` says. -/
theorem unw_copy {lay : Layouts} {τ : Ty} {depth : String} {sites : List Site} {single : Bool}
    {tyOf : String → Option Ty} {On : String → Prop} {v : Expr} {result site : String}
    {names : List (List (String × String) × List (String × String))}
    (hsingle : single = true ↔ sites.length = 1)
    (hsaved : ∀ (i : Nat) (st : Site), sites[i]? = some st →
      st.saved.Nodup ∧ (single = false → "site" ∉ st.saved))
    (hnames : NamesFit τ result sites names)
    (hnodup : (copyNames result site names).Nodup)
    (hnew : ∀ k ∈ copyNames result site names, ¬ On k) :
    ∀ (M : Env) (Fs : List Frame) (x R : Val), (keys M).Nodup →
      (∀ k ∈ copyNames result site names, k ∉ keys M) →
      Holds sites single depth M Fs → (∀ fr ∈ Fs, FrameOk tyOf sites On fr) →
      Ex lay (.e M v) (.v x) → UnwRel lay τ sites x Fs R →
      ∃ R', Ex lay (.b M (copyBlock tyOf τ depth sites single v result site names)) (.fl (.ret R')) ∧
        coerce τ R' = coerce τ R := by
  intro M Fs x R hM hcn hH hF hv hU
  have hx : x ≠ .undef := by cases hU <;> assumption
  obtain ⟨R', hlp, hR'⟩ := unw_loop (lay := lay) (tyOf := tyOf) (depth := depth) hsingle hsaved
    hnames hnodup hnew Fs M x (coerce τ x) R hM hcn hH hF (coerce_ne_undef τ x hx)
    (coerce_idem τ x) hU
  refine ⟨R', ?_, hR'⟩
  rw [unw_copy_eq]
  exact Ex.bnext (Ex.var_ hv) (Ex.bstop (Ex.loop hlp) (by simp))

end Correctness.Passes.UR
