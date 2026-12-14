import Correctness.Passes.UnrecurseRewrites
import Correctness.Passes.Unrecurse

/-!
# Unrecurse: the pass writes what `Rewrites` describes

`unrecurse_spec`: when `unrecurse f tys` rewrites a function with only self calls, no
closure and no loop, whose binders are distinct and whose names have no `·`, its body is
the stacks, the depth and the loop (`preCode`), the loop's code related to the
original body by `Rewrites`, and every placeholder renamed to a fresh name. (When a list
parameter is not saved, `cursorize` may change the loop: not covered here.)
-/

namespace Correctness.Passes.UR

open Leanto.IR Leanto.IR.Eval Correctness.Eval Correctness.Passes

/-- The names of the original function the pass starts from (`unrecurse`'s `used`). -/
def origNames (f : FnDecl) : List String :=
  (localsOfBlock (f.params.map (·.1)).toArray f.body).toList

/-- The sites `unrecurse` finds (its `rewrite` run, as it runs it). -/
def passSites (f : FnDecl) : List Site :=
  let used : Std.HashSet String :=
    (localsOfBlock (f.params.map (·.1)).toArray f.body).foldl (·.insert ·) {}
  let (depth, st) := (freshName "depth").run { used }
  let params := f.params.map (·.1)
  let bound := params.foldl (·.insert ·) {}
  ((rewrite f.name params depth bound f.body).run st).2.sites.toList

/-- The type of a local, as `unrecurse` reads it. -/
def tyOfFn (f : FnDecl) (tys : Std.HashMap String Ty) (v : String) : Option Ty :=
  (f.params.lookup v) <|> tys[v]?

/-- The stacks, the site stack (with more than one site) and the depth, before the loop. -/
def preCode (c : Ctx) (allSaved : List String) : List Stmt :=
  allSaved.map (fun v => Stmt.var_ (stackOf v) (.list (c.tyOf v).get!) (.prim .stack_new [])) ++
  (if c.single then [] else [Stmt.var_ "site·stack" (.list .nat) (.prim .stack_new [])]) ++
  [.var_ c.depth .nat (nat 0)]

/-! ## Names -/

theorem spec_foldl_push {α : Type} (g : α → String) : ∀ (l : List α) (acc : Array String),
    l.foldl (fun a p => a.push (g p)) acc = acc ++ l.foldl (fun a p => a.push (g p)) #[]
  | [], acc => by simp
  | p :: l, acc => by
    simp only [List.foldl_cons]
    rw [spec_foldl_push g l (acc.push _), spec_foldl_push g l (#[].push _)]
    simp

mutual
theorem spec_locB : ∀ (acc : Array String) (b : List Stmt), localsOfBlock acc b = acc ++ localsOfBlock #[] b
  | acc, [] => by simp [localsOfBlock]
  | acc, s :: rest => by
    simp only [localsOfBlock]
    rw [spec_locB _ rest, spec_locB (localsOfStmt #[] s) rest, spec_locS acc s, Array.append_assoc]
theorem spec_locS : ∀ (acc : Array String) (s : Stmt), localsOfStmt acc s = acc ++ localsOfStmt #[] s
  | acc, .let_ n _ e => by
    simp only [localsOfStmt]; rw [spec_locE _ e, spec_locE (#[].push n) e]; simp
  | acc, .var_ n _ e => by
    simp only [localsOfStmt]; rw [spec_locE _ e, spec_locE (#[].push n) e]; simp
  | acc, .declare n _ => by simp [localsOfStmt]
  | acc, .assign ts => by simp only [localsOfStmt]; rw [spec_locF acc ts]
  | acc, .match_ s _ arms d => by
    cases d with
    | none =>
      simp only [localsOfStmt]
      rw [spec_locA _ arms, spec_locA (localsOfExpr #[] s) arms, spec_locE acc s, Array.append_assoc]
    | some b =>
      simp only [localsOfStmt]
      rw [spec_locB _ b, spec_locB (localsOfArms _ arms) b, spec_locA _ arms, spec_locA (localsOfExpr #[] s) arms,
        spec_locE acc s]
      simp [Array.append_assoc]
  | acc, .if_ c t e => by
    simp only [localsOfStmt]
    rw [spec_locB _ e, spec_locB (localsOfBlock _ t) e, spec_locB _ t, spec_locB (localsOfExpr #[] c) t,
      spec_locE acc c]
    simp [Array.append_assoc]
  | acc, .loop b => by simp only [localsOfStmt]; rw [spec_locB acc b]
  | acc, .return_ e => by simp only [localsOfStmt]; rw [spec_locE acc e]
  | acc, .continue_ => by simp [localsOfStmt]
  | acc, .unreachable_ => by simp [localsOfStmt]
theorem spec_locA : ∀ (acc : Array String) (arms : List Arm), localsOfArms acc arms = acc ++ localsOfArms #[] arms
  | acc, [] => by simp [localsOfArms]
  | acc, .mk _ bs b :: arms => by
    simp only [localsOfArms]
    rw [spec_locA _ arms, spec_locA (localsOfBlock _ b) arms, spec_locB _ b, spec_locB (List.foldl _ #[] bs) b,
      spec_foldl_push (·.2) bs acc]
    simp [Array.append_assoc]
theorem spec_locE : ∀ (acc : Array String) (e : Expr), localsOfExpr acc e = acc ++ localsOfExpr #[] e
  | acc, .lambda ps _ b => by
    simp only [localsOfExpr]
    rw [spec_locB _ b, spec_locB (List.foldl _ #[] ps) b, spec_foldl_push (·.1) ps acc]
    simp [Array.append_assoc]
  | acc, .call _ as => by simp only [localsOfExpr]; rw [spec_locEs acc as]
  | acc, .prim _ as => by simp only [localsOfExpr]; rw [spec_locEs acc as]
  | acc, .apply f as => by
    simp only [localsOfExpr]; rw [spec_locEs _ as, spec_locEs (localsOfExpr #[] f) as, spec_locE acc f]
    simp [Array.append_assoc]
  | acc, .field e _ => by simp only [localsOfExpr]; rw [spec_locE acc e]
  | acc, .construct _ _ as => by simp only [localsOfExpr]; rw [spec_locF acc as]
  | acc, .var _ => by simp [localsOfExpr]
  | acc, .lit _ => by simp [localsOfExpr]
theorem spec_locEs : ∀ (acc : Array String) (es : List Expr), localsOfExprs acc es = acc ++ localsOfExprs #[] es
  | acc, [] => by simp [localsOfExprs]
  | acc, e :: es => by
    simp only [localsOfExprs]
    rw [spec_locEs _ es, spec_locEs (localsOfExpr #[] e) es, spec_locE acc e, Array.append_assoc]
theorem spec_locF : ∀ (acc : Array String) (es : List (String × Expr)), localsOfFields acc es = acc ++ localsOfFields #[] es
  | acc, [] => by simp [localsOfFields]
  | acc, (_, e) :: es => by
    simp only [localsOfFields]
    rw [spec_locF _ es, spec_locF (localsOfExpr #[] e) es, spec_locE acc e, Array.append_assoc]
end

mutual
/-- Every name a block mentions: the locals it binds (lambdas and arms included) and the
names it reads or assigns. -/
def spec_nB : List Stmt → List String
  | [] => []
  | s :: rest => spec_nS s ++ spec_nB rest
def spec_nS : Stmt → List String
  | .let_ n _ e | .var_ n _ e => n :: spec_nE e
  | .declare n _ => [n]
  | .assign ts => ts.map (·.1) ++ spec_nF ts
  | .match_ s _ arms d => spec_nE s ++ spec_nA arms ++ (match d with | some b => spec_nB b | none => [])
  | .if_ c t e => spec_nE c ++ spec_nB t ++ spec_nB e
  | .loop b => spec_nB b
  | .return_ e => spec_nE e
  | .continue_ | .unreachable_ => []
def spec_nA : List Arm → List String
  | [] => []
  | .mk _ bs b :: arms => bs.map (·.2) ++ spec_nB b ++ spec_nA arms
def spec_nE : Expr → List String
  | .var n => [n]
  | .lit _ => []
  | .call _ as | .prim _ as => spec_nEs as
  | .apply f as => spec_nE f ++ spec_nEs as
  | .field e _ => spec_nE e
  | .construct _ _ as => spec_nF as
  | .lambda ps _ b => ps.map (·.1) ++ spec_nB b
def spec_nEs : List Expr → List String
  | [] => []
  | e :: es => spec_nE e ++ spec_nEs es
def spec_nF : List (String × Expr) → List String
  | [] => []
  | (_, e) :: es => spec_nE e ++ spec_nF es
end

theorem spec_foldl_push_mem' {α : Type} (g : α → String) : ∀ (l : List α) (acc : Array String) (x : String),
    x ∈ (l.foldl (fun a p => a.push (g p)) acc).toList → x ∈ acc.toList ∨ x ∈ l.map g
  | [], acc, x, h => Or.inl (by simpa using h)
  | p :: l, acc, x, h => by
    simp only [List.foldl_cons] at h
    rcases spec_foldl_push_mem' g l _ x h with h | h
    · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (by simp [h])
    · exact Or.inr (by simp [h])

theorem spec_foldl_push_mem {α : Type} (g : α → String) (l : List α) (x : String)
    (h : x ∈ (l.foldl (fun a p => a.push (g p)) #[]).toList) : x ∈ l.map g := by
  rcases spec_foldl_push_mem' g l #[] x h with h | h
  · simp at h
  · exact h

mutual
theorem spec_locN_B : ∀ (b : List Stmt) x, x ∈ (localsOfBlock #[] b).toList → x ∈ spec_nB b
  | [], x, h => by simp [localsOfBlock] at h
  | s :: rest, x, h => by
    simp only [localsOfBlock] at h
    rw [spec_locB, Array.toList_append, List.mem_append] at h
    simp only [spec_nB, List.mem_append]
    exact h.imp (spec_locN_S s x) (spec_locN_B rest x)
theorem spec_locN_S : ∀ (s : Stmt) x, x ∈ (localsOfStmt #[] s).toList → x ∈ spec_nS s
  | .let_ n _ e, x, h | .var_ n _ e, x, h => by
    simp only [localsOfStmt] at h
    rw [spec_locE, Array.toList_append, List.mem_append] at h
    simp only [spec_nS, List.mem_cons]
    rcases h with h | h
    · simp at h; exact Or.inl h
    · exact Or.inr (spec_locN_E e x h)
  | .declare n _, x, h => by simpa [localsOfStmt, spec_nS] using h
  | .assign ts, x, h => by
    simp only [localsOfStmt] at h
    simp only [spec_nS, List.mem_append]
    exact Or.inr (spec_locN_F ts x h)
  | .match_ s _ arms d, x, h => by
    cases d with
    | none =>
      simp only [localsOfStmt] at h
      rw [spec_locA, Array.toList_append, List.mem_append] at h
      simp only [spec_nS, List.mem_append, List.not_mem_nil, or_false]
      exact h.imp (spec_locN_E s x) (spec_locN_A arms x)
    | some b =>
      simp only [localsOfStmt] at h
      rw [spec_locB, spec_locA, Array.toList_append, Array.toList_append, List.mem_append,
        List.mem_append] at h
      simp only [spec_nS, List.mem_append]
      rcases h with (h | h) | h
      · exact Or.inl (Or.inl (spec_locN_E s x h))
      · exact Or.inl (Or.inr (spec_locN_A arms x h))
      · exact Or.inr (spec_locN_B b x h)
  | .if_ c t e, x, h => by
    simp only [localsOfStmt] at h
    rw [spec_locB, spec_locB, Array.toList_append, Array.toList_append, List.mem_append,
      List.mem_append] at h
    simp only [spec_nS, List.mem_append]
    rcases h with (h | h) | h
    · exact Or.inl (Or.inl (spec_locN_E c x h))
    · exact Or.inl (Or.inr (spec_locN_B t x h))
    · exact Or.inr (spec_locN_B e x h)
  | .loop b, x, h => by
    simp only [localsOfStmt] at h
    simp only [spec_nS]
    exact spec_locN_B b x h
  | .return_ e, x, h => by
    simp only [localsOfStmt] at h
    simp only [spec_nS]
    exact spec_locN_E e x h
  | .continue_, x, h | .unreachable_, x, h => by simp [localsOfStmt] at h
theorem spec_locN_A : ∀ (arms : List Arm) x, x ∈ (localsOfArms #[] arms).toList → x ∈ spec_nA arms
  | [], x, h => by simp [localsOfArms] at h
  | .mk _ bs b :: arms, x, h => by
    simp only [localsOfArms] at h
    rw [spec_locA, spec_locB, Array.toList_append, Array.toList_append, List.mem_append,
      List.mem_append] at h
    simp only [spec_nA, List.mem_append]
    rcases h with (h | h) | h
    · exact Or.inl (Or.inl (spec_foldl_push_mem (·.2) bs x h))
    · exact Or.inl (Or.inr (spec_locN_B b x h))
    · exact Or.inr (spec_locN_A arms x h)
theorem spec_locN_E : ∀ (e : Expr) x, x ∈ (localsOfExpr #[] e).toList → x ∈ spec_nE e
  | .lambda ps _ b, x, h => by
    simp only [localsOfExpr] at h
    rw [spec_locB, Array.toList_append, List.mem_append] at h
    simp only [spec_nE, List.mem_append]
    exact h.imp (spec_foldl_push_mem (·.1) ps x) (spec_locN_B b x)
  | .call _ as, x, h | .prim _ as, x, h => by
    simp only [localsOfExpr] at h; simp only [spec_nE]; exact spec_locN_Es as x h
  | .apply f as, x, h => by
    simp only [localsOfExpr] at h
    rw [spec_locEs, Array.toList_append, List.mem_append] at h
    simp only [spec_nE, List.mem_append]
    exact h.imp (spec_locN_E f x) (spec_locN_Es as x)
  | .field e _, x, h => by simp only [localsOfExpr] at h; simp only [spec_nE]; exact spec_locN_E e x h
  | .construct _ _ as, x, h => by
    simp only [localsOfExpr] at h; simp only [spec_nE]; exact spec_locN_F as x h
  | .var _, x, h | .lit _, x, h => by simp [localsOfExpr] at h
theorem spec_locN_Es : ∀ (es : List Expr) x, x ∈ (localsOfExprs #[] es).toList → x ∈ spec_nEs es
  | [], x, h => by simp [localsOfExprs] at h
  | e :: es, x, h => by
    simp only [localsOfExprs] at h
    rw [spec_locEs, Array.toList_append, List.mem_append] at h
    simp only [spec_nEs, List.mem_append]
    exact h.imp (spec_locN_E e x) (spec_locN_Es es x)
theorem spec_locN_F : ∀ (es : List (String × Expr)) x, x ∈ (localsOfFields #[] es).toList → x ∈ spec_nF es
  | [], x, h => by simp [localsOfFields] at h
  | (_, e) :: es, x, h => by
    simp only [localsOfFields] at h
    rw [spec_locF, Array.toList_append, List.mem_append] at h
    simp only [spec_nF, List.mem_append]
    exact h.imp (spec_locN_E e x) (spec_locN_F es x)
end

theorem spec_foldl_push_eq {α : Type} (g : α → String) : ∀ (l : List α) (acc : Array String),
    (l.foldl (fun a p => a.push (g p)) acc).toList = acc.toList ++ l.map g
  | [], acc => by simp
  | p :: l, acc => by simp only [List.foldl_cons, spec_foldl_push_eq g l]; simp

mutual
theorem spec_refsN_B : ∀ (b : List Stmt) x, x ∈ refsB b → x ∈ spec_nB b
  | [], x, h => by simp [refsB] at h
  | s :: rest, x, h => by
    simp only [refsB, List.mem_append] at h
    simp only [spec_nB, List.mem_append]
    exact h.imp (spec_refsN_S s x) (spec_refsN_B rest x)
theorem spec_refsN_S : ∀ (s : Stmt) x, x ∈ refsS s → x ∈ spec_nS s
  | .let_ n _ e, x, h | .var_ n _ e, x, h => by
    simp only [refsS] at h; simp only [spec_nS, List.mem_cons]; exact Or.inr (spec_refsN_E e x h)
  | .return_ e, x, h => by simp only [refsS] at h; simp only [spec_nS]; exact spec_refsN_E e x h
  | .declare _ _, x, h | .continue_, x, h | .unreachable_, x, h => by simp [refsS] at h
  | .assign ts, x, h => by
    simp only [refsS, List.mem_append] at h; simp only [spec_nS, List.mem_append]
    exact h.imp id (spec_refsN_F ts x)
  | .match_ sc _ arms d, x, h => by
    cases d with
    | none =>
      simp only [refsS, List.mem_append, List.not_mem_nil, or_false] at h
      simp only [spec_nS, List.mem_append, List.not_mem_nil, or_false]
      exact h.imp (spec_refsN_E sc x) (spec_refsN_A arms x)
    | some b =>
      simp only [refsS, List.mem_append] at h
      simp only [spec_nS, List.mem_append]
      rcases h with (h | h) | h
      · exact Or.inl (Or.inl (spec_refsN_E sc x h))
      · exact Or.inl (Or.inr (spec_refsN_A arms x h))
      · exact Or.inr (spec_refsN_B b x h)
  | .if_ c t e, x, h => by
    simp only [refsS, List.mem_append] at h
    simp only [spec_nS, List.mem_append]
    rcases h with (h | h) | h
    · exact Or.inl (Or.inl (spec_refsN_E c x h))
    · exact Or.inl (Or.inr (spec_refsN_B t x h))
    · exact Or.inr (spec_refsN_B e x h)
  | .loop b, x, h => by simp only [refsS] at h; simp only [spec_nS]; exact spec_refsN_B b x h
theorem spec_refsN_A : ∀ (arms : List Arm) x, x ∈ refsArms arms → x ∈ spec_nA arms
  | [], x, h => by simp [refsArms] at h
  | .mk _ bs b :: arms, x, h => by
    simp only [refsArms, List.mem_append] at h
    simp only [spec_nA, List.mem_append]
    rcases h with h | h
    · exact Or.inl (Or.inr (spec_refsN_B b x h))
    · exact Or.inr (spec_refsN_A arms x h)
theorem spec_refsN_E : ∀ (e : Expr) x, x ∈ refsE e → x ∈ spec_nE e
  | .var _, x, h => by simpa [refsE, spec_nE] using h
  | .lit _, x, h => by simp [refsE] at h
  | .call _ as, x, h | .prim _ as, x, h => by
    simp only [refsE] at h; simp only [spec_nE]; exact spec_refsN_Es as x h
  | .apply f as, x, h => by
    simp only [refsE, List.mem_append] at h; simp only [spec_nE, List.mem_append]
    exact h.imp (spec_refsN_E f x) (spec_refsN_Es as x)
  | .field e _, x, h => by simp only [refsE] at h; simp only [spec_nE]; exact spec_refsN_E e x h
  | .construct _ _ as, x, h => by simp only [refsE] at h; simp only [spec_nE]; exact spec_refsN_F as x h
  | .lambda ps _ b, x, h => by
    simp only [refsE] at h; simp only [spec_nE, List.mem_append]; exact Or.inr (spec_refsN_B b x h)
theorem spec_refsN_Es : ∀ (es : List Expr) x, x ∈ refsEs es → x ∈ spec_nEs es
  | [], x, h => by simp [refsEs] at h
  | e :: es, x, h => by
    simp only [refsEs, List.mem_append] at h; simp only [spec_nEs, List.mem_append]
    exact h.imp (spec_refsN_E e x) (spec_refsN_Es es x)
theorem spec_refsN_F : ∀ (es : List (String × Expr)) x, x ∈ refsFs es → x ∈ spec_nF es
  | [], x, h => by simp [refsFs] at h
  | (_, e) :: es, x, h => by
    simp only [refsFs, List.mem_append] at h; simp only [spec_nF, List.mem_append]
    exact h.imp (spec_refsN_E e x) (spec_refsN_F es x)
end

/-- The locals of a block, as a list. -/
def spec_LB (b : List Stmt) : List String := (localsOfBlock #[] b).toList

mutual
theorem spec_nLR_B : ∀ (b : List Stmt) x, x ∈ spec_nB b → x ∈ (localsOfBlock #[] b).toList ∨ x ∈ refsB b
  | [], x, h => by simp [spec_nB] at h
  | s :: rest, x, h => by
    simp only [spec_nB, List.mem_append] at h
    simp only [localsOfBlock, refsB, List.mem_append]
    rw [spec_locB, Array.toList_append, List.mem_append]
    rcases h with h | h
    · rcases spec_nLR_S s x h with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
    · rcases spec_nLR_B rest x h with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
theorem spec_nLR_S : ∀ (s : Stmt) x, x ∈ spec_nS s → x ∈ (localsOfStmt #[] s).toList ∨ x ∈ refsS s
  | .let_ n _ e, x, h | .var_ n _ e, x, h => by
    simp only [spec_nS, List.mem_cons] at h
    simp only [localsOfStmt, refsS]
    rw [spec_locE, Array.toList_append, List.mem_append]
    rcases h with h | h
    · exact Or.inl (Or.inl (by simp [h]))
    · rcases spec_nLR_E e x h with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  | .return_ e, x, h => by
    simp only [spec_nS] at h; simp only [localsOfStmt, refsS]; exact spec_nLR_E e x h
  | .declare n _, x, h => by simp only [spec_nS] at h; simp [localsOfStmt, h]
  | .continue_, x, h | .unreachable_, x, h => by simp [spec_nS] at h
  | .assign ts, x, h => by
    simp only [spec_nS, List.mem_append] at h
    simp only [localsOfStmt, refsS, List.mem_append]
    rcases h with h | h
    · exact Or.inr (Or.inl h)
    · rcases spec_nLR_F ts x h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  | .match_ sc _ arms d, x, h => by
    cases d with
    | none =>
      simp only [spec_nS, List.mem_append, List.not_mem_nil, or_false] at h
      simp only [localsOfStmt, refsS, List.mem_append, List.not_mem_nil, or_false]
      rw [spec_locA, Array.toList_append, List.mem_append]
      rcases h with h | h
      · rcases spec_nLR_E sc x h with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h)
      · rcases spec_nLR_A arms x h with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr h)
    | some b =>
      simp only [spec_nS, List.mem_append] at h
      simp only [localsOfStmt, refsS, List.mem_append]
      rw [spec_locB, spec_locA, Array.toList_append, Array.toList_append, List.mem_append, List.mem_append]
      rcases h with (h | h) | h
      · rcases spec_nLR_E sc x h with h | h
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inr (Or.inl (Or.inl h))
      · rcases spec_nLR_A arms x h with h | h
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inr (Or.inl (Or.inr h))
      · rcases spec_nLR_B b x h with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr h)
  | .if_ c t e, x, h => by
    simp only [spec_nS, List.mem_append] at h
    simp only [localsOfStmt, refsS, List.mem_append]
    rw [spec_locB, spec_locB, Array.toList_append, Array.toList_append, List.mem_append, List.mem_append]
    rcases h with (h | h) | h
    · rcases spec_nLR_E c x h with h | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inr (Or.inl (Or.inl h))
    · rcases spec_nLR_B t x h with h | h
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inr (Or.inl (Or.inr h))
    · rcases spec_nLR_B e x h with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
  | .loop b, x, h => by
    simp only [spec_nS] at h; simp only [localsOfStmt, refsS]; exact spec_nLR_B b x h
theorem spec_nLR_A : ∀ (arms : List Arm) x, x ∈ spec_nA arms → x ∈ (localsOfArms #[] arms).toList ∨ x ∈ refsArms arms
  | [], x, h => by simp [spec_nA] at h
  | .mk _ bs b :: arms, x, h => by
    simp only [spec_nA, List.mem_append] at h
    simp only [localsOfArms, refsArms, List.mem_append]
    rw [spec_locA, spec_locB, Array.toList_append, Array.toList_append, List.mem_append, List.mem_append,
      spec_foldl_push_eq (fun p : String × String => p.2) bs #[]]
    simp only [List.nil_append]
    rcases h with (h | h) | h
    · exact Or.inl (Or.inl (Or.inl h))
    · rcases spec_nLR_B b x h with h | h
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inr (Or.inl h)
    · rcases spec_nLR_A arms x h with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
theorem spec_nLR_E : ∀ (e : Expr) x, x ∈ spec_nE e → x ∈ (localsOfExpr #[] e).toList ∨ x ∈ refsE e
  | .var _, x, h => by simp only [spec_nE] at h; simp [refsE, h]
  | .lit _, x, h => by simp [spec_nE] at h
  | .call _ as, x, h | .prim _ as, x, h => by
    simp only [spec_nE] at h; simp only [localsOfExpr, refsE]; exact spec_nLR_Es as x h
  | .apply f as, x, h => by
    simp only [spec_nE, List.mem_append] at h
    simp only [localsOfExpr, refsE, List.mem_append]
    rw [spec_locEs, Array.toList_append, List.mem_append]
    rcases h with h | h
    · rcases spec_nLR_E f x h with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
    · rcases spec_nLR_Es as x h with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
  | .field e _, x, h => by
    simp only [spec_nE] at h; simp only [localsOfExpr, refsE]; exact spec_nLR_E e x h
  | .construct _ _ as, x, h => by
    simp only [spec_nE] at h; simp only [localsOfExpr, refsE]; exact spec_nLR_F as x h
  | .lambda ps _ b, x, h => by
    simp only [spec_nE, List.mem_append] at h
    simp only [localsOfExpr, refsE]
    rw [spec_locB, Array.toList_append, List.mem_append, spec_foldl_push_eq (fun p : String × Ty => p.1) ps #[]]
    simp only [List.nil_append]
    rcases h with h | h
    · exact Or.inl (Or.inl h)
    · rcases spec_nLR_B b x h with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
theorem spec_nLR_Es : ∀ (es : List Expr) x, x ∈ spec_nEs es → x ∈ (localsOfExprs #[] es).toList ∨ x ∈ refsEs es
  | [], x, h => by simp [spec_nEs] at h
  | e :: es, x, h => by
    simp only [spec_nEs, List.mem_append] at h
    simp only [localsOfExprs, refsEs, List.mem_append]
    rw [spec_locEs, Array.toList_append, List.mem_append]
    rcases h with h | h
    · rcases spec_nLR_E e x h with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
    · rcases spec_nLR_Es es x h with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
theorem spec_nLR_F : ∀ (es : List (String × Expr)) x, x ∈ spec_nF es → x ∈ (localsOfFields #[] es).toList ∨ x ∈ refsFs es
  | [], x, h => by simp [spec_nF] at h
  | (_, e) :: es, x, h => by
    simp only [spec_nF, List.mem_append] at h
    simp only [localsOfFields, refsFs, List.mem_append]
    rw [spec_locF, Array.toList_append, List.mem_append]
    rcases h with h | h
    · rcases spec_nLR_E e x h with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
    · rcases spec_nLR_F es x h with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
end

mutual
theorem spec_renN_B (r : String → String) : ∀ (b : List Stmt), spec_nB (renameBlock r b) = (spec_nB b).map r
  | [] => rfl
  | s :: rest => by simp only [renameBlock, spec_nB, List.map_append, spec_renN_S r s, spec_renN_B r rest]
theorem spec_renN_S (r : String → String) : ∀ (s : Stmt), spec_nS (renameStmt r s) = (spec_nS s).map r
  | .let_ n _ e | .var_ n _ e => by simp only [renameStmt, spec_nS, List.map_cons, spec_renN_E r e]
  | .declare n _ => rfl
  | .assign ts => by
    simp only [renameStmt, spec_nS, List.map_append, spec_renN_T r ts, spec_renT1 r ts]
  | .match_ sc ty arms d => by
    rw [ren_match_stmt]
    cases d with
    | none => simp only [spec_nS, Option.map_none, List.map_append, List.map_nil, spec_renN_E r sc, spec_renN_A r arms]
    | some b => simp only [spec_nS, Option.map_some, List.map_append, spec_renN_E r sc, spec_renN_A r arms, spec_renN_B r b]
  | .if_ c t e => by simp only [renameStmt, spec_nS, List.map_append, spec_renN_E r c, spec_renN_B r t, spec_renN_B r e]
  | .loop b => by simp only [renameStmt, spec_nS, spec_renN_B r b]
  | .return_ e => by simp only [renameStmt, spec_nS, spec_renN_E r e]
  | .continue_ | .unreachable_ => rfl
theorem spec_renN_T (r : String → String) : ∀ (ts : List (String × Expr)),
    spec_nF (renameTargets r ts) = (spec_nF ts).map r
  | [] => rfl
  | (n, e) :: ts => by simp only [renameTargets, spec_nF, List.map_append, spec_renN_E r e, spec_renN_T r ts]
theorem spec_renT1 (r : String → String) : ∀ (ts : List (String × Expr)),
    (renameTargets r ts).map (·.1) = (ts.map (·.1)).map r
  | [] => rfl
  | (n, e) :: ts => by simp only [renameTargets, List.map_cons, spec_renT1 r ts]
theorem spec_renN_A (r : String → String) : ∀ (arms : List Arm), spec_nA (renameArms r arms) = (spec_nA arms).map r
  | [] => rfl
  | .mk _ bs b :: arms => by
    simp only [renameArms, spec_nA, List.map_append, List.map_map, spec_renN_B r b, spec_renN_A r arms]
    rfl
theorem spec_renN_E (r : String → String) : ∀ (e : Expr), spec_nE (renameExpr r e) = (spec_nE e).map r
  | .var _ => rfl
  | .lit _ => rfl
  | .call _ as | .prim _ as => by simp only [renameExpr, spec_nE, spec_renN_Es r as]
  | .apply f as => by simp only [renameExpr, spec_nE, List.map_append, spec_renN_E r f, spec_renN_Es r as]
  | .field e _ => by simp only [renameExpr, spec_nE, spec_renN_E r e]
  | .construct _ _ as => by simp only [renameExpr, spec_nE, spec_renN_F r as]
  | .lambda ps _ b => by
    simp only [renameExpr, spec_nE, List.map_append, List.map_map, spec_renN_B r b]
    rfl
theorem spec_renN_Es (r : String → String) : ∀ (es : List Expr), spec_nEs (renameExprs r es) = (spec_nEs es).map r
  | [] => rfl
  | e :: es => by simp only [renameExprs, spec_nEs, List.map_append, spec_renN_E r e, spec_renN_Es r es]
theorem spec_renN_F (r : String → String) : ∀ (es : List (String × Expr)), spec_nF (renameFields r es) = (spec_nF es).map r
  | [] => rfl
  | (_, e) :: es => by simp only [renameFields, spec_nF, List.map_append, spec_renN_E r e, spec_renN_F r es]
end

mutual
theorem spec_hole_E (f : Lean.Name) (rv : String) : ∀ (e e' : Expr) (a : Option (List Expr)),
    holeSelf f rv e = (e', a) → (∀ x ∈ spec_nE e', x ∈ spec_nE e ∨ x = rv) ∧
      (∀ args, a = some args → ∀ x ∈ spec_nEs args, x ∈ spec_nE e)
  | .call g as, e', a, h => by
    by_cases hg : g = f
    · subst hg
      simp only [holeSelf, beq_self_eq_true, ite_true, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨fun x hx => by simp [spec_nE] at hx; exact Or.inr hx, fun args ha x hx => ?_⟩
      cases ha; simpa [spec_nE] using hx
    · rcases hx : holesOf f rv as with ⟨as', fd⟩
      simp only [holeSelf, beq_iff_eq, hg, ite_false, hx, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨h1, h2⟩ := spec_hole_Es f rv as as' fd hx
      exact ⟨fun x hx' => by simp only [spec_nE] at hx' ⊢; exact h1 x hx',
        fun args ha x hx' => by simp only [spec_nE]; exact h2 args ha x hx'⟩
  | .prim op as, e', a, h => by
    rcases hx : holesOf f rv as with ⟨as', fd⟩
    simp only [holeSelf, hx, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨h1, h2⟩ := spec_hole_Es f rv as as' fd hx
    exact ⟨fun x hx' => by simp only [spec_nE] at hx' ⊢; exact h1 x hx',
      fun args ha x hx' => by simp only [spec_nE]; exact h2 args ha x hx'⟩
  | .apply g as, e', a, h => by
    rcases hx : holeSelf f rv g with ⟨g', f1⟩
    rcases hy : holesOf f rv as with ⟨as', f2⟩
    simp only [holeSelf, hx, hy, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨h1, h2⟩ := spec_hole_E f rv g g' f1 hx
    obtain ⟨h3, h4⟩ := spec_hole_Es f rv as as' f2 hy
    refine ⟨fun x hx' => ?_, fun args ha x hx' => ?_⟩
    · simp only [spec_nE, List.mem_append] at hx' ⊢
      rcases hx' with hx' | hx'
      · exact (h1 x hx').imp_left Or.inl
      · exact (h3 x hx').imp_left Or.inr
    · simp only [spec_nE, List.mem_append]
      cases f1 with
      | some a1 => have ha' : a1 = args := Option.some.inj ha; subst ha'; exact Or.inl (h2 _ rfl x hx')
      | none => exact Or.inr (h4 args ha x hx')
  | .field e0 n, e', a, h => by
    rcases hx : holeSelf f rv e0 with ⟨e1, fd⟩
    simp only [holeSelf, hx, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨h1, h2⟩ := spec_hole_E f rv e0 e1 fd hx
    exact ⟨fun x hx' => by simp only [spec_nE] at hx' ⊢; exact h1 x hx',
      fun args ha x hx' => by simp only [spec_nE]; exact h2 args ha x hx'⟩
  | .construct t c as, e', a, h => by
    rcases hx : holeFields f rv as with ⟨as', fd⟩
    simp only [holeSelf, hx, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨h1, h2⟩ := spec_hole_F f rv as as' fd hx
    exact ⟨fun x hx' => by simp only [spec_nE] at hx' ⊢; exact h1 x hx',
      fun args ha x hx' => by simp only [spec_nE]; exact h2 args ha x hx'⟩
  | .var n, e', a, h => by
    simp only [holeSelf, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun x hx => Or.inl hx, fun _ ha => by cases ha⟩
  | .lit l, e', a, h => by
    simp only [holeSelf, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun x hx => Or.inl hx, fun _ ha => by cases ha⟩
  | .lambda ps t b, e', a, h => by
    simp only [holeSelf, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun x hx => Or.inl hx, fun _ ha => by cases ha⟩
theorem spec_hole_Es (f : Lean.Name) (rv : String) : ∀ (es es' : List Expr) (a : Option (List Expr)),
    holesOf f rv es = (es', a) → (∀ x ∈ spec_nEs es', x ∈ spec_nEs es ∨ x = rv) ∧
      (∀ args, a = some args → ∀ x ∈ spec_nEs args, x ∈ spec_nEs es)
  | [], es', a, h => by
    simp only [holesOf, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun x hx => Or.inl hx, fun _ ha => by cases ha⟩
  | e :: es, es', a, h => by
    rcases hx : holeSelf f rv e with ⟨e1, fd⟩
    obtain ⟨h1, h2⟩ := spec_hole_E f rv e e1 fd hx
    cases fd with
    | some args0 =>
      simp only [holesOf, hx, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨fun x hx' => ?_, fun args ha x hx' => ?_⟩
      · simp only [spec_nEs, List.mem_append] at hx' ⊢
        rcases hx' with hx' | hx'
        · exact (h1 x hx').imp_left Or.inl
        · exact Or.inl (Or.inr hx')
      · cases ha; simp only [spec_nEs, List.mem_append]; exact Or.inl (h2 _ rfl x hx')
    | none =>
      rcases hy : holesOf f rv es with ⟨es1, fd2⟩
      simp only [holesOf, hx, hy, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨h3, h4⟩ := spec_hole_Es f rv es es1 fd2 hy
      refine ⟨fun x hx' => ?_, fun args ha x hx' => ?_⟩
      · simp only [spec_nEs, List.mem_append] at hx' ⊢
        rcases hx' with hx' | hx'
        · exact (h1 x hx').imp_left Or.inl
        · exact (h3 x hx').imp_left Or.inr
      · simp only [spec_nEs, List.mem_append]; exact Or.inr (h4 args ha x hx')
theorem spec_hole_F (f : Lean.Name) (rv : String) : ∀ (es es' : List (String × Expr)) (a : Option (List Expr)),
    holeFields f rv es = (es', a) → (∀ x ∈ spec_nF es', x ∈ spec_nF es ∨ x = rv) ∧
      (∀ args, a = some args → ∀ x ∈ spec_nEs args, x ∈ spec_nF es)
  | [], es', a, h => by
    simp only [holeFields, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun x hx => Or.inl hx, fun _ ha => by cases ha⟩
  | (n, e) :: es, es', a, h => by
    rcases hx : holeSelf f rv e with ⟨e1, fd⟩
    obtain ⟨h1, h2⟩ := spec_hole_E f rv e e1 fd hx
    cases fd with
    | some args0 =>
      simp only [holeFields, hx, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨fun x hx' => ?_, fun args ha x hx' => ?_⟩
      · simp only [spec_nF, List.mem_append] at hx' ⊢
        rcases hx' with hx' | hx'
        · exact (h1 x hx').imp_left Or.inl
        · exact Or.inl (Or.inr hx')
      · cases ha; simp only [spec_nF, List.mem_append]; exact Or.inl (h2 _ rfl x hx')
    | none =>
      rcases hy : holeFields f rv es with ⟨es1, fd2⟩
      simp only [holeFields, hx, hy, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨h3, h4⟩ := spec_hole_F f rv es es1 fd2 hy
      refine ⟨fun x hx' => ?_, fun args ha x hx' => ?_⟩
      · simp only [spec_nF, List.mem_append] at hx' ⊢
        rcases hx' with hx' | hx'
        · exact (h1 x hx').imp_left Or.inl
        · exact (h3 x hx').imp_left Or.inr
      · simp only [spec_nF, List.mem_append]; exact Or.inr (h4 args ha x hx')
end

theorem spec_nB_append : ∀ (a b : List Stmt), spec_nB (a ++ b) = spec_nB a ++ spec_nB b
  | [], b => rfl
  | s :: a, b => by simp only [List.cons_append, spec_nB, spec_nB_append a b, List.append_assoc]

mutual
theorem spec_rt_B (result : String) (extra : List Stmt) : ∀ (b : List Stmt) x,
    x ∈ spec_nB (returnsTo result extra b) → x ∈ spec_nB b ∨ x = result ∨ x ∈ spec_nB extra
  | [], x, h => by simp [returnsTo, spec_nB] at h
  | s :: rest, x, h => by
    simp only [returnsTo] at h
    rw [spec_nB_append] at h
    simp only [List.mem_append] at h
    simp only [spec_nB, List.mem_append]
    rcases h with h | h
    · rcases spec_rt_S result extra s x h with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    · rcases spec_rt_B result extra rest x h with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
theorem spec_rt_S (result : String) (extra : List Stmt) : ∀ (s : Stmt) x,
    x ∈ spec_nB (returnsToStmt result extra s) → x ∈ spec_nS s ∨ x = result ∨ x ∈ spec_nB extra
  | .return_ v, x, h => by
    simp only [returnsToStmt, List.cons_append, List.nil_append] at h
    simp only [spec_nB, spec_nS, List.mem_append, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, spec_nF, List.append_nil, or_false] at h
    rw [spec_nB_append] at h
    simp only [spec_nB, spec_nS, List.append_nil] at h
    rcases h with (h | h) | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  | .if_ c t e, x, h => by
    simp only [returnsToStmt, spec_nB, spec_nS, List.append_nil, List.mem_append] at h
    simp only [spec_nS, List.mem_append]
    rcases h with (h | h) | h
    · exact Or.inl (Or.inl (Or.inl h))
    · rcases spec_rt_B result extra t x h with h | h
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inr h
    · rcases spec_rt_B result extra e x h with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  | .match_ sc ty arms d, x, h => by
    simp only [returnsToStmt, spec_nB, List.append_nil] at h
    cases d with
    | none =>
      simp only [returnsToOpt, spec_nS, List.mem_append, List.not_mem_nil, or_false] at h
      simp only [spec_nS, List.mem_append, List.not_mem_nil, or_false]
      rcases h with h | h
      · exact Or.inl (Or.inl h)
      · rcases spec_rt_A result extra arms x h with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
    | some b =>
      simp only [returnsToOpt, spec_nS, List.mem_append] at h
      simp only [spec_nS, List.mem_append]
      rcases h with (h | h) | h
      · exact Or.inl (Or.inl (Or.inl h))
      · rcases spec_rt_A result extra arms x h with h | h
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inr h
      · rcases spec_rt_B result extra b x h with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
  | .let_ n t e, x, h | .var_ n t e, x, h | .declare n t, x, h | .assign ts, x, h | .loop b, x, h
  | .continue_, x, h | .unreachable_, x, h => by
    simp only [returnsToStmt, spec_nB, List.append_nil] at h; exact Or.inl h
theorem spec_rt_A (result : String) (extra : List Stmt) : ∀ (arms : List Arm) x,
    x ∈ spec_nA (returnsToArms result extra arms) → x ∈ spec_nA arms ∨ x = result ∨ x ∈ spec_nB extra
  | [], x, h => by simp [returnsToArms, spec_nA] at h
  | .mk c bs b :: arms, x, h => by
    simp only [returnsToArms, spec_nA, List.mem_append] at h
    simp only [spec_nA, List.mem_append]
    rcases h with (h | h) | h
    · exact Or.inl (Or.inl (Or.inl h))
    · rcases spec_rt_B result extra b x h with h | h
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inr h
    · rcases spec_rt_A result extra arms x h with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
end

theorem spec_ins (S : Std.HashSet String) (n x : String) :
    (S.insert n).contains x = true ↔ x = n ∨ S.contains x = true := by
  rw [Std.HashSet.contains_insert]
  simp only [Bool.or_eq_true, beq_iff_eq]
  exact or_congr_left ⟨fun h => h.symm, fun h => h.symm⟩

mutual
theorem spec_uses_B : ∀ (b : List Stmt) (acc : Std.HashSet String) x,
    (acc.contains x = true ∨ x ∈ refsB b) → (usesBlock acc b).contains x = true
  | [], acc, x, h => by simpa [usesBlock, refsB] using h
  | s :: rest, acc, x, h => by
    simp only [usesBlock]
    simp only [refsB, List.mem_append] at h
    apply spec_uses_B rest
    rcases h with h | h | h
    · exact Or.inl (spec_uses_S s acc x (Or.inl h))
    · exact Or.inl (spec_uses_S s acc x (Or.inr h))
    · exact Or.inr h
theorem spec_uses_S : ∀ (s : Stmt) (acc : Std.HashSet String) x,
    (acc.contains x = true ∨ x ∈ refsS s) → (usesStmt acc s).contains x = true
  | .let_ _ _ e, acc, x, h | .var_ _ _ e, acc, x, h | .return_ e, acc, x, h => by
    simp only [usesStmt]; simp only [refsS] at h; exact spec_uses_E e acc x h
  | .assign ts, acc, x, h => by
    simp only [usesStmt]; simp only [refsS] at h; exact spec_uses_T ts acc x h
  | .match_ sc _ arms d, acc, x, h => by
    cases d with
    | none =>
      simp only [usesStmt]
      simp only [refsS, List.mem_append, List.not_mem_nil, or_false] at h
      apply spec_uses_A arms
      rcases h with h | h | h
      · exact Or.inl (spec_uses_E sc acc x (Or.inl h))
      · exact Or.inl (spec_uses_E sc acc x (Or.inr h))
      · exact Or.inr h
    | some b =>
      simp only [usesStmt]
      simp only [refsS, List.mem_append] at h
      apply spec_uses_B b
      rcases h with h | (h | h) | h
      · exact Or.inl (spec_uses_A arms _ x (Or.inl (spec_uses_E sc acc x (Or.inl h))))
      · exact Or.inl (spec_uses_A arms _ x (Or.inl (spec_uses_E sc acc x (Or.inr h))))
      · exact Or.inl (spec_uses_A arms _ x (Or.inr h))
      · exact Or.inr h
  | .if_ c t e, acc, x, h => by
    simp only [usesStmt]
    simp only [refsS, List.mem_append] at h
    apply spec_uses_B e
    rcases h with h | (h | h) | h
    · exact Or.inl (spec_uses_B t _ x (Or.inl (spec_uses_E c acc x (Or.inl h))))
    · exact Or.inl (spec_uses_B t _ x (Or.inl (spec_uses_E c acc x (Or.inr h))))
    · exact Or.inl (spec_uses_B t _ x (Or.inr h))
    · exact Or.inr h
  | .loop b, acc, x, h => by
    simp only [usesStmt]; simp only [refsS] at h; exact spec_uses_B b acc x h
  | .declare _ _, acc, x, h | .continue_, acc, x, h | .unreachable_, acc, x, h => by
    simp only [usesStmt]; simpa [refsS] using h
theorem spec_uses_T : ∀ (ts : List (String × Expr)) (acc : Std.HashSet String) x,
    (acc.contains x = true ∨ x ∈ ts.map (·.1) ++ refsFs ts) → (usesAssigns acc ts).contains x = true
  | [], acc, x, h => by simpa [usesAssigns, refsFs] using h
  | (n, e) :: ts, acc, x, h => by
    simp only [usesAssigns]
    simp only [List.map_cons, refsFs, List.cons_append, List.mem_cons, List.mem_append] at h
    apply spec_uses_T ts
    simp only [List.mem_append]
    rcases h with h | h | h | h | h
    · exact Or.inl (spec_uses_E e _ x (Or.inl ((spec_ins _ _ _).2 (Or.inr h))))
    · exact Or.inl (spec_uses_E e _ x (Or.inl ((spec_ins _ _ _).2 (Or.inl h))))
    · exact Or.inr (Or.inl h)
    · exact Or.inl (spec_uses_E e _ x (Or.inr h))
    · exact Or.inr (Or.inr h)
theorem spec_uses_A : ∀ (arms : List Arm) (acc : Std.HashSet String) x,
    (acc.contains x = true ∨ x ∈ refsArms arms) → (usesArms acc arms).contains x = true
  | [], acc, x, h => by simpa [usesArms, refsArms] using h
  | .mk _ _ b :: arms, acc, x, h => by
    simp only [usesArms]
    simp only [refsArms, List.mem_append] at h
    apply spec_uses_A arms
    rcases h with h | h | h
    · exact Or.inl (spec_uses_B b acc x (Or.inl h))
    · exact Or.inl (spec_uses_B b acc x (Or.inr h))
    · exact Or.inr h
theorem spec_uses_E : ∀ (e : Expr) (acc : Std.HashSet String) x,
    (acc.contains x = true ∨ x ∈ refsE e) → (usesExpr acc e).contains x = true
  | .var n, acc, x, h => by
    simp only [usesExpr]; simp only [refsE, List.mem_singleton] at h
    exact (spec_ins _ _ _).2 h.symm
  | .lit _, acc, x, h => by simp only [usesExpr]; simpa [refsE] using h
  | .call _ as, acc, x, h | .prim _ as, acc, x, h => by
    simp only [usesExpr]; simp only [refsE] at h; exact spec_uses_Es as acc x h
  | .apply g as, acc, x, h => by
    simp only [usesExpr]; simp only [refsE, List.mem_append] at h
    apply spec_uses_Es as
    rcases h with h | h | h
    · exact Or.inl (spec_uses_E g acc x (Or.inl h))
    · exact Or.inl (spec_uses_E g acc x (Or.inr h))
    · exact Or.inr h
  | .field e _, acc, x, h => by simp only [usesExpr]; simp only [refsE] at h; exact spec_uses_E e acc x h
  | .construct _ _ as, acc, x, h => by
    simp only [usesExpr]; simp only [refsE] at h; exact spec_uses_F as acc x h
  | .lambda _ _ b, acc, x, h => by simp only [usesExpr]; simp only [refsE] at h; exact spec_uses_B b acc x h
theorem spec_uses_Es : ∀ (es : List Expr) (acc : Std.HashSet String) x,
    (acc.contains x = true ∨ x ∈ refsEs es) → (usesExprs acc es).contains x = true
  | [], acc, x, h => by simpa [usesExprs, refsEs] using h
  | e :: es, acc, x, h => by
    simp only [usesExprs]; simp only [refsEs, List.mem_append] at h
    apply spec_uses_Es es
    rcases h with h | h | h
    · exact Or.inl (spec_uses_E e acc x (Or.inl h))
    · exact Or.inl (spec_uses_E e acc x (Or.inr h))
    · exact Or.inr h
theorem spec_uses_F : ∀ (es : List (String × Expr)) (acc : Std.HashSet String) x,
    (acc.contains x = true ∨ x ∈ refsFs es) → (usesFields acc es).contains x = true
  | [], acc, x, h => by simpa [usesFields, refsFs] using h
  | (_, e) :: es, acc, x, h => by
    simp only [usesFields]; simp only [refsFs, List.mem_append] at h
    apply spec_uses_F es
    rcases h with h | h | h
    · exact Or.inl (spec_uses_E e acc x (Or.inl h))
    · exact Or.inl (spec_uses_E e acc x (Or.inr h))
    · exact Or.inr h
end

/-! ## Fresh names -/

theorem spec_nodot_nat (n : Nat) : '·' ∉ (toString n).toList := by
  intro h
  change '·' ∈ (String.ofList (Nat.toDigits 10 n)).toList at h
  rw [String.toList_ofList] at h
  have := Nat.isDigit_of_mem_toDigits (by decide) (by decide) h
  exact absurd this (by decide)

theorem spec_nodot_cand {base : String} (hb : '·' ∉ base.toList) (k : Nat) : '·' ∉ (candName base k).toList := by
  cases k with
  | zero => exact hb
  | succ k =>
    rw [candName_succ, String.toList_append, List.mem_append, not_or]
    exact ⟨hb, spec_nodot_nat _⟩

theorem spec_dot_stack (v : String) : '·' ∈ (stackOf v).toList := by
  show '·' ∈ (v ++ "·stack").toList
  rw [String.toList_append, List.mem_append]; exact Or.inr (by decide)

theorem spec_stackOf_inj {v w : String} (h : stackOf v = stackOf w) : v = w :=
  (String.append_left_inj "·stack").1 h

theorem spec_ite_t {α : Type} {b : Bool} (h : b = true) (x y : α) : (if b = true then x else y) = x := by
  simp [h]

theorem spec_ite_f {α : Type} {b : Bool} (h : b = false) (x y : α) : (if b = true then x else y) = y := by
  simp [h]

theorem spec_run_bind {α β : Type} (x : UM α) (f : α → UM β) (S : UState) :
    (x >>= f).run S = (f (x.run S).1).run (x.run S).2 := rfl

theorem spec_run_pure {α : Type} (a : α) (S : UState) : (pure a : UM α).run S = (a, S) := rfl

theorem spec_fresh (base : String) (S : UState) : ∃ k,
    (freshName base).run S = (candName base k, { S with used := S.used.insert (candName base k) }) ∧
    S.used.contains (candName base k) = false := by
  obtain ⟨j, _, hfree, _, heq⟩ := fresh_name_exact base S.used
  refine ⟨j, ?_, hfree⟩
  show (firstFree (fun x => S.used.contains x) base (S.used.size + 1) 0, _) = _
  rw [heq]

/-- `S'` is `S` with the fresh names `ns` drawn, in order. -/
structure spec_Dr (S S' : UState) (ns : List String) : Prop where
  used : ∀ x, S'.used.contains x = true ↔ S.used.contains x = true ∨ x ∈ ns
  nodup : ns.Nodup
  fresh : ∀ n ∈ ns, S.used.contains n = false
  nodot : ∀ n ∈ ns, '·' ∉ n.toList
  sites : S'.sites = S.sites
  ok : S'.ok = S.ok

theorem spec_Dr_nil (S : UState) : spec_Dr S S [] :=
  ⟨fun x => by simp, List.nodup_nil, by simp, by simp, rfl, rfl⟩

theorem spec_Dr_trans {S S1 S2 : UState} {a b : List String} (h1 : spec_Dr S S1 a) (h2 : spec_Dr S1 S2 b) :
    spec_Dr S S2 (a ++ b) where
  used x := by rw [h2.used, h1.used, List.mem_append, or_assoc]
  nodup := by
    refine List.nodup_append.2 ⟨h1.nodup, h2.nodup, fun x hx y hy hxy => ?_⟩
    subst hxy
    have := h2.fresh x hy
    rw [(h1.used x).2 (Or.inr hx)] at this
    exact Bool.noConfusion this
  fresh n hn := by
    rcases List.mem_append.1 hn with hn | hn
    · exact h1.fresh n hn
    · have := h2.fresh n hn
      cases hc : S.used.contains n
      · rfl
      · rw [(h1.used n).2 (Or.inl hc)] at this; exact this
  nodot n hn := by
    rcases List.mem_append.1 hn with hn | hn
    · exact h1.nodot n hn
    · exact h2.nodot n hn
  sites := h2.sites.trans h1.sites
  ok := h2.ok.trans h1.ok

theorem spec_Dr_grow {S S' : UState} {ns : List String} (h : spec_Dr S S' ns) {x : String}
    (hx : S.used.contains x = true) : S'.used.contains x = true := (h.used x).2 (Or.inl hx)

theorem spec_Dr_fresh {base : String} (hb : '·' ∉ base.toList) (S : UState) :
    spec_Dr S ((freshName base).run S).2 [((freshName base).run S).1] := by
  obtain ⟨k, h, hf⟩ := spec_fresh base S
  rw [h]
  exact ⟨fun x => by simp only [List.mem_singleton]; rw [spec_ins]; exact or_comm,
    List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩, by simpa using hf, by simpa using spec_nodot_cand hb k, rfl, rfl⟩

theorem spec_mapM_fresh (g : String → String) : ∀ (L : List String) (S : UState),
    (∀ v ∈ L, '·' ∉ (g v).toList) →
    let R := (L.mapM (fun v => do let n ← freshName (g v); pure (v, n))).run S
    R.1.map (·.1) = L ∧ spec_Dr S R.2 (R.1.map (·.2))
  | [], S, _ => ⟨rfl, spec_Dr_nil S⟩
  | v :: L, S, hg => by
    have e : (List.mapM (fun v => do let n ← freshName (g v); pure (v, n)) (v :: L)).run S =
        (((v, ((freshName (g v)).run S).1) ::
          ((L.mapM (fun v => do let n ← freshName (g v); pure (v, n))).run ((freshName (g v)).run S).2).1),
         ((L.mapM (fun v => do let n ← freshName (g v); pure (v, n))).run ((freshName (g v)).run S).2).2) := by
      rw [List.mapM_cons]; rfl
    simp only []
    rw [e]
    obtain ⟨h1, h2⟩ := spec_mapM_fresh g L ((freshName (g v)).run S).2 (fun w hw => hg w (List.mem_cons_of_mem _ hw))
    refine ⟨by simpa using h1, ?_⟩
    simp only [List.map_cons]
    exact spec_Dr_trans (a := [_]) (spec_Dr_fresh (hg v List.mem_cons_self) S) h2

/-- `spec_mapM_fresh` without the hypothesis on the bases: the drawn names are new and distinct. -/
theorem spec_mapM_fresh' (g : String → String) : ∀ (L : List String) (S : UState),
    let R := (L.mapM (fun v => do let n ← freshName (g v); pure (v, n))).run S
    R.1.map (·.1) = L ∧ (∀ x, R.2.used.contains x = true ↔ S.used.contains x = true ∨ x ∈ R.1.map (·.2)) ∧
      (R.1.map (·.2)).Nodup ∧ ∀ n ∈ R.1.map (·.2), S.used.contains n = false
  | [], S => ⟨rfl, fun x => by simp [StateT.run, pure, StateT.pure], List.nodup_nil,
      by simp [StateT.run, pure, StateT.pure]⟩
  | v :: L, S => by
    have e : (List.mapM (fun v => do let n ← freshName (g v); pure (v, n)) (v :: L)).run S =
        (((v, ((freshName (g v)).run S).1) ::
          ((L.mapM (fun v => do let n ← freshName (g v); pure (v, n))).run ((freshName (g v)).run S).2).1),
         ((L.mapM (fun v => do let n ← freshName (g v); pure (v, n))).run ((freshName (g v)).run S).2).2) := by
      rw [List.mapM_cons]; rfl
    simp only []
    rw [e]
    obtain ⟨k, hk, hf⟩ := spec_fresh (g v) S
    obtain ⟨h1, h2, h3, h4⟩ := spec_mapM_fresh' g L ((freshName (g v)).run S).2
    rw [hk] at h1 h2 h3 h4 ⊢
    dsimp only at h1 h2 h3 h4 ⊢
    simp only [List.map_cons]
    refine ⟨by simpa using h1, fun x => ?_, List.nodup_cons.2 ⟨fun hm => ?_, h3⟩, fun n hn => ?_⟩
    · rw [h2, spec_ins, List.mem_cons]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
    · have := h4 _ hm
      simp at this
    · rcases List.mem_cons.1 hn with rfl | hn
      · simpa using hf
      · have := h4 n hn
        cases hc : S.used.contains n
        · rfl
        · simp [Std.HashSet.contains_insert, hc] at this

/-! ## A copy of the unwinding loop -/

/-- What a site recorded by the rewrite satisfies: its result variable is fresh (no `·`), it
saves names of the original function, and its continuation mentions only those and `rv`. -/
def spec_SiteOk (c : Ctx) (st : Site) : Prop :=
  '·' ∉ st.rv.toList ∧ (∀ x ∈ st.saved, c.On x = true) ∧ ∀ x ∈ spec_nB st.cont, c.On x = true ∨ x = st.rv

/-- The state of the pass after the rewrite: the names of the function, the depth and the
sites' result variables are taken. -/
def spec_InvB (c : Ctx) (S : UState) : Prop :=
  (∀ n, c.On n = true → S.used.contains n = true) ∧ S.used.contains c.depth = true ∧
    ∀ st ∈ c.sites, S.used.contains st.rv = true

/-- Every name of `b` is a stack (`v·stack`, `v` without `·`) or a name without `·` taken in `U`. -/
def spec_SK (c : Ctx) (w : String) : Prop :=
  '·' ∉ w.toList ∧ ((∃ st ∈ c.sites, w ∈ st.saved) ∨ (w = "site" ∧ c.single = false))

def spec_NOK (c : Ctx) (U : Std.HashSet String) (b : List Stmt) : Prop :=
  ∀ x ∈ spec_nB b, (∃ w, spec_SK c w ∧ x = stackOf w) ∨ ('·' ∉ x.toList ∧ U.contains x = true)

theorem spec_InvB_grow {c : Ctx} {S S' : UState} (h : spec_InvB c S)
    (hg : ∀ x, S.used.contains x = true → S'.used.contains x = true) : spec_InvB c S' :=
  ⟨fun n hn => hg _ (h.1 n hn), hg _ h.2.1, fun st hst => hg _ (h.2.2 st hst)⟩

theorem spec_NOK_grow {c : Ctx} {U U' : Std.HashSet String} {b : List Stmt} (h : spec_NOK c U b)
    (hg : ∀ x, U.contains x = true → U'.contains x = true) : spec_NOK c U' b := fun x hx =>
  (h x hx).imp id (fun h => ⟨h.1, hg _ h.2⟩)

theorem spec_NOK_append {c : Ctx} {U : Std.HashSet String} {a b : List Stmt} (ha : spec_NOK c U a) (hb : spec_NOK c U b) :
    spec_NOK c U (a ++ b) := fun x hx => by
  rw [spec_nB_append, List.mem_append] at hx
  exact hx.elim (ha x) (hb x)

theorem spec_lookup_mem {α : Type} [BEq α] : ∀ (l : List (α × String)) (x : α) (y : String),
    l.lookup x = some y → y ∈ l.map (·.2)
  | [], _, _, h => by simp at h
  | (a, b) :: l, x, y, h => by
    simp only [List.lookup_cons] at h
    split at h
    · cases h; simp
    · exact List.mem_cons_of_mem _ (spec_lookup_mem l x y h)

/-- One frame of `unwindFrom` (its `frames`' function). -/
def spec_frameM (tyOf : String → Option Ty) (τ : Ty) (result : String) :
    Site × Nat → UM (Nat × List Stmt) := fun ((s : Site), i) => do
  let fresh : List (String × String) ← s.saved.mapM fun v => do return (v, ← freshName v)
  let pops := fresh.flatMap fun (v, v') =>
    [Stmt.let_ v' (tyOf v).get! (.prim .stack_top [.var s!"{v}·stack"]),
     .assign [(s!"{v}·stack", .prim .stack_pop [.var s!"{v}·stack"])]]
  let block := [Stmt.let_ s.rv τ (.var result)] ++ returnsTo result [] s.cont
  let locals := (localsOfBlock #[] block).toList.eraseDups
  let renames ← locals.mapM fun n => do return (n, ← freshName n)
  let r (n : String) : String := (renames.lookup n <|> fresh.lookup n).getD n
  return (i, pops ++ renameBlock r block)

/-- `unrecurse`'s `unwindFrom`, with its context as arguments. -/
def spec_unw (tyOf : String → Option Ty) (τ : Ty) (depth : String) (sites : Array Site) (v : Expr) :
    UM (List Stmt) := do
  let result ← freshName "result"
  let site ← freshName "site"
  let frames ← sites.toList.zipIdx.mapM (spec_frameM tyOf τ result)
  let dispatch := frames.foldr (init := [Stmt.unreachable_]) fun (i, b) els =>
    if sites.size == 1 then b else [.if_ (.prim .nat_eq [.var site, nat i]) b els]
  let popSite := if sites.size == 1 then [] else
    [Stmt.let_ site .nat (.prim .stack_top [.var "site·stack"]),
     .assign [("site·stack", .prim .stack_pop [.var "site·stack"])]]
  return [.var_ result τ v, .loop
    [.if_ (.prim .nat_eq [.var depth, nat 0]) [.return_ (.var result)]
      ([.assign [(depth, .prim .nat_sub [.var depth, nat 1])]] ++ popSite ++ dispatch)]]

theorem spec_frames (c : Ctx) (result : String) (hres : '·' ∉ result.toList)
    (hOn : ∀ x, c.On x = true → '·' ∉ x.toList) :
    ∀ (L : List Site) (n : Nat) (S : UState), (∀ s ∈ L, spec_SiteOk c s) →
    let R := ((L.zipIdx n).mapM (spec_frameM c.tyOf c.fd.ret result)).run S
    ∃ names : List (List (String × String) × List (String × String)),
      R.1 = ((L.zip names).zipIdx n).map (fun ((s, fr, rn), i) => (i, frameCode c.tyOf c.fd.ret result s fr rn)) ∧
      names.length = L.length ∧
      (∀ (i : Nat) (s : Site) (fr rn : List (String × String)), L[i]? = some s → names[i]? = some (fr, rn) →
        fr.map (·.1) = s.saved ∧ rn.map (·.1) = (localsOfBlock #[] (frameBlock c.fd.ret result s)).toList.eraseDups) ∧
      spec_Dr S R.2 (names.flatMap (fun p => p.1.map (·.2) ++ p.2.map (·.2)))
  | [], n, S, _ => ⟨[], rfl, rfl, fun i s _ _ h => by simp at h, spec_Dr_nil S⟩
  | s :: L, n, S, hL => by
    obtain ⟨hrv, hsv, hsc⟩ := hL s List.mem_cons_self
    let F := fun v : String => (do let n ← freshName v; pure (v, n) : UM (String × String))
    let p1 := (s.saved.mapM F).run S
    let p2 := (((localsOfBlock #[] (frameBlock c.fd.ret result s)).toList.eraseDups).mapM F).run p1.2
    let p3 := (((L.zipIdx (n + 1)).mapM (spec_frameM c.tyOf c.fd.ret result))).run p2.2
    have e : (((s :: L).zipIdx n).mapM (spec_frameM c.tyOf c.fd.ret result)).run S =
        ((n, frameCode c.tyOf c.fd.ret result s p1.1 p2.1) :: p3.1, p3.2) := by
      rw [List.zipIdx_cons, List.mapM_cons]; rfl
    simp only []
    rw [e]
    obtain ⟨h1a, h1b⟩ := spec_mapM_fresh id s.saved S (fun v hv => hOn v (hsv v hv))
    obtain ⟨h2a, h2b⟩ := spec_mapM_fresh id ((localsOfBlock #[] (frameBlock c.fd.ret result s)).toList.eraseDups) p1.2
      (fun x hx => by
        rw [List.mem_eraseDups] at hx
        have hx' := spec_locN_B _ x hx
        simp only [frameBlock, spec_nB_append, List.mem_append, spec_nB, spec_nS, spec_nE, List.mem_cons,
          List.not_mem_nil, or_false, List.append_nil] at hx'
        rcases hx' with (rfl | rfl) | hx'
        · exact hrv
        · exact hres
        · rcases spec_rt_B result [] s.cont x hx' with hx' | rfl | hx'
          · rcases hsc x hx' with h | rfl
            · exact hOn x h
            · exact hrv
          · exact hres
          · simp [spec_nB] at hx')
    obtain ⟨names, h3a, h3b, h3c, h3d⟩ := spec_frames c result hres hOn L (n + 1) p2.2
      (fun s' hs' => hL s' (List.mem_cons_of_mem _ hs'))
    refine ⟨(p1.1, p2.1) :: names, ?_, by simp [h3b], ?_, ?_⟩
    · simp only [List.zip_cons_cons, List.zipIdx_cons, List.map_cons]
      exact congrArg _ h3a
    · intro i s' fr rn hs hn
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hs hn
        subst hs; obtain ⟨rfl, rfl⟩ := hn
        exact ⟨h1a, h2a⟩
      | succ i =>
        simp only [List.getElem?_cons_succ] at hs hn
        exact h3c i s' fr rn hs hn
    · simp only [List.flatMap_cons]
      exact spec_Dr_trans (spec_Dr_trans h1b h2b) h3d

theorem spec_pops_names (tyOf : String → Option Ty) : ∀ (fr : List (String × String)) x,
    x ∈ spec_nB (fr.flatMap fun (v, v') =>
      [Stmt.let_ v' (tyOf v).get! (.prim .stack_top [.var s!"{v}·stack"]),
       .assign [(s!"{v}·stack", .prim .stack_pop [.var s!"{v}·stack"])]]) →
    x ∈ fr.map (·.2) ∨ ∃ v ∈ fr.map (·.1), x = stackOf v
  | [], x, h => by simp [spec_nB] at h
  | (v, v') :: fr, x, h => by
    simp only [List.flatMap_cons] at h
    rw [spec_nB_append, List.mem_append] at h
    rcases h with h | h
    · simp only [spec_nB, spec_nS, spec_nE, spec_nEs, spec_nF, List.map_cons, List.map_nil, List.append_nil,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h
      · exact Or.inl (by simp [h])
      all_goals exact Or.inr ⟨v, by simp, h⟩
    · rcases spec_pops_names tyOf fr x h with h | ⟨w, hw, h⟩
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inr ⟨w, List.mem_cons_of_mem _ hw, h⟩

theorem spec_frame_names (tyOf : String → Option Ty) (τ : Ty) (result : String) (s : Site)
    (fr rn : List (String × String)) (x : String) (h : x ∈ spec_nB (frameCode tyOf τ result s fr rn)) :
    x ∈ fr.map (·.2) ∨ (∃ v ∈ fr.map (·.1), x = stackOf v) ∨ x ∈ rn.map (·.2) ∨ x = s.rv ∨ x = result ∨
      x ∈ spec_nB s.cont := by
  simp only [frameCode] at h
  rw [spec_nB_append, List.mem_append] at h
  rcases h with h | h
  · rcases spec_pops_names tyOf fr x h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rw [spec_renN_B, List.mem_map] at h
    obtain ⟨y, hy, rfl⟩ := h
    have hy' : y = s.rv ∨ y = result ∨ y ∈ spec_nB s.cont := by
      simp only [spec_nB_append, List.mem_append, spec_nB, spec_nS, spec_nE, List.mem_cons,
        List.not_mem_nil, or_false, List.append_nil] at hy
      rcases hy with (rfl | rfl) | hy
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases spec_rt_B result [] s.cont y hy with hy | rfl | hy
        · exact Or.inr (Or.inr hy)
        · exact Or.inr (Or.inl rfl)
        · simp [spec_nB] at hy
    cases h1 : rn.lookup y with
    | some z =>
      have key : (some z <|> fr.lookup y).getD y = z := rfl
      rw [key]
      exact Or.inr (Or.inr (Or.inl (spec_lookup_mem rn y z h1)))
    | none =>
      cases h2 : fr.lookup y with
      | some z =>
        have key : ((none : Option String) <|> some z).getD y = z := rfl
        rw [key]
        exact Or.inl (spec_lookup_mem fr y z h2)
      | none =>
        have key : ((none : Option String) <|> none).getD y = y := rfl
        rw [key]
        exact Or.inr (Or.inr (Or.inr hy'))

theorem spec_foldr_names (site : String) (g : Nat × List Stmt → List Stmt → List Stmt)
    (hg : ∀ p els x, x ∈ spec_nB (g p els) → x = site ∨ x ∈ spec_nB p.2 ∨ x ∈ spec_nB els) :
    ∀ (frames : List (Nat × List Stmt)) x, x ∈ spec_nB (frames.foldr (init := [Stmt.unreachable_]) g) →
    x = site ∨ ∃ p ∈ frames, x ∈ spec_nB p.2
  | [], x, h => by simp [spec_nB, spec_nS] at h
  | p :: frames, x, h => by
    simp only [List.foldr_cons] at h
    rcases hg p _ x h with h | h | h
    · exact Or.inl h
    · exact Or.inr ⟨p, List.mem_cons_self, h⟩
    · rcases spec_foldr_names site g hg frames x h with h | ⟨q, hq, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, h⟩

theorem spec_dispatch_names (single : Bool) (site : String) (frames : List (Nat × List Stmt)) (x : String)
    (h : x ∈ spec_nB (frames.foldr (init := [Stmt.unreachable_]) fun (i, b) els =>
      if single then b else [.if_ (.prim .nat_eq [.var site, nat i]) b els])) :
    x = site ∨ ∃ p ∈ frames, x ∈ spec_nB p.2 := by
  refine spec_foldr_names site _ (fun p els x hx => ?_) frames x h
  obtain ⟨i, b⟩ := p
  cases single
  · simp only [spec_nB, spec_nS, spec_nE, spec_nEs, nat, List.append_nil, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false, Bool.false_eq_true, ite_false] at hx
    rcases hx with (h' | h') | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr h')
  · simp only [ite_true] at hx
    exact Or.inr (Or.inl hx)

theorem spec_unw_ok (c : Ctx) (sites : Array Site) (hcs : c.sites = sites.toList)
    (hOn : ∀ x, c.On x = true → '·' ∉ x.toList) (hdep : '·' ∉ c.depth.toList)
    (hsites : ∀ st ∈ c.sites, spec_SiteOk c st) (v : Expr) (hv : ∀ x ∈ spec_nE v, c.On x = true)
    (S : UState) (hI : spec_InvB c S) :
    let R := (spec_unw c.tyOf c.fd.ret c.depth sites v).run S
    BaseCopy c v R.1 ∧ dropSitePushes R.1 = R.1 ∧ (∀ x, S.used.contains x = true → R.2.used.contains x = true) ∧
      spec_NOK c R.2.used R.1 ∧ R.2.sites = S.sites ∧ R.2.ok = S.ok := by
  have hD1 := spec_Dr_fresh (base := "result") (by decide) S
  generalize hR1 : (freshName "result").run S = R1 at hD1
  obtain ⟨result, S1⟩ := R1
  have hD2 := spec_Dr_fresh (base := "site") (by decide) S1
  generalize hR2 : (freshName "site").run S1 = R2 at hD2
  obtain ⟨site, S2⟩ := R2
  have hres : '·' ∉ result.toList := hD1.nodot _ (by simp)
  obtain ⟨names, hfr, hlen, hfit, hD3⟩ := spec_frames c result hres hOn sites.toList 0 S2
    (fun st hst => hsites st (hcs ▸ hst))
  generalize hR3 : (sites.toList.zipIdx.mapM (spec_frameM c.tyOf c.fd.ret result)).run S2 = R3 at hfr hD3
  obtain ⟨frames, S3⟩ := R3
  simp only at hfr hD3
  have e : (spec_unw c.tyOf c.fd.ret c.depth sites v).run S =
      ([.var_ result c.fd.ret v, .loop
        [.if_ (.prim .nat_eq [.var c.depth, nat 0]) [.return_ (.var result)]
          ([.assign [(c.depth, .prim .nat_sub [.var c.depth, nat 1])]] ++
            (if sites.size == 1 then [] else
              [Stmt.let_ site .nat (.prim .stack_top [.var "site·stack"]),
               .assign [("site·stack", .prim .stack_pop [.var "site·stack"])]]) ++
            frames.foldr (init := [Stmt.unreachable_]) fun (i, b) els =>
              if sites.size == 1 then b else [.if_ (.prim .nat_eq [.var site, nat i]) b els])]], S3) := by
    simp only [spec_unw, spec_run_bind, hR1, hR2, hR3]
    rfl
  simp only []
  rw [e]
  have hD := spec_Dr_trans (spec_Dr_trans hD1 hD2) hD3
  have hcn : copyNames result site names =
      [result] ++ [site] ++ names.flatMap (fun p => p.1.map (·.2) ++ p.2.map (·.2)) := by
    simp only [copyNames, List.cons_append, List.nil_append]
  have hsingle : c.single = (sites.size == 1) := by simp [Ctx.single, hcs]
  have hidx : ∀ p ∈ frames, ∃ (i : Nat) (st : Site) (fr rn : List (String × String)),
      sites.toList[i]? = some st ∧ names[i]? = some (fr, rn) ∧ p.2 = frameCode c.tyOf c.fd.ret result st fr rn := by
    intro p hp
    rw [hfr, List.mem_map] at hp
    obtain ⟨⟨⟨st, fr, rn⟩, i⟩, hq, rfl⟩ := hp
    rw [List.mem_zipIdx_iff_getElem?, List.getElem?_zip_eq_some] at hq
    exact ⟨i, st, fr, rn, hq.1, hq.2, rfl⟩
  have hfresh : ∀ k ∈ copyNames result site names, S.used.contains k = false ∧ '·' ∉ k.toList := by
    intro k hk
    rw [hcn] at hk
    exact ⟨hD.fresh k hk, hD.nodot k hk⟩
  have hU : ∀ k ∈ copyNames result site names, S3.used.contains k = true := by
    intro k hk; rw [hcn] at hk; exact (hD.used k).2 (Or.inr hk)
  have hgrow : ∀ x, S.used.contains x = true → S3.used.contains x = true := fun x hx => (hD.used x).2 (Or.inl hx)
  refine ⟨⟨result, site, names, ?_, ⟨by rw [hlen, hcs], fun i st fr rn hs hn => hfit i st fr rn (hcs ▸ hs) hn⟩,
    by rw [hcn]; exact hD.nodup, fun k hk => ?_⟩, rfl, hgrow, ?_, by rw [hD.sites], by rw [hD.ok]⟩
  · rw [hsingle, hcs, hfr]
    rfl
  · obtain ⟨hk1, hk2⟩ := hfresh k hk
    refine ⟨fun hOn' => ?_, fun h => ?_, fun h => ?_, fun w h => ?_, fun st hst h => ?_⟩
    · rw [hI.1 k hOn'] at hk1; exact Bool.noConfusion hk1
    · rw [h, hI.2.1] at hk1; exact Bool.noConfusion hk1
    · subst h; exact hk2 (by decide)
    · subst h; exact hk2 (spec_dot_stack w)
    · rw [h, hI.2.2 st hst] at hk1; exact Bool.noConfusion hk1
  · have hres' : S3.used.contains result = true := hU result (by simp [copyNames])
    have hsite' : S3.used.contains site = true := hU site (by simp [copyNames])
    have hsited : '·' ∉ site.toList := (hfresh site (by simp [copyNames])).2
    have hdepU : S3.used.contains c.depth = true := hgrow _ hI.2.1
    have hOnU : ∀ x, c.On x = true → S3.used.contains x = true := fun x hx => hgrow _ (hI.1 x hx)
    intro x hx
    simp only [spec_nB, spec_nS, spec_nE, spec_nEs, spec_nF, nat, List.append_nil, List.map_cons,
      List.map_nil, List.mem_cons, List.mem_append, List.nil_append,
      List.cons_append, spec_nB_append] at hx
    rcases hx with rfl | hx | rfl | rfl | rfl | rfl | hx | hx
    · exact Or.inr ⟨hres, hres'⟩
    · exact Or.inr ⟨hOn x (hv x hx), hOnU x (hv x hx)⟩
    · exact Or.inr ⟨hdep, hdepU⟩
    · exact Or.inr ⟨hres, hres'⟩
    · exact Or.inr ⟨hdep, hdepU⟩
    · exact Or.inr ⟨hdep, hdepU⟩
    · split at hx
      · simp [spec_nB] at hx
      · simp only [spec_nB, spec_nS, spec_nE, spec_nEs, spec_nF, List.map_cons, List.map_nil, List.mem_cons,
           List.not_mem_nil, or_false, List.append_nil, List.cons_append, List.nil_append] at hx
        rename_i hsg
        have hsng : c.single = false := by
          simp only [Ctx.single, hcs, Array.length_toList]; simpa using hsg
        have hsst : ∃ w, spec_SK c w ∧ "site·stack" = stackOf w := ⟨"site", ⟨by decide, Or.inr ⟨rfl, hsng⟩⟩, rfl⟩
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact Or.inr ⟨hsited, hsite'⟩
        all_goals exact Or.inl hsst
    · have hdisp := spec_foldr_names site _ (fun p els y hy => by
        split at hy
        · exact Or.inr (Or.inl hy)
        · simp only [spec_nB, spec_nS, spec_nE, spec_nEs, List.append_nil, List.mem_append,
            List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with (h' | h') | h'
          · exact Or.inl h'
          · exact Or.inr (Or.inl h')
          · exact Or.inr (Or.inr h')) frames x hx
      rcases hdisp with rfl | ⟨p, hp, hx⟩
      · exact Or.inr ⟨hsited, hsite'⟩
      obtain ⟨i, st, fr, rn, hs, hn, hp2⟩ := hidx p hp
      rw [hp2] at hx
      have hst : st ∈ c.sites := by rw [hcs]; exact List.mem_of_getElem? hs
      obtain ⟨hrv, hsv, hsc⟩ := hsites st hst
      have hfl : List.flatMap (fun p => p.1.map (·.2) ++ p.2.map (·.2)) names ⊆
          names.flatMap (fun p => p.1.map (·.2) ++ p.2.map (·.2)) := fun _ h => h
      have hin : ∀ y, y ∈ fr.map (·.2) ∨ y ∈ rn.map (·.2) → '·' ∉ y.toList ∧ S3.used.contains y = true := by
        intro y hy
        have hy' : y ∈ names.flatMap (fun p => p.1.map (·.2) ++ p.2.map (·.2)) :=
          List.mem_flatMap.2 ⟨(fr, rn), List.mem_of_getElem? hn, List.mem_append.2 hy⟩
        exact ⟨hD.nodot y (List.mem_append.2 (Or.inr hy')), (hD.used y).2 (Or.inr (List.mem_append.2 (Or.inr hy')))⟩
      rcases spec_frame_names _ _ _ _ _ _ x hx with h | ⟨w, hw, rfl⟩ | h | rfl | rfl | h
      · exact Or.inr (hin x (Or.inl h))
      · refine Or.inl ⟨w, ?_, rfl⟩
        rw [(hfit i st fr rn hs hn).1] at hw
        exact ⟨hOn w (hsv w hw), Or.inl ⟨st, hst, hw⟩⟩
      · exact Or.inr (hin x (Or.inr h))
      · exact Or.inr ⟨hrv, hgrow _ (hI.2.2 st hst)⟩
      · exact Or.inr ⟨hres, hres'⟩
      · rcases hsc x h with h | rfl
        · exact Or.inr ⟨hOn x h, hOnU x h⟩
        · exact Or.inr ⟨hrv, hgrow _ (hI.2.2 st hst)⟩

/-! ## `atBases` and `dropSitePushes` -/

/-- With one site, the pass drops the site-number pushes. -/
def spec_fx (c : Ctx) (b : List Stmt) : List Stmt := if c.single then dropSitePushes b else b
def spec_fxA (c : Ctx) (arms : List Arm) : List Arm := if c.single then dropSiteArms arms else arms
def spec_fxO (c : Ctx) (d : Option (List Stmt)) : Option (List Stmt) := if c.single then dropSiteOpt d else d

theorem spec_drop_append : ∀ (a b : List Stmt), dropSitePushes (a ++ b) = dropSitePushes a ++ dropSitePushes b
  | [], b => rfl
  | s :: a, b => by simp only [List.cons_append, dropSitePushes, spec_drop_append a b, List.append_assoc]

theorem spec_fx_append (c : Ctx) (a b : List Stmt) : spec_fx c (a ++ b) = spec_fx c a ++ spec_fx c b := by
  unfold spec_fx; split <;> simp [spec_drop_append]

theorem spec_fx_if (c : Ctx) (x : Expr) (t e : List Stmt) :
    spec_fx c [.if_ x t e] = [.if_ x (spec_fx c t) (spec_fx c e)] := by
  unfold spec_fx; split <;> simp [dropSitePushes, dropSiteStmt]

theorem spec_fx_match (c : Ctx) (sc : Expr) (ty : Ty) (arms : List Arm) (d : Option (List Stmt)) :
    spec_fx c [.match_ sc ty arms d] = [.match_ sc ty (spec_fxA c arms) (spec_fxO c d)] := by
  unfold spec_fx spec_fxA spec_fxO; split <;> simp [dropSitePushes, dropSiteStmt]

theorem spec_fxA_cons (c : Ctx) (k : String) (bs : List (String × String)) (b : List Stmt) (arms : List Arm) :
    spec_fxA c (.mk k bs b :: arms) = .mk k bs (spec_fx c b) :: spec_fxA c arms := by
  unfold spec_fx spec_fxA; split <;> simp [dropSiteArms]

theorem spec_fxO_some (c : Ctx) (b : List Stmt) : spec_fxO c (some b) = some (spec_fx c b) := by
  unfold spec_fx spec_fxO; split <;> simp [dropSiteOpt]

theorem spec_fxO_none (c : Ctx) : spec_fxO c none = none := by
  unfold spec_fxO; split <;> simp [dropSiteOpt]

theorem spec_fx_id (c : Ctx) (b : List Stmt) (h : dropSitePushes b = b) : spec_fx c b = b := by
  unfold spec_fx; split <;> simp [h]

/-- A statement that is not an `if` or a `match` and does not assign `site·stack` alone is
kept by `dropSitePushes`. -/
theorem spec_drop_stmt (s : Stmt) (hs : "site·stack" ∉ spec_nS s) (hif : ∀ x t e, s ≠ .if_ x t e)
    (hm : ∀ sc ty arms d, s ≠ .match_ sc ty arms d) : dropSitePushes [s] = [s] := by
  simp only [dropSitePushes, List.append_nil]
  cases s with
  | if_ x t e => exact absurd rfl (hif x t e)
  | match_ sc ty arms d => exact absurd rfl (hm sc ty arms d)
  | assign ts =>
    clear hif hm
    rcases ts with _ | ⟨⟨n, e⟩, _ | ⟨t2, ts⟩⟩
    · rfl
    · have hn : n ≠ "site·stack" := fun h => hs (by simp [spec_nS, h])
      unfold dropSiteStmt
      split
      · rename_i h
        simp only [Stmt.assign.injEq, List.cons.injEq, Prod.mk.injEq, and_true] at h
        exact absurd h.1 hn
      all_goals first | rfl | (rename_i h; cases h)
    · unfold dropSiteStmt
      split
      · rename_i h
        simp at h
      all_goals first | rfl | (rename_i h; cases h)
  | _ => rfl

theorem spec_atB_cons (mk : Expr → UM (List Stmt)) (s : Stmt) (rest : List Stmt) (S : UState) :
    (atBases mk (s :: rest)).run S =
      (((atBasesStmt mk s).run S).1 ++ ((atBases mk rest).run ((atBasesStmt mk s).run S).2).1,
       ((atBases mk rest).run ((atBasesStmt mk s).run S).2).2) := by
  simp only [atBases]; rfl

theorem spec_atB_append (mk : Expr → UM (List Stmt)) : ∀ (a b : List Stmt) (S : UState),
    (atBases mk (a ++ b)).run S =
      (((atBases mk a).run S).1 ++ ((atBases mk b).run ((atBases mk a).run S).2).1,
       ((atBases mk b).run ((atBases mk a).run S).2).2)
  | [], b, S => by simp only [List.nil_append]; simp only [atBases]; rfl
  | s :: a, b, S => by
    rw [List.cons_append, spec_atB_cons, spec_atB_append mk a b, spec_atB_cons]
    simp [List.append_assoc]

theorem spec_atS_if (mk : Expr → UM (List Stmt)) (x : Expr) (t e : List Stmt) (S : UState) :
    (atBasesStmt mk (.if_ x t e)).run S =
      ([.if_ x ((atBases mk t).run S).1 ((atBases mk e).run ((atBases mk t).run S).2).1],
       ((atBases mk e).run ((atBases mk t).run S).2).2) := by
  simp only [atBasesStmt]; rfl

theorem spec_atS_match (mk : Expr → UM (List Stmt)) (sc : Expr) (ty : Ty) (arms : List Arm)
    (d : Option (List Stmt)) (S : UState) :
    (atBasesStmt mk (.match_ sc ty arms d)).run S =
      ([.match_ sc ty ((atBasesArms mk arms).run S).1 ((atBasesOpt mk d).run ((atBasesArms mk arms).run S).2).1],
       ((atBasesOpt mk d).run ((atBasesArms mk arms).run S).2).2) := by
  simp only [atBasesStmt]; rfl

theorem spec_atA_cons (mk : Expr → UM (List Stmt)) (k : String) (bs : List (String × String)) (b : List Stmt)
    (arms : List Arm) (S : UState) :
    (atBasesArms mk (.mk k bs b :: arms)).run S =
      (.mk k bs ((atBases mk b).run S).1 :: ((atBasesArms mk arms).run ((atBases mk b).run S).2).1,
       ((atBasesArms mk arms).run ((atBases mk b).run S).2).2) := by
  simp only [atBasesArms]; rfl

theorem spec_atO_some (mk : Expr → UM (List Stmt)) (b : List Stmt) (S : UState) :
    (atBasesOpt mk (some b)).run S = (some ((atBases mk b).run S).1, ((atBases mk b).run S).2) := by
  simp only [atBasesOpt]; rfl

/-- What `unwindFrom` does, as the stage on `markBases`' output needs it. -/
def spec_MkOk (c : Ctx) (mk : Expr → UM (List Stmt)) : Prop :=
  ∀ v S, spec_InvB c S → (∀ x ∈ spec_nE v, c.On x = true) →
    BaseCopy c v ((mk v).run S).1 ∧ dropSitePushes ((mk v).run S).1 = ((mk v).run S).1 ∧
    (∀ x, S.used.contains x = true → ((mk v).run S).2.used.contains x = true) ∧
    spec_NOK c ((mk v).run S).2.used ((mk v).run S).1

/-- Names of the original function: no `·`, taken. -/
def spec_Gr (S S' : UState) : Prop := ∀ x, S.used.contains x = true → S'.used.contains x = true

theorem spec_Gr_trans {S1 S2 S3 : UState} (h1 : spec_Gr S1 S2) (h2 : spec_Gr S2 S3) : spec_Gr S1 S3 :=
  fun x hx => h2 x (h1 x hx)

theorem spec_NOK_On {c : Ctx} {U : Std.HashSet String} (hOn : ∀ x, c.On x = true → '·' ∉ x.toList)
    (hU : ∀ x, c.On x = true → U.contains x = true) {l : List String} (hl : ∀ x ∈ l, c.On x = true) :
    ∀ x ∈ l, (∃ w, spec_SK c w ∧ x = stackOf w) ∨ ('·' ∉ x.toList ∧ U.contains x = true) :=
  fun x hx => Or.inr ⟨hOn x (hl x hx), hU x (hl x hx)⟩

section mark
set_option linter.unusedSectionVars false
variable (c : Ctx) (mk : Expr → UM (List Stmt)) (hmk : spec_MkOk c mk)
  (hOn : ∀ x, c.On x = true → '·' ∉ x.toList)
include hmk hOn

theorem spec_mark_other (s : Stmt) (hs1 : markStmt s = [s]) (hs2 : ∀ S, (atBasesStmt mk s).run S = ([s], S))
    (hif : ∀ x t e, s ≠ .if_ x t e) (hm : ∀ sc ty arms d, s ≠ .match_ sc ty arms d) (hr : ∀ v, s ≠ .return_ v)
    (hn : ∀ x ∈ spec_nS s, c.On x = true) (S : UState) (hI : spec_InvB c S) :
    BaseS c s (spec_fx c ((atBases mk (markStmt s)).run S).1) ∧ spec_Gr S ((atBases mk (markStmt s)).run S).2 ∧
    spec_NOK c ((atBases mk (markStmt s)).run S).2.used (spec_fx c ((atBases mk (markStmt s)).run S).1) := by
  have e : (atBases mk (markStmt s)).run S = ([s], S) := by
    rw [hs1, spec_atB_cons, hs2]; rfl
  rw [e]
  simp only []
  rw [spec_fx_id c _ (spec_drop_stmt s (fun h => hOn _ (hn _ h) (by decide)) hif hm)]
  refine ⟨BaseS.other hr hif hm, fun _ h => h, fun y hy => ?_⟩
  simp only [spec_nB, List.append_nil] at hy
  exact Or.inr ⟨hOn y (hn y hy), hI.1 y (hn y hy)⟩

mutual
theorem spec_markB : ∀ (b : List Stmt), (∀ x ∈ spec_nB b, c.On x = true) → ∀ S, spec_InvB c S →
    BaseB c b (spec_fx c ((atBases mk (markBases b)).run S).1) ∧ spec_Gr S ((atBases mk (markBases b)).run S).2 ∧
    spec_NOK c ((atBases mk (markBases b)).run S).2.used (spec_fx c ((atBases mk (markBases b)).run S).1)
  | [], _, S, _ => by
    have e : (atBases mk (markBases [])).run S = ([], S) := rfl
    rw [e]
    have e2 : spec_fx c [] = [] := by unfold spec_fx; split <;> rfl
    rw [e2]
    exact ⟨BaseB.nil, fun _ h => h, fun x hx => by simp [spec_nB] at hx⟩
  | s :: rest, hn, S, hI => by
    simp only [markBases]
    rw [spec_atB_append, spec_fx_append]
    have hn1 : ∀ x ∈ spec_nS s, c.On x = true := fun x hx => hn x (by simp [spec_nB, hx])
    have hn2 : ∀ x ∈ spec_nB rest, c.On x = true := fun x hx => hn x (by simp [spec_nB, hx])
    obtain ⟨h1, g1, n1⟩ := spec_markS s hn1 S hI
    obtain ⟨h2, g2, n2⟩ := spec_markB rest hn2 _ (spec_InvB_grow hI g1)
    exact ⟨BaseB.cons h1 h2, spec_Gr_trans g1 g2, spec_NOK_append (spec_NOK_grow n1 g2) n2⟩
theorem spec_markS : ∀ (s : Stmt), (∀ x ∈ spec_nS s, c.On x = true) → ∀ S, spec_InvB c S →
    BaseS c s (spec_fx c ((atBases mk (markStmt s)).run S).1) ∧ spec_Gr S ((atBases mk (markStmt s)).run S).2 ∧
    spec_NOK c ((atBases mk (markStmt s)).run S).2.used (spec_fx c ((atBases mk (markStmt s)).run S).1)
  | .return_ v, hn, S, hI => by
    have e : (atBases mk (markStmt (.return_ v))).run S = (((mk v).run S).1 ++ [], ((mk v).run S).2) := by
      simp only [markStmt, atBases, atBasesStmt]; rfl
    rw [e, List.append_nil]
    obtain ⟨h1, h2, h3, h4⟩ := hmk v S hI (fun x hx => hn x (by simpa [spec_nS] using hx))
    rw [spec_fx_id c _ h2]
    exact ⟨BaseS.ret h1, h3, h4⟩
  | .if_ x t e, hn, S, hI => by
    have e1 : markStmt (.if_ x t e) = [.if_ x (markBases t) (markBases e)] := by simp only [markStmt]
    rw [e1, spec_atB_cons, spec_atS_if]
    simp only [atBases]
    rw [show ((pure [] : UM (List Stmt)).run _) = ([], _) from rfl]
    simp only [List.append_nil]
    rw [spec_fx_if]
    have hx : ∀ y ∈ spec_nE x, c.On y = true := fun y hy => hn y (by simp [spec_nS, hy])
    have ht : ∀ y ∈ spec_nB t, c.On y = true := fun y hy => hn y (by simp [spec_nS, hy])
    have he : ∀ y ∈ spec_nB e, c.On y = true := fun y hy => hn y (by simp [spec_nS, hy])
    obtain ⟨h1, g1, n1⟩ := spec_markB t ht S hI
    obtain ⟨h2, g2, n2⟩ := spec_markB e he _ (spec_InvB_grow hI g1)
    refine ⟨BaseS.if_ h1 h2, spec_Gr_trans g1 g2, fun y hy => ?_⟩
    simp only [spec_nB, spec_nS, List.append_nil, List.mem_append] at hy
    rcases hy with (hy | hy) | hy
    · exact Or.inr ⟨hOn y (hx y hy), g2 _ (g1 _ (hI.1 y (hx y hy)))⟩
    · exact spec_NOK_grow n1 g2 y hy
    · exact n2 y hy
  | .match_ sc ty arms d, hn, S, hI => by
    have e1 : markStmt (.match_ sc ty arms d) = [.match_ sc ty (markArms arms) (markOpt d)] := by simp only [markStmt]
    rw [e1, spec_atB_cons, spec_atS_match]
    simp only [atBases]
    rw [show ((pure [] : UM (List Stmt)).run _) = ([], _) from rfl]
    simp only [List.append_nil]
    rw [spec_fx_match]
    have hs : ∀ y ∈ spec_nE sc, c.On y = true := fun y hy => hn y (by cases d <;> simp [spec_nS, hy])
    have ha : ∀ y ∈ spec_nA arms, c.On y = true := fun y hy => hn y (by cases d <;> simp [spec_nS, hy])
    have hd : ∀ b, d = some b → ∀ y ∈ spec_nB b, c.On y = true := fun b hb y hy => hn y (by subst hb; simp [spec_nS, hy])
    obtain ⟨h1, g1, n1⟩ := spec_markA arms ha S hI
    obtain ⟨h2, g2, n2⟩ := spec_markO d hd _ (spec_InvB_grow hI g1)
    refine ⟨BaseS.match_ h1 h2, spec_Gr_trans g1 g2, fun y hy => ?_⟩
    have hy' : y ∈ spec_nE sc ∨ y ∈ spec_nA (spec_fxA c ((atBasesArms mk (markArms arms)).run S).1) ∨
        ∃ b, spec_fxO c ((atBasesOpt mk (markOpt d)).run ((atBasesArms mk (markArms arms)).run S).2).1 = some b ∧
          y ∈ spec_nB b := by
      revert hy
      generalize spec_fxO c _ = o
      cases o <;> simp [spec_nB, spec_nS] <;> intro h <;> rcases h with (h | h) | h <;> simp_all
    rcases hy' with hy | hy | ⟨b, hb, hy⟩
    · exact Or.inr ⟨hOn y (hs y hy), g2 _ (g1 _ (hI.1 y (hs y hy)))⟩
    · exact (n1 y hy).imp id (fun h => ⟨h.1, g2 _ h.2⟩)
    · exact n2 b hb y hy
  | .let_ n t e, hn, S, hI | .var_ n t e, hn, S, hI | .declare n t, hn, S, hI | .assign ts, hn, S, hI
  | .loop b, hn, S, hI | .continue_, hn, S, hI | .unreachable_, hn, S, hI => by
    exact spec_mark_other c mk hmk hOn _ rfl (fun _ => rfl) (by simp) (by simp) (by simp) hn S hI
theorem spec_markA : ∀ (arms : List Arm), (∀ x ∈ spec_nA arms, c.On x = true) → ∀ S, spec_InvB c S →
    BaseArms c arms (spec_fxA c ((atBasesArms mk (markArms arms)).run S).1) ∧
    spec_Gr S ((atBasesArms mk (markArms arms)).run S).2 ∧
    (∀ x ∈ spec_nA (spec_fxA c ((atBasesArms mk (markArms arms)).run S).1),
      (∃ w, spec_SK c w ∧ x = stackOf w) ∨
        ('·' ∉ x.toList ∧ ((atBasesArms mk (markArms arms)).run S).2.used.contains x = true))
  | [], _, S, _ => by
    have e : (atBasesArms mk (markArms [])).run S = ([], S) := rfl
    rw [e]
    have e2 : spec_fxA c [] = [] := by unfold spec_fxA; split <;> rfl
    rw [e2]
    exact ⟨BaseArms.nil, fun _ h => h, fun x hx => by simp [spec_nA] at hx⟩
  | .mk k bs b :: arms, hn, S, hI => by
    simp only [markArms]
    rw [spec_atA_cons, spec_fxA_cons]
    have hbs : ∀ y ∈ bs.map (·.2), c.On y = true := fun y hy => hn y (by simp only [spec_nA, List.mem_append]; exact Or.inl (Or.inl hy))
    have hb : ∀ y ∈ spec_nB b, c.On y = true := fun y hy => hn y (by simp only [spec_nA, List.mem_append]; exact Or.inl (Or.inr hy))
    have ha : ∀ y ∈ spec_nA arms, c.On y = true := fun y hy => hn y (by simp only [spec_nA, List.mem_append]; exact Or.inr hy)
    obtain ⟨h1, g1, n1⟩ := spec_markB b hb S hI
    obtain ⟨h2, g2, n2⟩ := spec_markA arms ha _ (spec_InvB_grow hI g1)
    refine ⟨BaseArms.cons h1 h2, spec_Gr_trans g1 g2, fun y hy => ?_⟩
    simp only [spec_nA, List.mem_append] at hy
    rcases hy with (hy | hy) | hy
    · exact Or.inr ⟨hOn y (hbs y hy), g2 _ (g1 _ (hI.1 y (hbs y hy)))⟩
    · exact spec_NOK_grow n1 g2 y hy
    · exact n2 y hy
theorem spec_markO : ∀ (d : Option (List Stmt)), (∀ b, d = some b → ∀ x ∈ spec_nB b, c.On x = true) →
    ∀ S, spec_InvB c S →
    BaseOpt c d (spec_fxO c ((atBasesOpt mk (markOpt d)).run S).1) ∧
    spec_Gr S ((atBasesOpt mk (markOpt d)).run S).2 ∧
    (∀ b, spec_fxO c ((atBasesOpt mk (markOpt d)).run S).1 = some b →
      spec_NOK c ((atBasesOpt mk (markOpt d)).run S).2.used b)
  | none, _, S, _ => by
    simp only [markOpt, atBasesOpt]
    refine ⟨?_, fun _ h => h, fun b hb => ?_⟩
    · show BaseOpt c none (spec_fxO c none); rw [spec_fxO_none]; exact BaseOpt.none
    · change spec_fxO c none = some b at hb; rw [spec_fxO_none] at hb; cases hb
  | some b, hn, S, hI => by
    simp only [markOpt]
    rw [spec_atO_some]
    simp only [spec_fxO_some]
    obtain ⟨h1, g1, n1⟩ := spec_markB b (hn b rfl) S hI
    exact ⟨BaseOpt.some h1, g1, fun b' hb => by cases hb; exact n1⟩
end

end mark

/-! ## Sites -/

theorem spec_siteExpr (f : Lean.Name) (s : Stmt) (e : Expr) (rebuild : Expr → Stmt)
    (h : siteExpr? f s = some (e, rebuild)) :
    (∀ x ∈ spec_nE e, x ∈ spec_nS s) ∧ (∀ e' x, x ∈ spec_nS (rebuild e') → x ∈ spec_nS s ∨ x ∈ spec_nE e') ∧
    (∀ e' v, rebuild e' = .return_ (.var v) → e' = .var v ∧ rebuild (.var v) = .return_ (.var v)) := by
  cases s with
  | return_ e0 =>
    simp only [siteExpr?] at h; split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨fun x hx => by simpa [spec_nS] using hx, fun e' x hx => Or.inr (by simpa [spec_nS] using hx),
      fun e' v h => ?_⟩
    simp only [Stmt.return_.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  | let_ n t e0 =>
    simp only [siteExpr?] at h; split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨fun x hx => by simp [spec_nS, hx], fun e' x hx => ?_, fun e' v h => by cases h⟩
    simp only [spec_nS, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Or.inl (by simp [spec_nS])
    · exact Or.inr hx
  | var_ n t e0 =>
    simp only [siteExpr?] at h; split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨fun x hx => by simp [spec_nS, hx], fun e' x hx => ?_, fun e' v h => by cases h⟩
    simp only [spec_nS, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Or.inl (by simp [spec_nS])
    · exact Or.inr hx
  | assign ts =>
    rcases ts with _ | ⟨⟨n, e0⟩, _ | ⟨t2, ts⟩⟩
    · simp [siteExpr?] at h
    · simp only [siteExpr?] at h; split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨fun x hx => by simp [spec_nS, spec_nF, hx], fun e' x hx => ?_, fun e' v h => by cases h⟩
      simp only [spec_nS, spec_nF, List.map_cons, List.map_nil, List.append_nil, List.cons_append,
        List.nil_append, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Or.inl (by simp [spec_nS])
      · exact Or.inr hx
    · simp [siteExpr?] at h
  | _ => simp [siteExpr?] at h

theorem spec_nEs_mem {a : Expr} {as : List Expr} (ha : a ∈ as) {x : String} (hx : x ∈ spec_nE a) :
    x ∈ spec_nEs as := by
  induction as with
  | nil => cases ha
  | cons b bs ih =>
    simp only [spec_nEs, List.mem_append]
    rcases List.mem_cons.1 ha with rfl | ha
    · exact Or.inl hx
    · exact Or.inr (ih ha)

theorem spec_rebind_names (ps : List String) (args : List Expr) (x : String) (h : x ∈ spec_nB (rebind ps args)) :
    x ∈ ps ∨ x ∈ spec_nEs args := by
  unfold rebind at h
  split at h
  · simp [spec_nB] at h
  · simp only [spec_nB, spec_nS, List.append_nil, List.mem_append, List.mem_map] at h
    have key : ∀ ts : List (String × Expr), (∀ t ∈ ts, t ∈ ps.zip args) → x ∈ spec_nF ts → x ∈ ps ∨ x ∈ spec_nEs args := by
      intro ts hts hx
      induction ts with
      | nil => simp [spec_nF] at hx
      | cons t ts ih =>
        obtain ⟨n, a⟩ := t
        simp only [spec_nF, List.mem_append] at hx
        rcases hx with hx | hx
        · exact Or.inr (spec_nEs_mem (List.of_mem_zip (hts _ List.mem_cons_self)).2 hx)
        · exact ih (fun t ht => hts t (List.mem_cons_of_mem _ ht)) hx
    rcases h with ⟨⟨n, a⟩, hm, rfl⟩ | h
    · exact Or.inl (List.of_mem_zip (List.mem_filter.1 hm).1).1
    · exact key _ (fun t ht => (List.mem_filter.1 ht).1) h

theorem spec_drop_rebind (ps : List String) (args : List Expr) (hps : ∀ p ∈ ps, '·' ∉ p.toList)
    (hargs : ∀ x ∈ spec_nEs args, '·' ∉ x.toList) :
    dropSitePushes (rebind ps args) = rebind ps args := by
  unfold rebind
  split
  · rfl
  · apply spec_drop_stmt
    · intro h
      have := spec_rebind_names ps args "site·stack" (by unfold rebind; rw [spec_ite_f (by simpa using ‹¬(moved ps args).isEmpty = true›)]; simpa [spec_nB] using h)
      rcases this with h' | h'
      · exact hps _ h' (by decide)
      · exact hargs _ h' (by decide)
    · simp
    · simp

/-- The variables a site saves (`rewriteSite`'s `saved`). -/
def spec_saved (bound : Std.HashSet String) (rv : String) (cont : List Stmt) : List String :=
  ((usesBlock {} cont).toList.filter fun v => bound.contains v && v != rv) |>.mergeSort (· < ·)

/-- The code `rewriteSite` writes for a (non-tail) site, before the site-number drop. -/
def spec_rawSite (depth : String) (ps : List String) (args : List Expr) (saved : List String) (i : Nat) :
    List Stmt :=
  saved.map (fun v => Stmt.assign [(s!"{v}·stack", .prim .stack_push [.var s!"{v}·stack", .var v])]) ++
    [Stmt.assign [("site·stack", .prim .stack_push [.var "site·stack", nat i])]] ++
    [.assign [(depth, .prim .nat_add [.var depth, nat 1])]] ++ rebind ps args ++ [.continue_]

theorem spec_saved_mem (bound : Std.HashSet String) (rv : String) (cont : List Stmt) (x : String) :
    x ∈ spec_saved bound rv cont ↔ x ∈ (usesBlock {} cont).toList ∧ bound.contains x = true ∧ x ≠ rv := by
  simp [spec_saved, List.mem_mergeSort, List.mem_filter]

theorem spec_saved_nodup (bound : Std.HashSet String) (rv : String) (cont : List Stmt) :
    (spec_saved bound rv cont).Nodup := by
  unfold spec_saved
  refine (List.mergeSort_perm _ _).nodup_iff.2 (List.Pairwise.filter _ ?_)
  exact (Std.HashSet.distinct_toList (m := usesBlock {} cont)).imp (fun h heq => by subst heq; simp at h)

theorem spec_atB_id (mk : Expr → UM (List Stmt)) : ∀ (b : List Stmt),
    (∀ s ∈ b, ∀ S, (atBasesStmt mk s).run S = ([s], S)) → ∀ S, (atBases mk b).run S = (b, S)
  | [], _, S => rfl
  | s :: b, h, S => by
    rw [spec_atB_cons, h s List.mem_cons_self, spec_atB_id mk b (fun s' hs' => h s' (List.mem_cons_of_mem _ hs'))]
    rfl

theorem spec_rawSite_at (mk : Expr → UM (List Stmt)) (depth : String) (ps : List String) (args : List Expr)
    (saved : List String) (i : Nat) (S : UState) :
    (atBases mk (spec_rawSite depth ps args saved i)).run S = (spec_rawSite depth ps args saved i, S) := by
  apply spec_atB_id
  intro s hs S
  simp only [spec_rawSite, rebind, List.mem_append, List.mem_map, List.mem_singleton] at hs
  rcases hs with (((⟨v, _, rfl⟩ | rfl) | rfl) | hs) | rfl
  · rfl
  · rfl
  · rfl
  · split at hs
    · cases hs
    · simp only [List.mem_singleton] at hs; subst hs; rfl
  · rfl

theorem spec_drop_pushes : ∀ (saved : List String), (∀ v ∈ saved, v ≠ "site" ∧ '·' ∉ v.toList) →
    dropSitePushes (saved.map fun v =>
      Stmt.assign [(s!"{v}·stack", .prim .stack_push [.var s!"{v}·stack", .var v])]) =
    saved.map fun v => Stmt.assign [(s!"{v}·stack", .prim .stack_push [.var s!"{v}·stack", .var v])]
  | [], _ => rfl
  | v :: saved, h => by
    rw [List.map_cons, ← List.singleton_append, spec_drop_append, spec_drop_pushes saved
      (fun w hw => h w (List.mem_cons_of_mem _ hw))]
    obtain ⟨h1, h2⟩ := h v List.mem_cons_self
    rw [spec_drop_stmt _ ?_ (by simp) (by simp)]
    · intro hm
      simp only [spec_nS, spec_nF, spec_nE, spec_nEs, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with hm | hm | hm
      · exact h1 (spec_stackOf_inj hm.symm)
      · exact h1 (spec_stackOf_inj hm.symm)
      · subst hm; exact h2 (by decide)

/-! ## The rewrite -/

/-- What the code `mid` that `rewrite` writes for `body` becomes, after `atBases` and the
site-number drop: `Rewrites`. -/
def spec_P (c : Ctx) (mk : Expr → UM (List Stmt)) (bound : List String) (body mid : List Stmt) : Prop :=
  ∀ S, spec_InvB c S → Rewrites c bound body (spec_fx c ((atBases mk mid).run S).1) ∧ spec_Gr S ((atBases mk mid).run S).2 ∧
    spec_NOK c ((atBases mk mid).run S).2.used (spec_fx c ((atBases mk mid).run S).1)

def spec_PA (c : Ctx) (mk : Expr → UM (List Stmt)) (bound : List String) (arms mid : List Arm) : Prop :=
  ∀ S, spec_InvB c S → RewritesArms c bound arms (spec_fxA c ((atBasesArms mk mid).run S).1) ∧
    spec_Gr S ((atBasesArms mk mid).run S).2 ∧
    ∀ x ∈ spec_nA (spec_fxA c ((atBasesArms mk mid).run S).1),
      (∃ w, spec_SK c w ∧ x = stackOf w) ∨ ('·' ∉ x.toList ∧ ((atBasesArms mk mid).run S).2.used.contains x = true)

def spec_PO (c : Ctx) (mk : Expr → UM (List Stmt)) (bound : List String) (d mid : Option (List Stmt)) : Prop :=
  ∀ S, spec_InvB c S → RewritesOpt c bound d (spec_fxO c ((atBasesOpt mk mid).run S).1) ∧
    spec_Gr S ((atBasesOpt mk mid).run S).2 ∧
    ∀ b, spec_fxO c ((atBasesOpt mk mid).run S).1 = some b → spec_NOK c ((atBasesOpt mk mid).run S).2.used b

/-- The state during the rewrite: the names of the function and the depth are taken, and
each site found so far is as `Rewrites` and the statement need. -/
def spec_AInv (c : Ctx) (S : UState) : Prop :=
  (∀ n, c.On n = true → S.used.contains n = true) ∧ S.used.contains c.depth = true ∧
    ∀ st ∈ S.sites.toList, spec_SiteOk c st ∧ S.used.contains st.rv = true ∧ c.On st.rv = false ∧
      st.rv ≠ c.depth

/-- The postcondition of the rewrite of a block. -/
def spec_Post (c : Ctx) (mk : Expr → UM (List Stmt)) (boundL : List String) (body : List Stmt)
    (S : UState) (R : List Stmt × UState) : Prop :=
  spec_AInv c R.2 ∧ S.sites.toList <+: R.2.sites.toList ∧
    (R.2.ok = true → S.ok = true ∧ (R.2.sites.toList <+: c.sites → spec_MkOk c mk → spec_P c mk boundL body R.1))

theorem spec_AInv_ins {c : Ctx} {S : UState} (hA : spec_AInv c S) (rv : String) (b : Bool) :
    spec_AInv c { sites := S.sites, used := S.used.insert rv, ok := b } :=
  ⟨fun n hn' => (spec_ins _ _ _).2 (Or.inr (hA.1 n hn')), (spec_ins _ _ _).2 (Or.inr hA.2.1),
    fun st' hst' => by
      obtain ⟨h1, h2, h3, h4⟩ := hA.2.2 st' hst'
      exact ⟨h1, (spec_ins _ _ _).2 (Or.inr h2), h3, h4⟩⟩

theorem spec_drop_sitepush (x : Expr) : dropSitePushes [Stmt.assign [("site·stack", x)]] = [] := by
  simp only [dropSitePushes, List.append_nil]
  unfold dropSiteStmt
  split
  · rfl
  all_goals first | (rename_i h; cases h) | (exfalso; rename_i h1 _ _; exact h1 x rfl)

theorem spec_pushes_names : ∀ (saved : List String) (x : String),
    x ∈ spec_nB (saved.map fun v =>
      Stmt.assign [(s!"{v}·stack", .prim .stack_push [.var s!"{v}·stack", .var v])]) →
    ∃ v ∈ saved, x = stackOf v ∨ x = v
  | [], x, h => by simp [spec_nB] at h
  | v :: saved, x, h => by
    simp only [List.map_cons, spec_nB, List.mem_append] at h
    rcases h with h | h
    · simp only [spec_nS, spec_nF, spec_nE, spec_nEs, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h
      · exact ⟨v, List.mem_cons_self, Or.inl h⟩
      · exact ⟨v, List.mem_cons_self, Or.inl h⟩
      · exact ⟨v, List.mem_cons_self, Or.inr h⟩
    · obtain ⟨w, hw, h⟩ := spec_pushes_names saved x h
      exact ⟨w, List.mem_cons_of_mem _ hw, h⟩

theorem spec_prefix_get {l L : List Site} {x : Site} (h : (l ++ [x]) <+: L) : L[l.length]? = some x := by
  obtain ⟨t, rfl⟩ := h
  simp

def spec_PostA (c : Ctx) (mk : Expr → UM (List Stmt)) (boundL : List String) (arms : List Arm)
    (S : UState) (R : List Arm × UState) : Prop :=
  spec_AInv c R.2 ∧ S.sites.toList <+: R.2.sites.toList ∧
    (R.2.ok = true → S.ok = true ∧ (R.2.sites.toList <+: c.sites → spec_MkOk c mk → spec_PA c mk boundL arms R.1))

def spec_PostO (c : Ctx) (mk : Expr → UM (List Stmt)) (boundL : List String) (d : Option (List Stmt))
    (S : UState) (R : Option (List Stmt) × UState) : Prop :=
  spec_AInv c R.2 ∧ S.sites.toList <+: R.2.sites.toList ∧
    (R.2.ok = true → S.ok = true ∧ (R.2.sites.toList <+: c.sites → spec_MkOk c mk → spec_PO c mk boundL d R.1))

theorem spec_P_nil (c : Ctx) (mk : Expr → UM (List Stmt)) (bound : List String) : spec_P c mk bound [] [] := by
  intro S hI
  have e : (atBases mk []).run S = ([], S) := rfl
  rw [e]
  have e2 : spec_fx c [] = [] := by unfold spec_fx; split <;> rfl
  rw [e2]
  exact ⟨Rewrites.nil, fun _ h => h, fun x hx => by simp [spec_nB] at hx⟩

theorem spec_P_if (c : Ctx) (mk : Expr → UM (List Stmt)) (hOn : ∀ x, c.On x = true → '·' ∉ x.toList)
    (bound : List String) (x : Expr) (t e rest t' e' rest' : List Stmt)
    (hx0 : selfCallsExpr c.fd.name x = some 0) (hx : ∀ y ∈ spec_nE x, c.On y = true)
    (ht : spec_P c mk bound t t') (he : spec_P c mk bound e e') (hr : spec_P c mk bound rest rest') :
    spec_P c mk bound (.if_ x t e :: rest) ([.if_ x t' e'] ++ rest') := by
  intro S hI
  rw [List.singleton_append, spec_atB_cons, spec_atS_if, ← List.singleton_append, spec_fx_append, spec_fx_if]
  simp only []
  obtain ⟨h1, g1, n1⟩ := ht S hI
  obtain ⟨h2, g2, n2⟩ := he _ (spec_InvB_grow hI g1)
  obtain ⟨h3, g3, n3⟩ := hr _ (spec_InvB_grow (spec_InvB_grow hI g1) g2)
  refine ⟨Rewrites.if_ hx0 h1 h2 h3, spec_Gr_trans g1 (spec_Gr_trans g2 g3), fun y hy => ?_⟩
  rw [spec_nB_append, List.mem_append] at hy
  rcases hy with hy | hy
  · simp only [spec_nB, spec_nS, List.append_nil, List.mem_append] at hy
    rcases hy with (hy | hy) | hy
    · exact Or.inr ⟨hOn y (hx y hy), g3 _ (g2 _ (g1 _ (hI.1 y (hx y hy))))⟩
    · exact spec_NOK_grow n1 (spec_Gr_trans g2 g3) y hy
    · exact spec_NOK_grow n2 g3 y hy
  · exact n3 y hy

theorem spec_P_match (c : Ctx) (mk : Expr → UM (List Stmt)) (hOn : ∀ x, c.On x = true → '·' ∉ x.toList)
    (bound : List String) (sc : Expr) (ty : Ty) (arms arms' : List Arm) (d d' : Option (List Stmt))
    (rest rest' : List Stmt)
    (hx0 : selfCallsExpr c.fd.name sc = some 0) (hx : ∀ y ∈ spec_nE sc, c.On y = true)
    (ha : spec_PA c mk bound arms arms') (hd : spec_PO c mk bound d d') (hr : spec_P c mk bound rest rest') :
    spec_P c mk bound (.match_ sc ty arms d :: rest) ([.match_ sc ty arms' d'] ++ rest') := by
  intro S hI
  rw [List.singleton_append, spec_atB_cons, spec_atS_match, ← List.singleton_append, spec_fx_append,
    spec_fx_match]
  simp only []
  obtain ⟨h1, g1, n1⟩ := ha S hI
  obtain ⟨h2, g2, n2⟩ := hd _ (spec_InvB_grow hI g1)
  obtain ⟨h3, g3, n3⟩ := hr _ (spec_InvB_grow (spec_InvB_grow hI g1) g2)
  refine ⟨Rewrites.match_ hx0 h1 h2 h3, spec_Gr_trans g1 (spec_Gr_trans g2 g3), fun y hy => ?_⟩
  rw [spec_nB_append, List.mem_append] at hy
  rcases hy with hy | hy
  · have hy' : y ∈ spec_nE sc ∨ y ∈ spec_nA (spec_fxA c ((atBasesArms mk arms').run S).1) ∨
        ∃ b, spec_fxO c ((atBasesOpt mk d').run ((atBasesArms mk arms').run S).2).1 = some b ∧
          y ∈ spec_nB b := by
      revert hy
      generalize spec_fxO c _ = o
      cases o <;> simp [spec_nB, spec_nS] <;> intro h <;> rcases h with (h | h) | h <;> simp_all
    rcases hy' with hy | hy | ⟨b, hb, hy⟩
    · exact Or.inr ⟨hOn y (hx y hy), g3 _ (g2 _ (g1 _ (hI.1 y (hx y hy))))⟩
    · exact (n1 y hy).imp id (fun h => ⟨h.1, g3 _ (g2 _ h.2)⟩)
    · exact spec_NOK_grow (n2 b hb) g3 y hy
  · exact n3 y hy

theorem spec_PA_nil (c : Ctx) (mk : Expr → UM (List Stmt)) (bound : List String) : spec_PA c mk bound [] [] := by
  intro S hI
  have e : (atBasesArms mk []).run S = ([], S) := rfl
  rw [e]
  have e2 : spec_fxA c [] = [] := by unfold spec_fxA; split <;> rfl
  rw [e2]
  exact ⟨RewritesArms.nil, fun _ h => h, fun x hx => by simp [spec_nA] at hx⟩

theorem spec_PA_cons (c : Ctx) (mk : Expr → UM (List Stmt)) (hOn : ∀ x, c.On x = true → '·' ∉ x.toList)
    (bound : List String) (k : String) (bs : List (String × String)) (b b' : List Stmt) (arms arms' : List Arm)
    (hbs : ∀ y ∈ bs.map (·.2), c.On y = true)
    (hb : spec_P c mk (bs.map (·.2) ++ bound) b b') (ha : spec_PA c mk bound arms arms') :
    spec_PA c mk bound (.mk k bs b :: arms) (.mk k bs b' :: arms') := by
  intro S hI
  rw [spec_atA_cons, spec_fxA_cons]
  obtain ⟨h1, g1, n1⟩ := hb S hI
  obtain ⟨h2, g2, n2⟩ := ha _ (spec_InvB_grow hI g1)
  refine ⟨RewritesArms.cons h1 h2, spec_Gr_trans g1 g2, fun y hy => ?_⟩
  simp only [spec_nA, List.mem_append] at hy
  rcases hy with (hy | hy) | hy
  · exact Or.inr ⟨hOn y (hbs y hy), g2 _ (g1 _ (hI.1 y (hbs y hy)))⟩
  · exact spec_NOK_grow n1 g2 y hy
  · exact n2 y hy

theorem spec_PO_none (c : Ctx) (mk : Expr → UM (List Stmt)) (bound : List String) :
    spec_PO c mk bound none none := by
  intro S hI
  have e : (atBasesOpt mk none).run S = (none, S) := rfl
  rw [e, spec_fxO_none]
  exact ⟨RewritesOpt.none, fun _ h => h, fun b hb => by cases hb⟩

theorem spec_PO_some (c : Ctx) (mk : Expr → UM (List Stmt)) (bound : List String) (b b' : List Stmt)
    (hb : spec_P c mk bound b b') : spec_PO c mk bound (some b) (some b') := by
  intro S hI
  rw [spec_atO_some, spec_fxO_some]
  obtain ⟨h1, g1, n1⟩ := hb S hI
  exact ⟨RewritesOpt.some h1, g1, fun b'' hb'' => by cases hb''; exact n1⟩

theorem spec_P_plain (c : Ctx) (mk : Expr → UM (List Stmt)) (hmk : spec_MkOk c mk)
    (hOn : ∀ x, c.On x = true → '·' ∉ x.toList) (bound : List String) (s : Stmt) (rest rest' : List Stmt)
    (hs0 : selfCallsStmt c.fd.name s = some 0) (hs : ∀ y ∈ spec_nS s, c.On y = true)
    (hr : spec_P c mk (bindsOf s ++ bound) rest rest') :
    spec_P c mk bound (s :: rest) (markBases [s] ++ rest') := by
  intro S hI
  rw [spec_atB_append, spec_fx_append]
  obtain ⟨h1, g1, n1⟩ := spec_markB c mk hmk hOn [s] (fun y hy => hs y (by simpa [spec_nB] using hy)) S hI
  obtain ⟨h2, g2, n2⟩ := hr _ (spec_InvB_grow hI g1)
  generalize spec_fx c ((atBases mk (markBases [s])).run S).1 = A at h1 n1
  cases h1 with
  | cons hS hB =>
    cases hB
    refine ⟨?_, spec_Gr_trans g1 g2, spec_NOK_append (spec_NOK_grow n1 g2) n2⟩
    rw [List.append_nil]
    exact Rewrites.plain hs0 hS h2

theorem spec_bnd_iff (s : Stmt) (bound : Std.HashSet String) (boundL : List String)
    (hb : ∀ x, bound.contains x = true ↔ x ∈ boundL) (x : String) :
    (match s with
      | Stmt.let_ n _ _ => bound.insert n
      | Stmt.var_ n _ _ => bound.insert n
      | Stmt.declare n _ => bound.insert n
      | _ => bound).contains x = true ↔ x ∈ bindsOf s ++ boundL := by
  cases s <;> simp [bindsOf, hb] <;> exact or_congr_left ⟨Eq.symm, Eq.symm⟩

theorem spec_foldl_ins : ∀ (bs : List (String × String)) (bound : Std.HashSet String) (x : String),
    (bs.foldl (fun a (_, l) => a.insert l) bound).contains x = true ↔ bound.contains x = true ∨ x ∈ bs.map (·.2)
  | [], bound, x => by simp
  | (f, l) :: bs, bound, x => by
    simp only [List.foldl_cons, List.map_cons, List.mem_cons]
    rw [spec_foldl_ins bs _ x, spec_ins]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h

section rw
set_option linter.unusedSectionVars false
variable (c : Ctx) (mk : Expr → UM (List Stmt))
  (hOn : ∀ x, c.On x = true → '·' ∉ x.toList) (hdep : '·' ∉ c.depth.toList)
  (hpar : ∀ p ∈ c.fd.params.map (·.1), c.On p = true)
  (hsite : ∀ st ∈ c.sites, "site" ∉ st.saved)
include hOn hdep hpar hsite

theorem spec_site_push (s : Stmt) (rest : List Stmt) (e : Expr) (rebuild : Expr → Stmt)
    (hse : siteExpr? c.fd.name s = some (e, rebuild)) (bound : Std.HashSet String) (boundL : List String)
    (hb : ∀ x, bound.contains x = true ↔ x ∈ boundL) (hbOn : ∀ x ∈ boundL, c.On x = true)
    (hn : ∀ x ∈ spec_nB (s :: rest), c.On x = true) (S : UState) (hA : spec_AInv c S)
    (rv : String) (hrvd : '·' ∉ rv.toList) (hfree : S.used.contains rv = false) (e' : Expr) (args : List Expr)
    (hh : holeSelf c.fd.name rv e = (e', some args))
    (hchk : (ends (rebuild e' :: rest) && selfCallsBlock c.fd.name (rebuild e' :: rest) == some 0) = true) :
    spec_Post c mk boundL (s :: rest) S
      (spec_rawSite c.depth (c.fd.params.map (·.1)) args (spec_saved bound rv (rebuild e' :: rest)) S.sites.size,
       { sites := S.sites.push { saved := spec_saved bound rv (rebuild e' :: rest), cont := rebuild e' :: rest, rv := rv },
         used := S.used.insert rv, ok := S.ok }) := by
  obtain ⟨hs1, hs2, _⟩ := spec_siteExpr _ _ _ _ hse
  obtain ⟨hh1, hh2⟩ := spec_hole_E c.fd.name rv e e' (some args) hh
  have hnS : ∀ x ∈ spec_nS s, c.On x = true := fun x hx => hn x (by simp [spec_nB, hx])
  have hnR : ∀ x ∈ spec_nB rest, c.On x = true := fun x hx => hn x (by simp [spec_nB, hx])
  have hcontN : ∀ x ∈ spec_nB (rebuild e' :: rest), c.On x = true ∨ x = rv := by
    intro x hx
    simp only [spec_nB, List.mem_append] at hx
    rcases hx with hx | hx
    · rcases hs2 e' x hx with hx | hx
      · exact Or.inl (hnS x hx)
      · rcases hh1 x hx with hx | rfl
        · exact Or.inl (hnS x (hs1 x hx))
        · exact Or.inr rfl
    · exact Or.inl (hnR x hx)
  have hsavedOn : ∀ x ∈ spec_saved bound rv (rebuild e' :: rest), c.On x = true := fun x hx =>
    hbOn x ((hb x).1 ((spec_saved_mem _ _ _ x).1 hx).2.1)
  have hrvOn : c.On rv = false := by
    cases h : c.On rv
    · rfl
    · rw [hA.1 rv h] at hfree; exact absurd hfree (by simp)
  have hrvdep : rv ≠ c.depth := fun h => by rw [h, hA.2.1] at hfree; exact absurd hfree (by simp)
  have hargs : ∀ x ∈ spec_nEs args, c.On x = true := fun x hx => hnS x (hs1 x (hh2 args rfl x hx))
  refine ⟨⟨fun n hn' => (spec_ins _ _ _).2 (Or.inr (hA.1 n hn')), (spec_ins _ _ _).2 (Or.inr hA.2.1),
    fun st' hst' => ?_⟩, ?_, fun hok => ⟨hok, fun hpre _ S' hI => ?_⟩⟩
  · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hst'
    rcases hst' with hst' | rfl
    · obtain ⟨h1, h2, h3, h4⟩ := hA.2.2 st' hst'
      exact ⟨h1, (spec_ins _ _ _).2 (Or.inr h2), h3, h4⟩
    · exact ⟨⟨hrvd, hsavedOn, hcontN⟩, (spec_ins _ _ _).2 (Or.inl rfl), hrvOn, hrvdep⟩
  · simp [Array.toList_push]
  · simp only [Array.toList_push] at hpre
    have hidx := spec_prefix_get hpre
    rw [Array.length_toList] at hidx
    have hstc := List.mem_of_getElem? hidx
    rw [spec_rawSite_at]
    simp only []
    have hfx : spec_fx c (spec_rawSite c.depth (c.fd.params.map (·.1)) args
        (spec_saved bound rv (rebuild e' :: rest)) S.sites.size) =
        siteCode c S.sites.size { saved := spec_saved bound rv (rebuild e' :: rest), cont := rebuild e' :: rest, rv := rv }
          args := by
      unfold spec_fx siteCode spec_rawSite
      split
      · rename_i hsg
        simp only [List.append_nil]
        rw [spec_drop_append, spec_drop_append, spec_drop_append, spec_drop_append,
          spec_drop_pushes _ (fun v hv => ⟨fun h => hsite _ hstc (h ▸ hv), hOn v (hsavedOn v hv)⟩),
          spec_drop_rebind _ _ (fun p hp => hOn p (hpar p hp)) (fun x hx => hOn x (hargs x hx)),
          spec_drop_stmt (.assign [(c.depth, _)]) (fun h => by
            simp only [spec_nS, spec_nF, spec_nE, spec_nEs, List.map_cons, List.map_nil, nat, List.cons_append,
              List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with h | h <;> exact hdep (h ▸ by decide)) (by simp) (by simp),
          spec_drop_sitepush, spec_drop_stmt .continue_ (by simp [spec_nS]) (by simp) (by simp)]
        simp only [List.append_nil]
        rfl
      · rename_i hsg
        simp only []
        rfl
    rw [hfx]
    refine ⟨Rewrites.site hse hh hidx rfl (fun x hx hxb hxr => ?_) (fun x hx => (hb x).1 ((spec_saved_mem _ _ _ x).1 hx).2.1)
      (spec_saved_nodup _ _ _) ?_ ?_, fun _ h => h, fun x hx => ?_⟩
    · rw [spec_saved_mem]
      refine ⟨Std.HashSet.mem_toList.2 (Std.HashSet.mem_iff_contains.2 (spec_uses_B _ _ x (Or.inr hx))),
        (hb x).2 hxb, hxr⟩
    · simp only [Bool.and_eq_true] at hchk; exact hchk.1
    · simp only [Bool.and_eq_true, beq_iff_eq] at hchk; exact hchk.2
    · unfold siteCode at hx
      rw [spec_nB_append, spec_nB_append, spec_nB_append, spec_nB_append] at hx
      simp only [List.mem_append] at hx
      rcases hx with (((hx | hx) | hx) | hx) | hx
      · obtain ⟨v, hv, rfl | rfl⟩ := spec_pushes_names _ x hx
        · exact Or.inl ⟨v, ⟨hOn v (hsavedOn v hv), Or.inl ⟨_, hstc, hv⟩⟩, rfl⟩
        · exact Or.inr ⟨hOn x (hsavedOn x hv), hI.1 x (hsavedOn x hv)⟩
      · split at hx
        · simp [spec_nB] at hx
        · simp only [spec_nB, spec_nS, spec_nF, spec_nE, spec_nEs, List.map_cons, List.map_nil, nat,
            List.cons_append, List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
          rename_i hsg
          rcases hx with rfl | rfl <;> exact Or.inl ⟨"site", ⟨by decide, Or.inr ⟨rfl, by simpa using hsg⟩⟩, rfl⟩
      · simp only [spec_nB, spec_nS, spec_nF, spec_nE, spec_nEs, List.map_cons, List.map_nil, nat,
          List.cons_append, List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> exact Or.inr ⟨hdep, hI.2.1⟩
      · rcases spec_rebind_names _ _ x hx with hx | hx
        · exact Or.inr ⟨hOn x (hpar x hx), hI.1 x (hpar x hx)⟩
        · exact Or.inr ⟨hOn x (hargs x hx), hI.1 x (hargs x hx)⟩
      · simp [spec_nB, spec_nS] at hx

theorem spec_site_tail (s : Stmt) (rest : List Stmt) (e : Expr) (rebuild : Expr → Stmt)
    (hse : siteExpr? c.fd.name s = some (e, rebuild)) (boundL : List String)
    (hn : ∀ x ∈ spec_nB (s :: rest), c.On x = true) (S : UState) (hA : spec_AInv c S)
    (rv : String) (e' : Expr) (args : List Expr)
    (hh : holeSelf c.fd.name rv e = (e', some args))
    (htail : rebuild e' :: rest = [.return_ (.var rv)]) :
    spec_Post c mk boundL (s :: rest) S
      (rebind (c.fd.params.map (·.1)) args ++ [.continue_],
       { sites := S.sites, used := S.used.insert rv, ok := S.ok }) := by
  obtain ⟨hs1, _, hs3⟩ := spec_siteExpr _ _ _ _ hse
  obtain ⟨_, hh2⟩ := spec_hole_E c.fd.name rv e e' (some args) hh
  have hnS : ∀ x ∈ spec_nS s, c.On x = true := fun x hx => hn x (by simp [spec_nB, hx])
  have hargs : ∀ x ∈ spec_nEs args, c.On x = true := fun x hx => hnS x (hs1 x (hh2 args rfl x hx))
  simp only [List.cons.injEq] at htail
  obtain ⟨hreb, rfl⟩ := htail
  obtain ⟨rfl, hreb'⟩ := hs3 e' rv hreb
  refine ⟨spec_AInv_ins hA rv S.ok, List.prefix_refl _, fun hok => ⟨hok, fun _ _ S' hI => ?_⟩⟩
  · have hat : (atBases mk (rebind (c.fd.params.map (·.1)) args ++ [.continue_])).run S' =
        (rebind (c.fd.params.map (·.1)) args ++ [.continue_], S') := by
      apply spec_atB_id
      intro st hst S''
      simp only [rebind, List.mem_append, List.mem_singleton] at hst
      rcases hst with hst | rfl
      · split at hst
        · cases hst
        · simp only [List.mem_singleton] at hst; subst hst; rfl
      · rfl
    rw [hat]
    simp only []
    rw [spec_fx_id c _ (by rw [spec_drop_append, spec_drop_rebind _ _ (fun p hp => hOn p (hpar p hp))
      (fun x hx => hOn x (hargs x hx))]; rfl)]
    refine ⟨Rewrites.tail hse hh hreb', fun _ h => h, fun x hx => ?_⟩
    rw [spec_nB_append, List.mem_append] at hx
    rcases hx with hx | hx
    · rcases spec_rebind_names _ _ x hx with hx | hx
      · exact Or.inr ⟨hOn x (hpar x hx), hI.1 x (hpar x hx)⟩
      · exact Or.inr ⟨hOn x (hargs x hx), hI.1 x (hargs x hx)⟩
    · simp [spec_nB, spec_nS] at hx

theorem spec_site (s : Stmt) (rest : List Stmt) (e : Expr) (rebuild : Expr → Stmt)
    (hse : siteExpr? c.fd.name s = some (e, rebuild)) (bound : Std.HashSet String) (boundL : List String)
    (hb : ∀ x, bound.contains x = true ↔ x ∈ boundL) (hbOn : ∀ x ∈ boundL, c.On x = true)
    (hn : ∀ x ∈ spec_nB (s :: rest), c.On x = true) (S : UState) (hA : spec_AInv c S) :
    spec_Post c mk boundL (s :: rest) S
      ((rewriteSite c.fd.name (c.fd.params.map (·.1)) c.depth bound rest e rebuild).run S) := by
  obtain ⟨k, hfr, hfree⟩ := spec_fresh "r" S
  have hrvd := spec_nodot_cand (base := "r") (by decide) k
  generalize candName "r" k = rv at hfr hfree hrvd
  rcases hh : holeSelf c.fd.name rv e with ⟨e', args?⟩
  simp only [rewriteSite, spec_run_bind, hfr, hh]
  cases args? with
  | none => exact ⟨spec_AInv_ins hA rv false, List.prefix_refl _, fun hok => by simp at hok⟩
  | some args =>
    simp only []
    by_cases hchk : (ends (rebuild e' :: rest) && selfCallsBlock c.fd.name (rebuild e' :: rest) == some 0) = true
    · rw [spec_ite_t hchk]
      by_cases htail : rebuild e' :: rest = [.return_ (.var rv)]
      · have := spec_site_tail c mk hOn hdep hpar hsite s rest e rebuild hse boundL hn S hA rv e' args hh htail
        rw [htail]
        simp only [beq_self_eq_true, ite_true]
        exact this
      · have key := spec_site_push c mk hOn hdep hpar hsite s rest e rebuild hse bound boundL hb hbOn hn S hA
          rv hrvd hfree e' args hh hchk
        split
        · rename_i r heq
          split
          · rename_i hr
            simp only [beq_iff_eq] at hr
            subst hr
            exact absurd heq htail
          · exact key
        · exact key
    · rw [spec_ite_f (by simpa using hchk)]
      exact ⟨spec_AInv_ins hA rv false, List.prefix_refl _, fun hok => by simp at hok⟩

theorem spec_plain_post (s : Stmt) (rest : List Stmt) (bnd : Std.HashSet String) (boundL : List String)
    (S : UState) (hsc : selfCallsStmt c.fd.name s = some 0) (hnS : ∀ x ∈ spec_nS s, c.On x = true)
    (IH : spec_Post c mk (bindsOf s ++ boundL) rest S
      ((rewrite c.fd.name (c.fd.params.map (·.1)) c.depth bnd rest).run S)) :
    spec_Post c mk boundL (s :: rest) S
      ((do let r ← rewrite c.fd.name (c.fd.params.map (·.1)) c.depth bnd rest
           pure (markBases [s] ++ r) : UM (List Stmt)).run S) :=
  ⟨IH.1, IH.2.1, fun hok => ⟨(IH.2.2 hok).1, fun hpre hmk =>
    spec_P_plain c mk hmk hOn boundL s rest _ hsc hnS ((IH.2.2 hok).2 hpre hmk)⟩⟩

theorem spec_fail_post (body : List Stmt) (boundL : List String)
    (S : UState) (hA : spec_AInv c S) :
    spec_Post c mk boundL body S
      ((do modify fun x : UState => { sites := x.sites, used := x.used, ok := false }; pure [] : UM (List Stmt)).run S) :=
  ⟨hA, List.prefix_refl _, fun hok => by simp at hok⟩

mutual
theorem spec_rewritesB : ∀ (body : List Stmt) (bound : Std.HashSet String) (boundL : List String) (S : UState),
    spec_AInv c S → (∀ x, bound.contains x = true ↔ x ∈ boundL) → (∀ x ∈ boundL, c.On x = true) →
    (∀ x ∈ spec_nB body, c.On x = true) →
    spec_Post c mk boundL body S ((rewrite c.fd.name (c.fd.params.map (·.1)) c.depth bound body).run S)
  | [], bound, boundL, S, hA, _, _, _ => by
    rw [rewrite.eq_def]
    exact ⟨hA, List.prefix_refl _, fun hok => ⟨hok, fun _ _ => spec_P_nil c mk boundL⟩⟩
  | s :: rest, bound, boundL, S, hA, hb, hbOn, hn => by
    have hnS : ∀ x ∈ spec_nS s, c.On x = true := fun x hx => hn x (by simp [spec_nB, hx])
    have hnR : ∀ x ∈ spec_nB rest, c.On x = true := fun x hx => hn x (by simp [spec_nB, hx])
    rw [rewrite.eq_def]
    simp only []
    cases hse : siteExpr? c.fd.name s with
    | some p =>
      obtain ⟨e, rebuild⟩ := p
      simp only []
      exact spec_site c mk hOn hdep hpar hsite s rest e rebuild hse bound boundL hb hbOn hn S hA
    | none =>
      simp only []
      by_cases hsc : selfCallsStmt c.fd.name s = some 0
      · rw [spec_ite_f (by simp [hsc])]
        refine spec_plain_post c mk hOn hdep hpar hsite s rest _ boundL S hsc hnS
          (spec_rewritesB rest _ (bindsOf s ++ boundL) S hA (spec_bnd_iff s bound boundL hb) ?_ hnR)
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact hnS x (by cases s <;> simp_all [bindsOf, spec_nS])
        · exact hbOn x hx
      · rw [spec_ite_t (by simpa using hsc)]
        cases s with
        | if_ x t e =>
          simp only []
          by_cases hx0 : selfCallsExpr c.fd.name x = some 0
          · rw [spec_ite_f (by simp [hx0])]
            have hnx : ∀ y ∈ spec_nE x, c.On y = true := fun y hy => hnS y (by simp [spec_nS, hy])
            have hnt : ∀ y ∈ spec_nB t, c.On y = true := fun y hy => hnS y (by simp [spec_nS, hy])
            have hne : ∀ y ∈ spec_nB e, c.On y = true := fun y hy => hnS y (by simp [spec_nS, hy])
            have IHt := spec_rewritesB t bound boundL S hA hb hbOn hnt
            have IHe := spec_rewritesB e bound boundL _ IHt.1 hb hbOn hne
            have IHr := spec_rewritesB rest bound boundL _ IHe.1 hb hbOn hnR
            exact ⟨IHr.1, (IHt.2.1.trans IHe.2.1).trans IHr.2.1, fun hok => by
              obtain ⟨ok2, Pr⟩ := IHr.2.2 hok
              obtain ⟨ok1, Pe⟩ := IHe.2.2 ok2
              obtain ⟨ok0, Pt⟩ := IHt.2.2 ok1
              exact ⟨ok0, fun hpre hmk => spec_P_if c mk hOn boundL x t e rest _ _ _ hx0 hnx
                (Pt ((IHe.2.1.trans IHr.2.1).trans hpre) hmk) (Pe (IHr.2.1.trans hpre) hmk) (Pr hpre hmk)⟩⟩
          · rw [spec_ite_t (by simpa using hx0)]
            exact spec_fail_post c mk hOn hdep hpar hsite _ boundL S hA
        | match_ sc ty arms d =>
          simp only []
          by_cases hx0 : selfCallsExpr c.fd.name sc = some 0
          · rw [spec_ite_f (by simp [hx0])]
            have hnx : ∀ y ∈ spec_nE sc, c.On y = true := fun y hy => hnS y (by cases d <;> simp [spec_nS, hy])
            have hna : ∀ y ∈ spec_nA arms, c.On y = true := fun y hy => hnS y (by cases d <;> simp [spec_nS, hy])
            have hnd : ∀ b, d = some b → ∀ y ∈ spec_nB b, c.On y = true := fun b hb' y hy =>
              hnS y (by subst hb'; simp [spec_nS, hy])
            have IHa := spec_rewritesA arms bound boundL S hA hb hbOn hna
            have IHd := spec_rewritesO d bound boundL _ IHa.1 hb hbOn hnd
            have IHr := spec_rewritesB rest bound boundL _ IHd.1 hb hbOn hnR
            exact ⟨IHr.1, (IHa.2.1.trans IHd.2.1).trans IHr.2.1, fun hok => by
              obtain ⟨ok2, Pr⟩ := IHr.2.2 hok
              obtain ⟨ok1, Pd⟩ := IHd.2.2 ok2
              obtain ⟨ok0, Pa⟩ := IHa.2.2 ok1
              exact ⟨ok0, fun hpre hmk => spec_P_match c mk hOn boundL sc ty arms _ d _ rest _ hx0 hnx
                (Pa ((IHd.2.1.trans IHr.2.1).trans hpre) hmk) (Pd (IHr.2.1.trans hpre) hmk) (Pr hpre hmk)⟩⟩
          · rw [spec_ite_t (by simpa using hx0)]
            exact spec_fail_post c mk hOn hdep hpar hsite _ boundL S hA
        | _ => simp only []; exact spec_fail_post c mk hOn hdep hpar hsite _ boundL S hA
theorem spec_rewritesA : ∀ (arms : List Arm) (bound : Std.HashSet String) (boundL : List String) (S : UState),
    spec_AInv c S → (∀ x, bound.contains x = true ↔ x ∈ boundL) → (∀ x ∈ boundL, c.On x = true) →
    (∀ x ∈ spec_nA arms, c.On x = true) →
    spec_PostA c mk boundL arms S ((rewriteArms c.fd.name (c.fd.params.map (·.1)) c.depth bound arms).run S)
  | [], bound, boundL, S, hA, _, _, _ => by
    rw [rewriteArms.eq_def]
    exact ⟨hA, List.prefix_refl _, fun hok => ⟨hok, fun _ _ => spec_PA_nil c mk boundL⟩⟩
  | .mk k bs b :: arms, bound, boundL, S, hA, hb, hbOn, hn => by
    rw [rewriteArms.eq_def]
    simp only []
    have hbs : ∀ y ∈ bs.map (·.2), c.On y = true := fun y hy => hn y (by simp only [spec_nA, List.mem_append]; exact Or.inl (Or.inl hy))
    have hnb : ∀ y ∈ spec_nB b, c.On y = true := fun y hy => hn y (by simp only [spec_nA, List.mem_append]; exact Or.inl (Or.inr hy))
    have hna : ∀ y ∈ spec_nA arms, c.On y = true := fun y hy => hn y (by simp only [spec_nA, List.mem_append]; exact Or.inr hy)
    have IHb := spec_rewritesB b (bs.foldl (fun a (_, l) => a.insert l) bound) (bs.map (·.2) ++ boundL) S hA
      (fun x => by rw [spec_foldl_ins, hb, List.mem_append]; exact or_comm)
      (fun x hx => by rcases List.mem_append.1 hx with hx | hx; exact hbs x hx; exact hbOn x hx) hnb
    have IHa := spec_rewritesA arms bound boundL _ IHb.1 hb hbOn hna
    exact ⟨IHa.1, IHb.2.1.trans IHa.2.1, fun hok => by
      obtain ⟨ok1, Pa⟩ := IHa.2.2 hok
      obtain ⟨ok0, Pb⟩ := IHb.2.2 ok1
      exact ⟨ok0, fun hpre hmk => spec_PA_cons c mk hOn boundL k bs b _ arms _ hbs (Pb (IHa.2.1.trans hpre) hmk) (Pa hpre hmk)⟩⟩
theorem spec_rewritesO : ∀ (d : Option (List Stmt)) (bound : Std.HashSet String) (boundL : List String) (S : UState),
    spec_AInv c S → (∀ x, bound.contains x = true ↔ x ∈ boundL) → (∀ x ∈ boundL, c.On x = true) →
    (∀ b, d = some b → ∀ x ∈ spec_nB b, c.On x = true) →
    spec_PostO c mk boundL d S ((rewriteOpt c.fd.name (c.fd.params.map (·.1)) c.depth bound d).run S)
  | none, bound, boundL, S, hA, _, _, _ => by
    rw [rewriteOpt.eq_def]
    exact ⟨hA, List.prefix_refl _, fun hok => ⟨hok, fun _ _ => spec_PO_none c mk boundL⟩⟩
  | some b, bound, boundL, S, hA, hb, hbOn, hn => by
    rw [rewriteOpt.eq_def]
    have IHb := spec_rewritesB b bound boundL S hA hb hbOn (hn b rfl)
    exact ⟨IHb.1, IHb.2.1, fun hok => by
      obtain ⟨ok0, Pb⟩ := IHb.2.2 hok
      exact ⟨ok0, fun hpre hmk => spec_PO_some c mk boundL b _ (Pb hpre hmk)⟩⟩
end

end rw

/-! ## The pass -/

theorem spec_nB_map {α : Type} (g : α → Stmt) : ∀ (l : List α), spec_nB (l.map g) = l.flatMap (fun a => spec_nS (g a))
  | [] => rfl
  | a :: l => by simp only [List.map_cons, spec_nB, List.flatMap_cons, spec_nB_map g l]

theorem spec_loc_app : ∀ (a b : List Stmt),
    (localsOfBlock #[] (a ++ b)).toList = (localsOfBlock #[] a).toList ++ (localsOfBlock #[] b).toList
  | [], b => by simp [localsOfBlock]
  | s :: a, b => by
    simp only [List.cons_append, localsOfBlock]
    rw [spec_locB _ (a ++ b), spec_locB _ a, Array.toList_append, Array.toList_append, spec_loc_app a b,
      List.append_assoc]

theorem spec_loc_var (n : String) (t : Ty) (e : Expr) : n ∈ (localsOfBlock #[] [Stmt.var_ n t e]).toList := by
  simp only [localsOfBlock, localsOfStmt]
  rw [spec_locE]
  simp

theorem spec_loc_map {α : Type} (g : α → Stmt) (l : List α) (a : α) (ha : a ∈ l) (x : String)
    (hx : x ∈ (localsOfBlock #[] [g a]).toList) : x ∈ (localsOfBlock #[] (l.map g)).toList := by
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem ha
  rw [List.map_append, List.map_cons, spec_loc_app, ← List.singleton_append, spec_loc_app]
  simp [hx]

theorem spec_cursorize (ps : List (String × Ty)) (used : Std.HashSet String) (b : List Stmt)
    (h : ∀ p ∈ ps, ∀ t, p.2 ≠ .list t) : cursorize ps used [.loop b] = [.loop b] := by
  simp only [cursorize]
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.forIn_cons]
    split
    · rename_i t hp; exact absurd hp (h p List.mem_cons_self t)
    · exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem spec_foldl_insert : ∀ (l : List String) (S : Std.HashSet String) (x : String),
    (l.foldl (fun a b => a.insert b) S).contains x = true ↔ S.contains x = true ∨ x ∈ l
  | [], S, x => by simp
  | y :: l, S, x => by
    rw [List.foldl_cons, spec_foldl_insert l _ x, spec_ins, List.mem_cons]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h

theorem unrecurse_spec (f f' : FnDecl) (tys : Std.HashMap String Ty)
    (h : unrecurse f tys = some f')
    (hself : selfB f.name f.body = true) (hloop : loopFreeB f.body = true)
    (hcont : noContB f.body = true)
    (huniq : (f.params.map (·.1) ++ bindersB f.body).Nodup)
    (hclosed : ∀ x ∈ refsB f.body, x ∈ origNames f)
    (hdot : ∀ n ∈ origNames f, '·' ∉ n.toList)
    (hsite : ∀ st ∈ passSites f, "site" ∉ st.saved) :
    ∃ (c : Ctx) (B : List Stmt) (used : Std.HashSet String) (renames : List (String × String)),
      c.fd = f ∧ c.tyOf = tyOfFn f tys ∧ c.sites = passSites f ∧ c.On = (fun n => (origNames f).contains n) ∧ c.sites ≠ [] ∧
      Rewrites c (f.params.map (·.1)) f.body B ∧
      (∀ st ∈ c.sites, ¬ c.On st.rv ∧ '·' ∉ st.rv.toList ∧ st.rv ≠ c.depth) ∧
      ¬ c.On c.depth ∧ '·' ∉ c.depth.toList ∧
      (∀ v ∈ (c.sites.flatMap (·.saved)).eraseDups, (c.tyOf v).isSome ∧ c.On v) ∧
      (∀ n, c.On n → used.contains n) ∧
      let allSaved := (c.sites.flatMap (·.saved)).eraseDups
      let body := preCode c allSaved ++ [.loop B]
      ((∀ p t, (p, Ty.list t) ∈ f.params → p ∈ allSaved) →
        f' = { f with body := renameBlock (fun n => (renames.lookup n).getD n) body } ∧
        renames.map (·.1) = ((localsOfBlock #[] body).toList.filter (·.contains '·')).eraseDups ∧
        (renames.map (·.2)).Nodup ∧
        (∀ y ∈ renames.map (·.2), ¬ used.contains y) ∧
        (∀ n ∈ (localsOfBlock #[] body).toList ++ refsB body, '·' ∉ n.toList → used.contains n) ∧
        (∀ n ∈ (localsOfBlock #[] body).toList ++ refsB body, '·' ∈ n.toList → n ∈ renames.map (·.1))) := by
  simp only [unrecurse] at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  rename_i depth st0 hd
  split at h
  rename_i body1 st1 hr
  split at h
  · simp at h
  rename_i hcheck
  split at h
  · simp at h
  rename_i htys
  split at h
  rename_i body2 st2 hab
  split at h
  rename_i renames st3 hren
  have hU0 : ∀ x, (Array.foldl (fun (x1 : Std.HashSet String) (x2 : String) => x1.insert x2) ∅
      (localsOfBlock (f.params.map (·.1)).toArray f.body)).contains x = true ↔ x ∈ origNames f := by
    intro x; rw [← Array.foldl_toList, spec_foldl_insert]; simp [origNames]
  obtain ⟨k, hk, hkf⟩ := spec_fresh "depth" (UState.mk #[] (Array.foldl
      (fun (x1 : Std.HashSet String) (x2 : String) => x1.insert x2) ∅
      (localsOfBlock (f.params.map (·.1)).toArray f.body)) true)
  have hd' := hd
  rw [hk] at hd'
  injection hd' with hdk hst0
  subst hdk hst0
  have hpassS : passSites f = st1.sites.toList := by
    unfold passSites
    simp only [hd, hr]
  let c : Ctx := Ctx.mk f (candName "depth" k) st1.sites.toList (tyOfFn f tys)
    (fun n => (origNames f).contains n)
  have hOnI : ∀ x, c.On x = true ↔ x ∈ origNames f := fun x => by simp [c]
  have hOn : ∀ x, c.On x = true → '·' ∉ x.toList := fun x hx => hdot x ((hOnI x).1 hx)
  have hdep : '·' ∉ c.depth.toList := spec_nodot_cand (by decide) k
  have horig : ∀ x, x ∈ origNames f ↔ x ∈ f.params.map (·.1) ∨ x ∈ (localsOfBlock #[] f.body).toList := by
    intro x; simp only [origNames]; rw [spec_locB]; simp
  have hpar : ∀ p ∈ c.fd.params.map (·.1), c.On p = true := fun p hp => (hOnI p).2 ((horig p).2 (Or.inl hp))
  have hsiteC : ∀ st ∈ c.sites, "site" ∉ st.saved := fun st hst => hsite st (hpassS ▸ hst)
  have hA0 : spec_AInv c (UState.mk #[] ((Array.foldl (fun (x1 : Std.HashSet String) (x2 : String) => x1.insert x2) ∅
      (localsOfBlock (f.params.map (·.1)).toArray f.body)).insert (candName "depth" k)) true) :=
    ⟨fun n hn => (spec_ins _ _ _).2 (Or.inr ((hU0 n).2 ((hOnI n).1 hn))), (spec_ins _ _ _).2 (Or.inl rfl),
      fun st hst => by simp at hst⟩
  have hb0 : ∀ x, ((f.params.map (·.1)).foldl (fun (x1 : Std.HashSet String) (x2 : String) => x1.insert x2) ∅).contains x = true ↔
      x ∈ f.params.map (·.1) := by
    intro x; rw [spec_foldl_insert]; simp
  have hn0 : ∀ x ∈ spec_nB f.body, c.On x = true := fun x hx => (hOnI x).2 (by
    rcases spec_nLR_B _ x hx with h' | h'
    · exact (horig x).2 (Or.inr h')
    · exact hclosed x h')
  let mk := spec_unw (tyOfFn f tys) f.ret (candName "depth" k) st1.sites
  have hpost : spec_Post c mk (f.params.map (·.1)) f.body
      (UState.mk #[] ((Array.foldl (fun (x1 : Std.HashSet String) (x2 : String) => x1.insert x2) ∅
        (localsOfBlock (f.params.map (·.1)).toArray f.body)).insert (candName "depth" k)) true) (body1, st1) := by
    rw [← hr]
    exact spec_rewritesB c mk hOn hdep hpar hsiteC f.body _ (f.params.map (·.1)) _ hA0 hb0 hpar hn0
  have hok : st1.ok = true := by simp only [Bool.or_eq_true, Bool.not_eq_true'] at hcheck; simp_all
  have hne : st1.sites.toList ≠ [] := by
    intro h0; apply hcheck; simp [Array.isEmpty, ← Array.length_toList, h0]
  have hA1 := hpost.1
  have hsitesOk : ∀ st ∈ c.sites, spec_SiteOk c st := fun st hst => (hA1.2.2 st hst).1
  have hI1 : spec_InvB c st1 := ⟨hA1.1, hA1.2.1, fun st hst => (hA1.2.2 st hst).2.1⟩
  have hmk : spec_MkOk c mk := fun v S hI hv =>
    have h' := spec_unw_ok c st1.sites rfl hOn hdep hsitesOk v hv S hI
    ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1⟩
  have hP := ((hpost.2.2 hok).2 (List.prefix_refl _) hmk) st1 hI1
  have hab' : (atBases mk body1).run st1 = (body2, st2) := hab
  rw [hab'] at hP
  obtain ⟨hrewrites, hgr, hnok⟩ := hP
  refine ⟨c, spec_fx c body2, st2.used, renames, rfl, rfl, hpassS.symm, rfl, hne, hrewrites,
    fun st hst => ?_, ?_, hdep, fun v hv => ?_, fun n hn => hgr n (hI1.1 n hn), ?_⟩
  · obtain ⟨⟨hrvd, _, _⟩, _, hrvOn, hrvdep⟩ := hA1.2.2 st hst
    exact ⟨by rw [hrvOn]; simp, hrvd, hrvdep⟩
  · intro hdOn
    rw [(hU0 _).2 ((hOnI _).1 hdOn)] at hkf
    exact Bool.noConfusion hkf
  · refine ⟨?_, ?_⟩
    · have := htys
      simp only [List.any_eq_true, not_exists, not_and, Option.isNone_iff_eq_none] at this
      have h2 := this v hv
      show (tyOfFn f tys v).isSome = true
      unfold tyOfFn
      cases hv' : (f.params.lookup v <|> tys[v]?) with
      | none => exact absurd hv' h2
      | some _ => rfl
    · rw [List.mem_eraseDups, List.mem_flatMap] at hv
      obtain ⟨st, hst, hv⟩ := hv
      exact (hsitesOk st hst).2.1 v hv
  · intro allSaved body hlist
    have hnolist : ∀ p ∈ f.params.filter (fun x => !(st1.sites.toList.flatMap (·.saved)).eraseDups.contains x.1),
        ∀ t, p.2 ≠ .list t := by
      intro p hp t ht
      rw [List.mem_filter] at hp
      obtain ⟨hp1, hp2⟩ := hp
      have hm : (p.1, Ty.list t) ∈ f.params := by rw [← ht]; exact hp1
      have := hlist p.1 t hm
      have h3 : (allSaved.contains p.1) = true := by simpa using this
      simp only [allSaved] at h3
      rw [h3] at hp2
      exact absurd hp2 (by decide)
    rw [spec_cursorize _ _ _ hnolist] at h hren
    have hbody : spec_NOK c st2.used body := by
      refine spec_NOK_append ?_ (fun x hx => by
        simp only [spec_nB, spec_nS, List.append_nil] at hx; exact hnok x hx)
      intro x hx
      simp only [preCode] at hx
      rw [spec_nB_append, spec_nB_append, List.mem_append, List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · rw [spec_nB_map, List.mem_flatMap] at hx
        obtain ⟨v, hv, hx⟩ := hx
        simp only [spec_nS, spec_nE, spec_nEs, List.mem_cons, List.not_mem_nil, or_false] at hx
        subst hx
        refine Or.inl ⟨v, ?_, rfl⟩
        rw [List.mem_eraseDups, List.mem_flatMap] at hv
        obtain ⟨st, hst, hv⟩ := hv
        exact ⟨hOn v ((hsitesOk st hst).2.1 v hv), Or.inl ⟨st, hst, hv⟩⟩
      · split at hx
        · simp [spec_nB] at hx
        · simp only [spec_nB, spec_nS, spec_nE, spec_nEs, List.mem_cons, List.not_mem_nil, or_false,
            List.append_nil] at hx
          subst hx
          rename_i hsg
          exact Or.inl ⟨"site", ⟨by decide, Or.inr ⟨rfl, by simpa using hsg⟩⟩, rfl⟩
      · simp only [spec_nB, spec_nS, spec_nE, nat, List.mem_cons, List.not_mem_nil, or_false,
          List.append_nil] at hx
        subst hx
        exact Or.inr ⟨hdep, hgr _ hI1.2.1⟩
    let L := ((localsOfBlock #[] body).toList.filter (·.contains '·')).eraseDups
    have hm := spec_mapM_fresh' (fun p => p.replace "·stack" "Stack") L (UState.mk #[] st2.used true)
    dsimp only at hm
    have hren' : (L.mapM (fun (v : String) => do let n ← freshName (v.replace "·stack" "Stack"); pure (v, n))).run
        (UState.mk #[] st2.used true) = (renames, st3) := hren
    rw [hren'] at hm
    obtain ⟨hm1, _, _, hm4⟩ := hm
    injection h with h'
    have hx : ∀ n ∈ (localsOfBlock #[] body).toList ++ refsB body, n ∈ spec_nB body := by
      intro n hn
      rcases List.mem_append.1 hn with h1 | h1
      · exact spec_locN_B _ n h1
      · exact spec_refsN_B _ n h1
    refine ⟨h'.symm, hm1, by assumption, fun y hy => by rw [hm4 y hy]; simp, ?_, ?_⟩
    · intro n hn hnd
      rcases hbody n (hx n hn) with ⟨w, _, rfl⟩ | ⟨_, hu⟩
      · exact absurd (spec_dot_stack w) hnd
      · exact hu
    · intro n hn hd
      rw [hm1, List.mem_eraseDups, List.mem_filter]
      refine ⟨?_, by simpa using hd⟩
      rcases hbody n (hx n hn) with ⟨w, ⟨_, hsk⟩, rfl⟩ | ⟨hnd, _⟩
      · show stackOf w ∈ (localsOfBlock #[] (preCode c allSaved ++ [Stmt.loop (spec_fx c body2)])).toList
        rw [spec_loc_app]
        apply List.mem_append_left
        simp only [preCode]
        rw [spec_loc_app, spec_loc_app]
        apply List.mem_append_left
        rcases hsk with ⟨st, hst, hw⟩ | ⟨rfl, hsg⟩
        · apply List.mem_append_left
          refine spec_loc_map _ _ w ?_ _ (spec_loc_var _ _ _)
          rw [List.mem_eraseDups, List.mem_flatMap]
          exact ⟨st, hst, hw⟩
        · apply List.mem_append_right
          rw [hsg]
          exact spec_loc_var _ _ _
      · exact absurd hd hnd

end Correctness.Passes.UR


