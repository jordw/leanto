import Correctness.Passes.UnrecurseExec
import Leanto.Unrecurse

/-!
# Unrecurse: a continuation's `return` as an assignment and `continue`

The unwinding loop runs a call site's continuation with each `return w` replaced by
`result := w; continue` (`returnsTo`). `rt_block`: where the continuation returns `w`, the
rewritten block continues, with `result` holding `w` and the environment it started from
extended by a prefix of new bindings.
-/

namespace Correctness.Passes.UR

open Leanto.IR Leanto.IR.Eval Correctness.Eval Correctness.Passes

mutual
/-- A block with no loop (statements of `if` and `match` arms included). -/
def loopFreeB : List Stmt → Bool
  | [] => true
  | s :: rest => loopFreeS s && loopFreeB rest

def loopFreeS : Stmt → Bool
  | .loop _ => false
  | .if_ _ t e => loopFreeB t && loopFreeB e
  | .match_ _ _ arms d => loopFreeArms arms && (match d with | some b => loopFreeB b | none => true)
  | _ => true

def loopFreeArms : List Arm → Bool
  | [] => true
  | .mk _ _ b :: arms => loopFreeB b && loopFreeArms arms
end

/-! ## Environments that agree outside a set of names -/

/-- `M` and `E` have the same keys, in order, and the same values at keys outside `S`. -/
def rt_Agr (S : String → Prop) : Env → Env → Prop
  | [], [] => True
  | a :: M, b :: E => a.1 = b.1 ∧ (S a.1 ∨ a.2 = b.2) ∧ rt_Agr S M E
  | _, _ => False

theorem rt_Agr_refl (S : String → Prop) : ∀ E : Env, rt_Agr S E E
  | [] => trivial
  | _ :: E => ⟨rfl, Or.inr rfl, rt_Agr_refl S E⟩

theorem rt_Agr_mono {S S' : String → Prop} (h : ∀ k, S k → S' k) :
    ∀ M E : Env, rt_Agr S M E → rt_Agr S' M E
  | [], [], _ => trivial
  | _ :: M, _ :: E, ⟨h1, h2, h3⟩ => ⟨h1, h2.imp (h _) id, rt_Agr_mono h M E h3⟩
  | [], _ :: _, h' => h'.elim
  | _ :: _, [], h' => h'.elim

theorem rt_Agr_trans {S : String → Prop} :
    ∀ A B C : Env, rt_Agr S A B → rt_Agr S B C → rt_Agr S A C
  | [], [], [], _, _ => trivial
  | a :: A, b :: B, c :: C, ⟨h1, h2, h3⟩, ⟨g1, g2, g3⟩ =>
    ⟨h1.trans g1, by
      rcases h2 with h2 | h2
      · exact Or.inl h2
      · rcases g2 with g2 | g2
        · exact Or.inl (h1 ▸ g2)
        · exact Or.inr (h2.trans g2), rt_Agr_trans A B C h3 g3⟩
  | [], _ :: _, _, h, _ => h.elim
  | _ :: _, [], _, h, _ => h.elim
  | [], [], _ :: _, _, h => h.elim
  | _ :: _, _ :: _, [], _, h => h.elim

theorem rt_Agr_keys {S : String → Prop} : ∀ M E : Env, rt_Agr S M E → keys M = keys E
  | [], [], _ => rfl
  | a :: M, b :: E, ⟨h1, _, h3⟩ => by
    simp only [keys, List.map_cons] at *
    rw [h1]; exact congrArg _ (rt_Agr_keys M E h3)
  | [], _ :: _, h' => h'.elim
  | _ :: _, [], h' => h'.elim

theorem rt_Agr_length {S : String → Prop} (M E : Env) (h : rt_Agr S M E) : M.length = E.length := by
  have := congrArg List.length (rt_Agr_keys M E h)
  simpa [keys] using this

theorem rt_Agr_split {S : String → Prop} : ∀ (X Y M : Env), rt_Agr S M (X ++ Y) →
    ∃ A B, M = A ++ B ∧ rt_Agr S A X ∧ rt_Agr S B Y
  | [], Y, M, h => ⟨[], M, rfl, trivial, h⟩
  | x :: X, Y, [], h => h.elim
  | x :: X, Y, a :: M, ⟨h1, h2, h3⟩ => by
    obtain ⟨A, B, rfl, hA, hB⟩ := rt_Agr_split X Y M h3
    exact ⟨a :: A, B, rfl, ⟨h1, h2, hA⟩, hB⟩

theorem rt_Agr_lookup {S : String → Prop} (y : String) (hy : ¬ S y) :
    ∀ M E : Env, rt_Agr S M E → M.lookup y = E.lookup y
  | [], [], _ => rfl
  | (k, v) :: M, (k', v') :: E, ⟨h1, h2, h3⟩ => by
    simp only at h1 h2
    subst h1
    by_cases hk : y = k
    · subst hk
      rcases h2 with h2 | h2
      · exact absurd h2 hy
      · rw [lookup_eq, lookup_eq, h2]
    · rw [lookup_ne _ _ hk, lookup_ne _ _ hk]
      exact rt_Agr_lookup y hy M E h3
  | [], _ :: _, h' => h'.elim
  | _ :: _, [], h' => h'.elim

theorem rt_Agr_go {S : String → Prop} (n : String) (v : Val) (hn : S n) :
    ∀ E : Env, rt_Agr S (assignVar.go n v E) E
  | [] => trivial
  | (k, w) :: E => by
    rw [assignGo_cons]
    by_cases hk : k = n
    · subst hk
      simp only [beq_self_eq_true, ite_true]
      exact ⟨rfl, Or.inl hn, rt_Agr_refl S E⟩
    · simp only [beq_false_of_ne hk]
      exact ⟨rfl, Or.inr rfl, rt_Agr_go n v hn E⟩

theorem rt_lookup_go (n : String) (v : Val) : ∀ E : Env, n ∈ keys E →
    (assignVar.go n v E).lookup n = some v
  | [], h => by simp [keys] at h
  | (k, w) :: E, h => by
    rw [assignGo_cons]
    by_cases hk : k = n
    · subst hk
      simp only [beq_self_eq_true, ite_true]
      exact lookup_eq _ _ _
    · simp only [beq_false_of_ne hk, Bool.false_eq_true, ite_false]
      rw [lookup_ne _ _ (Ne.symm hk)]
      simp only [keys, List.map_cons, List.mem_cons] at h
      exact rt_lookup_go n v E (h.resolve_left (Ne.symm hk))

theorem rt_Agr_assignAll {S : String → Prop} : ∀ (vs : List (String × Val)) (E : Env),
    (∀ nv ∈ vs, S nv.1) → rt_Agr S (assignAll E vs) E
  | [], E, _ => rt_Agr_refl S E
  | (n, v) :: vs, E, h => by
    have e : assignAll E ((n, v) :: vs) = assignAll (assignVar.go n v E) vs := rfl
    rw [e]
    exact rt_Agr_trans _ _ _ (rt_Agr_assignAll vs _ (fun nv hm => h nv (List.mem_cons_of_mem _ hm)))
      (rt_Agr_go n v (h (n, v) List.mem_cons_self) E)

theorem rt_lookup_append (k : String) : ∀ (A B : Env), k ∉ keys A →
    (A ++ B).lookup k = B.lookup k
  | [], _, _ => rfl
  | (k', v) :: A, B, h => by
    simp only [keys, List.map_cons, List.mem_cons, not_or] at h
    rw [List.cons_append, lookup_ne _ _ h.1]
    exact rt_lookup_append k A B h.2

theorem rt_drop (X B : Env) (n : Nat) (h : B.length = n) :
    (X ++ B).drop ((X ++ B).length - n) = B := by
  subst h
  simp

theorem rt_keys_append (A B : Env) : keys (A ++ B) = keys A ++ keys B := by
  simp [keys]

/-! ## Arms, bindings, fields -/

theorem rt_bindArms (fs : List (String × Val)) : ∀ (bs : List (String × String)) (env E' : Env),
    bindArms fs bs env = some E' → ∃ Q0, E' = Q0 ++ env ∧ ∀ k ∈ keys Q0, k ∈ bs.map (·.2)
  | [], env, E', h => by
    simp only [bindArms, Option.some.injEq] at h
    exact ⟨[], h.symm, by simp [keys]⟩
  | (f, l) :: bs, env, E', h => by
    simp only [bindArms] at h
    split at h
    · rename_i v _
      obtain ⟨Q0, rfl, hQ⟩ := rt_bindArms fs bs _ E' h
      refine ⟨Q0 ++ [(l, v)], by simp, ?_⟩
      intro k hk
      simp only [keys, List.map_append, List.mem_append, List.map_cons, List.map_nil,
        List.mem_singleton] at hk
      rcases hk with hk | hk
      · exact List.mem_cons_of_mem _ (hQ k hk)
      · simp [hk]
    · exact absurd h (by simp)

theorem rt_findArm (result : String) (c : String) : ∀ (arms : List Arm) (c' : String)
    (bs : List (String × String)) (b : List Stmt), findArm arms c = some (.mk c' bs b) →
    (∀ k ∈ refsB b, k ∈ refsArms arms) ∧ (∀ k ∈ bs.map (·.2) ++ bindersB b, k ∈ bindersArms arms) ∧
    (loopFreeArms arms = true → loopFreeB b = true) ∧
    findArm (returnsToArms result [] arms) c = some (.mk c' bs (returnsTo result [] b))
  | [], _, _, _, h => by simp [findArm] at h
  | .mk c0 bs0 b0 :: arms, c', bs, b, h => by
    by_cases hc : c0 = c
    · subst hc
      simp only [findArm, List.find?_cons, beq_self_eq_true, Option.some.injEq, Arm.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨fun k hk => by simp [refsArms, hk], fun k hk => ?_, fun hl => by simp only [loopFreeArms, Bool.and_eq_true] at hl; exact hl.1, ?_⟩
      · simp only [List.mem_append] at hk
        simp only [bindersArms, List.mem_append]
        exact Or.inl hk
      · simp [findArm, returnsToArms]
    · have h' : findArm arms c = some (.mk c' bs b) := by
        simpa [findArm, List.find?_cons, hc] using h
      obtain ⟨h1, h2, h3, h4⟩ := rt_findArm result c arms c' bs b h'
      refine ⟨fun k hk => by simp [refsArms, h1 k hk], fun k hk => by
        simp only [bindersArms, List.mem_append]; exact Or.inr (h2 k hk),
        fun hl => by simp only [loopFreeArms, Bool.and_eq_true] at hl; exact h3 hl.2, ?_⟩
      simpa [findArm, returnsToArms, List.find?_cons, hc] using h4

theorem rt_findArm_none (result : String) (c : String) : ∀ (arms : List Arm),
    findArm arms c = none → findArm (returnsToArms result [] arms) c = none
  | [], _ => rfl
  | .mk c0 bs0 b0 :: arms, h => by
    by_cases hc : c0 = c
    · subst hc; simp [findArm] at h
    · have h' : findArm arms c = none := by simpa [findArm, List.find?_cons, hc] using h
      have := rt_findArm_none result c arms h'
      simpa [findArm, returnsToArms, List.find?_cons, hc] using this

theorem rt_fs_names {lay : Layouts} : ∀ (E : Env) (ts : List (String × Expr)) (vs : List (String × Val)),
    Ex lay (.f E ts) (.fs vs) → vs.map (·.1) = ts.map (·.1)
  | E, [], vs, h => by cases h; rfl
  | E, (n, a) :: ts, vs, h => by
    cases h with
    | fcons _ h2 => simp [rt_fs_names E ts _ h2]

/-! ## Blocks put together -/

theorem rt_append_next {lay : Layouts} : ∀ (A B : List Stmt) (E E1 : Env) (fl : Flow),
    Ex lay (.b E A) (.fl (.next E1)) → Ex lay (.b E1 B) (.fl fl) → Ex lay (.b E (A ++ B)) (.fl fl)
  | [], B, E, E1, fl, h, h2 => by cases h; exact h2
  | st :: A, B, E, E1, fl, h, h2 => by
    cases h with
    | bnext h1 h3 => exact Ex.bnext h1 (rt_append_next A B _ E1 fl h3 h2)
    | bstop h1 hn => exact absurd rfl (hn E1)

theorem rt_append_stop {lay : Layouts} : ∀ (A B : List Stmt) (E : Env) (fl : Flow),
    Ex lay (.b E A) (.fl fl) → (∀ e, fl ≠ .next e) → Ex lay (.b E (A ++ B)) (.fl fl)
  | [], B, E, fl, h, hn => by cases h; exact absurd rfl (hn E)
  | st :: A, B, E, fl, h, hn => by
    cases h with
    | bnext h1 h3 => exact Ex.bnext h1 (rt_append_stop A B _ fl h3 hn)
    | bstop h1 hn' => exact Ex.bstop h1 hn'

/-! ## The induction -/

/-- What the rewriting of `code` does to a flow `fl` of the original, from `E`: a `.next`
is reached unchanged, and a `.ret w` becomes a `.cont` with `result` holding `w`. In both,
the environment is new bindings (named in `B`) on top of `E` changed at most at `R`
(and `result`). -/
def rt_Res (lay : Layouts) (result : String) (E : Env) (R B : List String) (code : List Stmt) :
    Flow → Prop
  | .next E1 => Ex lay (.b E code) (.fl (.next E1)) ∧
      ∃ Q M, E1 = Q ++ M ∧ (∀ k ∈ keys Q, k ∈ B) ∧ rt_Agr (· ∈ R) M E
  | .ret w => ∃ Q M, Ex lay (.b E code) (.fl (.cont (Q ++ M))) ∧ (∀ k ∈ keys Q, k ∈ B) ∧
      rt_Agr (fun k => k ∈ R ∨ k = result) M E ∧ M.lookup result = some w
  | .cont _ => True

def rt_M (lay : Layouts) (result : String) : G → O → Prop
  | .s E st, .fl fl => result ∉ refsS st → result ∉ bindersS st → loopFreeS st = true →
      result ∈ keys E → rt_Res lay result E (refsS st) (bindersS st) (returnsToStmt result [] st) fl
  | .b E bl, .fl fl => result ∉ refsB bl → result ∉ bindersB bl → loopFreeB bl = true →
      result ∈ keys E → rt_Res lay result E (refsB bl) (bindersB bl) (returnsTo result [] bl) fl
  | _, _ => True

theorem rt_scoped {lay : Layouts} (result : String) (E Q0 : Env) (code : List Stmt) (st' : Stmt)
    (R B R' B' : List String) (fl : Flow) (hQ0 : result ∉ keys Q0) (hR : ∀ k ∈ R, k ∈ R')
    (hb : ∀ fl', Ex lay (.b (Q0 ++ E) code) (.fl fl') → Ex lay (.s E st') (.fl (trimFlow E fl')))
    (hres : rt_Res lay result (Q0 ++ E) R B code fl) :
    rt_Res lay result E R' B' [st'] (trimFlow E fl) := by
  cases fl with
  | next E1 =>
    obtain ⟨hex, Q, M, rfl, _, hA⟩ := hres
    obtain ⟨A, B1, rfl, _, hB⟩ := rt_Agr_split _ _ _ hA
    have ht : (Q ++ (A ++ B1)).drop ((Q ++ (A ++ B1)).length - E.length) = B1 := by
      rw [← List.append_assoc]; exact rt_drop _ _ _ (rt_Agr_length _ _ hB)
    have h1 := hb _ hex
    simp only [trimFlow, ht] at h1 ⊢
    exact ⟨Ex.bnext h1 Ex.bnil, [], B1, rfl, by simp [keys], rt_Agr_mono hR _ _ hB⟩
  | ret w =>
    obtain ⟨Q, M, hex, _, hA, hlk⟩ := hres
    obtain ⟨A, B1, rfl, hA1, hB⟩ := rt_Agr_split _ _ _ hA
    have ht : (Q ++ (A ++ B1)).drop ((Q ++ (A ++ B1)).length - E.length) = B1 := by
      rw [← List.append_assoc]; exact rt_drop _ _ _ (rt_Agr_length _ _ hB)
    have h1 := hb _ hex
    simp only [trimFlow, ht] at h1 ⊢
    refine ⟨[], B1, Ex.bstop h1 (by simp), by simp [keys],
      rt_Agr_mono (fun k hk => hk.imp (hR k) id) _ _ hB, ?_⟩
    rw [← hlk, rt_lookup_append]
    rw [rt_Agr_keys _ _ hA1]; exact hQ0
  | cont E1 => trivial

theorem rt_main {lay : Layouts} (result : String) :
    ∀ (g : G) (o : O), Ex lay g o → rt_M lay result g o := by
  intro g o h
  induction h with
  | @let_ E n t e x _ _ =>
    intro _ _ _ _
    exact ⟨Ex.bnext (Ex.let_ ‹_›) Ex.bnil, [(n, coerce t x)], E, rfl,
      by simp [keys, bindersS], rt_Agr_refl _ _⟩
  | @var_ E n t e x _ _ =>
    intro _ _ _ _
    exact ⟨Ex.bnext (Ex.var_ ‹_›) Ex.bnil, [(n, coerce t x)], E, rfl,
      by simp [keys, bindersS], rt_Agr_refl _ _⟩
  | @declare E n t =>
    intro _ _ _ _
    exact ⟨Ex.bnext Ex.declare Ex.bnil, [(n, .undef)], E, rfl,
      by simp [keys, bindersS], rt_Agr_refl _ _⟩
  | @assign E ts vs hf hm _ =>
    intro _ _ _ _
    refine ⟨Ex.bnext (Ex.assign hf hm) Ex.bnil, [], _, rfl, by simp [keys], ?_⟩
    apply rt_Agr_assignAll
    intro nv hnv
    have : nv.1 ∈ ts.map (·.1) := by
      rw [← rt_fs_names E ts vs hf]; exact List.mem_map_of_mem hnv
    simp only [refsS, List.mem_append]
    exact Or.inl this
  | @if_t E c t e fl hc _ _ ih =>
    intro hr hbd hl hk
    simp only [refsS, bindersS, loopFreeS, List.mem_append, not_or, Bool.and_eq_true] at hr hbd hl
    have := ih hr.1.2 hbd.1 hl.1 hk
    exact rt_scoped result E [] _ (.if_ c (returnsTo result [] t) (returnsTo result [] e)) _ _ _ _ fl
      (by simp [keys]) (fun k hk => by simp only [refsS, List.mem_append]; exact Or.inl (Or.inr hk))
      (fun fl' h => Ex.if_t hc h) this
  | @if_f E c t e fl hc _ _ ih =>
    intro hr hbd hl hk
    simp only [refsS, bindersS, loopFreeS, List.mem_append, not_or, Bool.and_eq_true] at hr hbd hl
    have := ih hr.2 hbd.2 hl.2 hk
    exact rt_scoped result E [] _ (.if_ c (returnsTo result [] t) (returnsTo result [] e)) _ _ _ _ fl
      (by simp [keys]) (fun k hk => by simp only [refsS, List.mem_append]; exact Or.inr hk)
      (fun fl' h => Ex.if_f hc h) this
  | @match_arm E sc ty arms d v c c' fs binds body E' fl hsc hct hfind hbind _ _ ih =>
    intro hr hbd hl hk
    obtain ⟨f1, f2, f3, f4⟩ := rt_findArm result c arms c' binds body hfind
    obtain ⟨Q0, rfl, hQ0⟩ := rt_bindArms fs binds E E' hbind
    have hr1 : result ∉ refsArms arms := fun h => hr (by
      unfold refsS; exact List.mem_append_left _ (List.mem_append_right _ h))
    have hl1 : loopFreeArms arms = true := by
      unfold loopFreeS at hl; simp only [Bool.and_eq_true] at hl; exact hl.1
    have hbd1 : result ∉ bindersArms arms := fun h => hbd (by
      unfold bindersS; exact List.mem_append_left _ h)
    have hq : result ∉ keys Q0 := fun hq =>
      hbd1 (f2 _ (List.mem_append_left _ (hQ0 _ hq)))
    have := ih (fun h => hr1 (f1 _ h)) (fun h => hbd1 (f2 _ (List.mem_append_right _ h)))
      (f3 hl1) (by rw [rt_keys_append]; exact List.mem_append_right _ hk)
    exact rt_scoped result E Q0 _ (.match_ sc ty (returnsToArms result [] arms)
        (returnsToOpt result [] d)) _ _ _ _ fl hq
      (fun k hk => by unfold refsS; exact List.mem_append_left _ (List.mem_append_right _ (f1 _ hk)))
      (fun fl' h => Ex.match_arm hsc hct f4 hbind h) this
  | @match_dflt E sc ty arms b v c fs fl hsc hct hfind _ _ ih =>
    intro hr hbd hl hk
    have hr2 : result ∉ refsB b := fun h => hr (by
      unfold refsS; exact List.mem_append_right _ h)
    have hl2 : loopFreeB b = true := by
      unfold loopFreeS at hl; simp only [Bool.and_eq_true] at hl; exact hl.2
    have hbd2 : result ∉ bindersB b := fun h => hbd (by
      unfold bindersS; exact List.mem_append_right _ h)
    have := ih hr2 hbd2 hl2 hk
    exact rt_scoped result E [] _ (.match_ sc ty (returnsToArms result [] arms)
        (returnsToOpt result [] (some b))) _ _ _ _ fl (by simp [keys])
      (fun k hk => by unfold refsS; exact List.mem_append_right _ hk)
      (fun fl' h => Ex.match_dflt hsc hct (rt_findArm_none result c arms hfind) h) this
  | loop _ _ =>
    intro _ _ hl _
    simp [loopFreeS] at hl
  | cont =>
    intro _ _ _ _
    trivial
  | @ret E e x he _ =>
    intro _ _ _ hk
    refine ⟨[], assignAll E [(result, x)], ?_, by simp [keys], ?_, ?_⟩
    · exact Ex.bnext (Ex.assign (Ex.fcons he Ex.fnil) (by simpa [keys] using hk))
        (Ex.bstop Ex.cont (by simp))
    · exact rt_Agr_assignAll _ _ (by simp)
    · exact rt_lookup_go result x E hk
  | @bnil E =>
    intro _ _ _ _
    exact ⟨Ex.bnil, [], E, rfl, by simp [keys], rt_Agr_refl _ _⟩
  | @bnext E E1 st rest fl _ _ ih1 ih2 =>
    intro hr hbd hl hk
    simp only [refsB, bindersB, loopFreeB, List.mem_append, not_or, Bool.and_eq_true] at hr hbd hl
    obtain ⟨hex1, Q1, M1, rfl, hQ1, hA1⟩ := ih1 hr.1 hbd.1 hl.1 hk
    have hk1 : result ∈ keys (Q1 ++ M1) := by
      rw [rt_keys_append, rt_Agr_keys _ _ hA1]; exact List.mem_append_right _ hk
    have hq1 : result ∉ keys Q1 := fun h => hbd.1 (hQ1 _ h)
    have h2 := ih2 hr.2 hbd.2 hl.2 hk1
    show rt_Res lay result E (refsS st ++ refsB rest) (bindersS st ++ bindersB rest)
      (returnsToStmt result [] st ++ returnsTo result [] rest) fl
    cases fl with
    | next E2 =>
      obtain ⟨hex2, Q2, M2, rfl, hQ2, hA2⟩ := h2
      obtain ⟨A, B1, rfl, hA, hB⟩ := rt_Agr_split _ _ _ hA2
      refine ⟨rt_append_next _ _ _ _ _ hex1 hex2, Q2 ++ A, B1, by simp, ?_, ?_⟩
      · intro k hk'
        rw [rt_keys_append, rt_Agr_keys _ _ hA] at hk'
        rcases List.mem_append.mp hk' with h | h
        · exact List.mem_append_right _ (hQ2 _ h)
        · exact List.mem_append_left _ (hQ1 _ h)
      · exact rt_Agr_trans _ _ _
          (rt_Agr_mono (fun k h => List.mem_append_right _ h) _ _ hB)
          (rt_Agr_mono (fun k h => List.mem_append_left _ h) _ _ hA1)
    | ret w =>
      obtain ⟨Q2, M2, hex2, hQ2, hA2, hlk⟩ := h2
      obtain ⟨A, B1, rfl, hA, hB⟩ := rt_Agr_split _ _ _ hA2
      refine ⟨Q2 ++ A, B1, ?_, ?_, ?_, ?_⟩
      · rw [List.append_assoc]; exact rt_append_next _ _ _ _ _ hex1 hex2
      · intro k hk'
        rw [rt_keys_append, rt_Agr_keys _ _ hA] at hk'
        rcases List.mem_append.mp hk' with h | h
        · exact List.mem_append_right _ (hQ2 _ h)
        · exact List.mem_append_left _ (hQ1 _ h)
      · exact rt_Agr_trans _ _ _
          (rt_Agr_mono (fun k h => h.imp (List.mem_append_right _) id) _ _ hB)
          (rt_Agr_mono (fun k h => Or.inl (List.mem_append_left _ h)) _ _ hA1)
      · rw [← hlk, rt_lookup_append]
        rw [rt_Agr_keys _ _ hA]; exact hq1
    | cont _ => trivial
  | @bstop E st rest fl _ hn ih =>
    intro hr hbd hl hk
    simp only [refsB, bindersB, loopFreeB, List.mem_append, not_or, Bool.and_eq_true] at hr hbd hl
    have h1 := ih hr.1 hbd.1 hl.1 hk
    show rt_Res lay result E (refsS st ++ refsB rest) (bindersS st ++ bindersB rest)
      (returnsToStmt result [] st ++ returnsTo result [] rest) fl
    cases fl with
    | next E1 => exact absurd rfl (hn E1)
    | ret w =>
      obtain ⟨Q, M, hex, hQ, hA, hlk⟩ := h1
      exact ⟨Q, M, rt_append_stop _ _ _ _ hex (by simp),
        fun k h => List.mem_append_left _ (hQ k h),
        rt_Agr_mono (fun k h => h.imp (List.mem_append_left _) id) _ _ hA, hlk⟩
    | cont _ => trivial
  | _ => trivial

theorem rt_block {lay : Layouts} (result : String) :
    ∀ (E : Env) (bl : List Stmt) (w : Val), Ex lay (.b E bl) (.fl (.ret w)) →
      result ∈ keys E → (keys E).Nodup → result ∉ refsB bl → result ∉ bindersB bl →
      loopFreeB bl = true →
      ∃ P E', Ex lay (.b E (returnsTo result [] bl)) (.fl (.cont E')) ∧
        keys E' = P ++ keys E ∧ E'.lookup result = some w ∧
        (∀ y, y ≠ result → y ∉ refsB bl → E'.lookup y = E.lookup y ∨ y ∈ P) := by
  intro E bl w h hk _ hr hb hl
  obtain ⟨Q, M, hex, hQ, hA, hlk⟩ := rt_main result _ _ h hr hb hl hk
  have hq : result ∉ keys Q := fun h => hb (hQ _ h)
  refine ⟨keys Q, Q ++ M, hex, by rw [rt_keys_append, rt_Agr_keys _ _ hA], ?_, ?_⟩
  · rw [rt_lookup_append _ _ _ hq]; exact hlk
  · intro y hy hyr
    by_cases hyq : y ∈ keys Q
    · exact Or.inr hyq
    · left
      rw [rt_lookup_append _ _ _ hyq]
      exact rt_Agr_lookup y (fun h => h.elim hyr hy) _ _ hA

end Correctness.Passes.UR
