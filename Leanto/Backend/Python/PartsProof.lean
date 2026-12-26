import Leanto.Backend.Python.PyParts
import Leanto.Backend.Flow.BodyBranch
import Leanto.Backend.Flow.Learn
/-!
# Naming a part changes nothing

`parted_ok`: the statements that `parted` gives do what those that it is given do.
-/
namespace Leanto.Backend.Python.Parts
open Leanto.Core Leanto.Verification Leanto.Backend.Tree
open Leanto.Backend.TypeScript (leaves leavesS leavesC)

/-! ## One variable more -/

/-- `ρ'` is `ρ` with `n` too, which came after the last `m`. -/
inductive Ins (n : String) (w : J) (m : Nat) : JEnv → JEnv → Prop where
  | here {ρ} : ρ.length = m → Ins n w m ρ ((n, w) :: ρ)
  | cons {ρ ρ' p} : p.1 ≠ n → Ins n w m ρ ρ' → Ins n w m (p :: ρ) (p :: ρ')

inductive OIns (n : String) (w : J) (m : Nat) : Out → Out → Prop where
  | ret {u} : OIns n w m (.ret u) (.ret u)
  | next {ρ ρ'} : Ins n w m ρ ρ' → OIns n w m (.next ρ) (.next ρ')
  | cont {ρ ρ'} : Ins n w m ρ ρ' → OIns n w m (.cont ρ) (.cont ρ')

variable {n v : String} {w : J} {m : Nat} {ρ ρ' ρ1 ρ1' : JEnv} {k : List String} {x : String}
theorem Ins.len (h : Ins n w m ρ ρ') : ρ'.length = ρ.length + 1 ∧ m ≤ ρ.length := by
  induction h with
  | here h => exact ⟨rfl, by omega⟩
  | cons _ _ ih => simp only [List.length_cons]; omega
theorem Ins.look (h : Ins n w m ρ ρ') : ∀ {x}, x ≠ n → ρ'.lookup x = ρ.lookup x := by
  induction h with
  | here => intro x hx; exact look_cons_ne hx
  | @cons ρ ρ' p _ _ ih => intro x hx; obtain ⟨y, u⟩ := p; simp only [List.lookup, ih hx]
theorem Ins.this (h : Ins n w m ρ ρ') : ρ'.lookup n = some w := by
  induction h with
  | here => exact look_cons_eq
  | @cons ρ ρ' p hp _ ih => obtain ⟨y, u⟩ := p; rw [look_cons_ne (Ne.symm hp)]; exact ih
theorem Ins.set {u} (h : Ins n w m ρ ρ') (hx : x ≠ n) : Ins n w m (ρ.set x u) (ρ'.set x u) := by
  induction h with
  | @here ρ h =>
    rw [show JEnv.set ((n, w) :: ρ) x u = (n, w) :: ρ.set x u by rw [JEnv.set, ite_eq_right hx]]
    exact .here (by rw [← h]; simpa using congrArg List.length (jset_names (ρ := ρ) (x := x) (w := u)))
  | @cons ρ ρ' p hp h ih =>
    obtain ⟨y, u'⟩ := p
    unfold JEnv.set; split
    · exact .cons hp h
    · exact .cons hp ih
theorem Ins.drop (h : Ins n w m ρ ρ') : ∀ {j}, j + m ≤ ρ.length → Ins n w m (ρ.drop j) (ρ'.drop j) := by
  induction h with
  | here h => intro j hj; obtain rfl : j = 0 := by omega
              exact .here h
  | cons hp h ih =>
    intro j hj
    cases j with
    | zero => exact .cons hp h
    | succ j => simp only [List.length_cons] at hj; exact ih (by omega)
theorem Ins.pop (h : Ins n w m ρ ρ') (h1 : Ins n w m ρ1 ρ1') : Ins n w m (Verification.pop ρ ρ1) (Verification.pop ρ' ρ1') := by
  have a := h.len; have b := h1.len
  simp only [Verification.pop]
  rw [show ρ1'.length - ρ'.length = ρ1.length - ρ.length by omega]
  exact h1.drop (by omega)
/-- What `Ins` adds. -/
theorem Ins.split (h : Ins n w m ρ ρ') : ∃ A B, ρ = A ++ B ∧ ρ' = A ++ (n, w) :: B ∧ B.length = m := by
  induction h with
  | here h => exact ⟨[], _, rfl, rfl, h⟩
  | @cons _ _ p _ _ ih => obtain ⟨A, B, a, b, c⟩ := ih; exact ⟨p :: A, B, by rw [a]; rfl, by rw [b]; rfl, c⟩
/-! ## Expressions -/

variable [_l : Verification.Lang] [_h : JHost] {K : Calls}
mutual
/-- What doesn't say `n`, or where it has no value. -/
theorem more_ev (hl : ∀ x u, ρ.lookup x = some u → ρ'.lookup x = some u) {e u} : DEv K ρ e u → DEv K ρ' e u
  | .var a => .var (hl _ _ a) | .big => .big | .num => .num | .str => .str | .bool => .bool | .null => .null
  | .ncmp a b => .ncmp (more_ev hl a) (more_ev hl b)
  | .obj a => .obj (more_evs hl a) | .arr a => .arr (more_evs hl a)
  | .spread a b c => .spread (more_ev hl a) b (more_evs hl c)
  | .mem a b => .mem (more_ev hl a) b | .idx a b => .idx (more_ev hl a) b | .isNull a => .isNull (more_ev hl a) | .eqs a => .eqs (more_ev hl a)
  | .not a => .not (more_ev hl a) | .andF a => .andF (more_ev hl a) | .andT a b => .andT (more_ev hl a) (more_ev hl b)
  | .orT a => .orT (more_ev hl a) | .orF a b => .orF (more_ev hl a) (more_ev hl b)
  | .cond a b => .cond (more_ev hl a) (more_ev hl b)
  | .call a b => .call (more_evs hl a) b | .prim a b => .prim (more_evs hl a) b
  | .host a b c d => .host (more_ev hl a) (more_evs hl b) c d
theorem more_evs (hl : ∀ x u, ρ.lookup x = some u → ρ'.lookup x = some u) {es us} : DEvs K ρ es us → DEvs K ρ' es us
  | .nil => .nil | .cons a b => .cons (more_ev hl a) (more_evs hl b)
end
omit _l _h in
theorem Ins.more (h : Ins n w m ρ ρ') (hn : ρ.lookup n = none) : ∀ x u, ρ.lookup x = some u → ρ'.lookup x = some u := fun x u e => by
  rw [h.look (by rintro rfl; rw [hn] at e; cases e)]; exact e
theorem through (h : ρ'.lookup n = some w) (hk : look ρ k = some w) {e e' u} (hd : DEv K ρ e u) (he : renameE k n e = if key e = some k then .var n else e') (h' : DEv K ρ' e' u) :
    DEv K ρ' (renameE k n e) u := by
  rw [he]; split
  · rename_i e'
    have := (key_look hd e').2; rw [hk] at this; cases this; exact .var h
  · exact h'
mutual
theorem rename_ev (h : ρ'.lookup n = some w) (hl : ∀ x u, ρ.lookup x = some u → ρ'.lookup x = some u) (hk : look ρ k = some w) {e u} : DEv K ρ e u → DEv K ρ' (renameE k n e) u
  | .var a => through h hk (.var a) (by rw [renameE.eq_def]) (.var (hl _ _ a))
  | .big => through h hk (.big) (by rw [renameE.eq_def]) (.big)
  | .num => through h hk (.num) (by rw [renameE.eq_def]) (.num)
  | .str => through h hk (.str) (by rw [renameE.eq_def]) (.str)
  | .bool => through h hk (.bool) (by rw [renameE.eq_def]) (.bool)
  | .null => through h hk (.null) (by rw [renameE.eq_def]) (.null)
  | .ncmp a b => through h hk (.ncmp a b) (by rw [renameE.eq_def]) (.ncmp (rename_ev h hl hk a) (rename_ev h hl hk b))
  | .obj a => through h hk (.obj a) (by rw [renameE.eq_def]) (.obj (rename_evs h hl hk a))
  | .arr a => through h hk (.arr a) (by rw [renameE.eq_def]) (.arr (rename_evs h hl hk a))
  | .spread a b c => through h hk (.spread a b c) (by rw [renameE.eq_def]) (.spread (rename_ev h hl hk a) b (rename_evs h hl hk c))
  | .mem a b => through h hk (.mem a b) (by rw [renameE.eq_def]) (.mem (rename_ev h hl hk a) b)
  | .idx a b => through h hk (.idx a b) (by rw [renameE.eq_def]) (.idx (rename_ev h hl hk a) b)
  | .isNull a => through h hk (.isNull a) (by rw [renameE.eq_def]) (.isNull (rename_ev h hl hk a))
  | .eqs a => through h hk (.eqs a) (by rw [renameE.eq_def]) (.eqs (rename_ev h hl hk a))
  | .not a => through h hk (.not a) (by rw [renameE.eq_def]) (.not (rename_ev h hl hk a))
  | .andF a => through h hk (.andF a) (by rw [renameE.eq_def]) (.andF (rename_ev h hl hk a))
  | .andT a b => through h hk (.andT a b) (by rw [renameE.eq_def]) (.andT (rename_ev h hl hk a) (rename_ev h hl hk b))
  | .orT a => through h hk (.orT a) (by rw [renameE.eq_def]) (.orT (rename_ev h hl hk a))
  | .orF a b => through h hk (.orF a b) (by rw [renameE.eq_def]) (.orF (rename_ev h hl hk a) (rename_ev h hl hk b))
  | .cond (t := t) a b => through h hk (.cond a b) (by rw [renameE.eq_def]) (.cond (t := t) (rename_ev h hl hk a) (by have := rename_ev h hl hk b; cases t <;> exact this))
  | .call a b => through h hk (.call a b) (by rw [renameE.eq_def]) (.call (rename_evs h hl hk a) b)
  | .prim a b => through h hk (.prim a b) (by rw [renameE.eq_def]) (.prim (rename_evs h hl hk a) b)
  | .host a b c d => through h hk (.host a b c d) (by rw [renameE.eq_def]) (.host (rename_ev h hl hk a) (rename_evs h hl hk b) c d)
theorem rename_evs (h : ρ'.lookup n = some w) (hl : ∀ x u, ρ.lookup x = some u → ρ'.lookup x = some u) (hk : look ρ k = some w) {es us} : DEvs K ρ es us → DEvs K ρ' (renameL k n es) us
  | .nil => .nil
  | .cons a b => .cons (rename_ev h hl hk a) (rename_evs h hl hk b)
end

/-! ## Statements that aren't changed -/

/-- `n` is no variable that `ss` declares or gives a value. -/
def Not (n : String) (ss : List JS) : Prop := n ∉ declared ss ∧ n ∉ sets ss
omit [Verification.Lang] [JHost] in
theorem Not.tail {s ss} (h : Not n (s :: ss)) : Not n ss := by
  simp only [Not, declared, sets, List.mem_append, not_or] at h ⊢; exact ⟨h.1.2, h.2.2⟩
omit [Verification.Lang] [JHost] in
theorem look_declared {cs : List (String × List JS)} {s b} (h : cs.lookup s = some b) : ∀ x ∈ declared b, x ∈ declaredC cs := by
  induction cs with
  | nil => cases h
  | cons c cs ih =>
    obtain ⟨n, c⟩ := c
    intro x hx
    simp only [declaredC, List.mem_append]
    simp only [List.lookup] at h; split at h
    · cases h; exact .inl hx
    · exact .inr (ih h x hx)
theorem dsel_declared {s b} (h : DSel K ρ s b) : ∀ x ∈ declared b, x ∈ declared1 s := by
  cases h with
  | block => simp only [declared1]; exact fun _ h => h
  | @ifS _ _ t => intro x hx; simp only [declared1, List.mem_append]; cases t; exact .inr hx; exact .inl hx
  | @switch _ _ s cs d =>
    intro x hx
    simp only [declared1, List.mem_append]
    cases hc : cs.lookup s with
    | none => rw [hc] at hx; exact .inr hx
    | some b => rw [hc] at hx; exact .inl (look_declared hc x hx)
theorem Not.sub {s ss b} (h : Not n (s :: ss)) (hb : DSel K ρ s b) : Not n b := by
  simp only [Not, declared, sets, List.mem_append, not_or] at h ⊢
  exact ⟨fun a => h.1.1 (dsel_declared hb _ a), fun a => h.2.1 (dsel_sets hb _ a)⟩
omit [Verification.Lang] [JHost] in
theorem look_pop (h : ρ1.lookup n = none) : (Verification.pop ρ ρ1).lookup n = none := by
  have : n ∉ ρ1.map (·.1) := fun a => by have := in_vnames.1 a; rw [h] at this; cases this
  exact look_none fun a => this (by simp only [Verification.pop, List.map_drop] at a; exact List.mem_of_mem_drop a)
theorem sel_more (hl : ∀ x u, ρ.lookup x = some u → ρ'.lookup x = some u) {s b} : DSel K ρ s b → DSel K ρ' s b
  | .block => .block | .ifS a => .ifS (more_ev hl a) | .switch a => .switch (more_ev hl a)
def Out.no (n : String) : Out → Prop | .ret _ => True | .next ρ | .cont ρ => ρ.lookup n = none
theorem more_ss {ρ ss o} : DSs K ρ ss o → ∀ {ρ'}, Ins n w m ρ ρ' → ρ.lookup n = none → Not n ss → ∃ o', DSs K ρ' ss o' ∧ OIns n w m o o' ∧ Out.no n o
  | .nil, _, h, hn, _ => ⟨_, .nil, .next h, hn⟩
  | .const (x := x) a b, _, h, hn, hs => by
    have hx : x ≠ n := by rintro rfl; exact hs.1 (by simp [declared, declared1])
    obtain ⟨o', c, d⟩ := more_ss b (.cons hx h) (by rw [look_cons_ne (Ne.symm hx)]; exact hn) hs.tail
    exact ⟨o', .const (more_ev (h.more hn) a) c, d⟩
  | .decl (x := x) b, _, h, hn, hs => by
    have hx : x ≠ n := by rintro rfl; exact hs.1 (by simp [declared, declared1])
    obtain ⟨o', c, d⟩ := more_ss b (.cons hx h) (by rw [look_cons_ne (Ne.symm hx)]; exact hn) hs.tail
    exact ⟨o', .decl c, d⟩
  | .set (x := x) a b, _, h, hn, hs => by
    have hx : x ≠ n := by rintro rfl; exact hs.2 (by simp [sets, sets1])
    obtain ⟨o', c, d⟩ := more_ss b (h.set hx) (by rw [jset_look, ite_eq_right (Ne.symm hx)]; exact hn) hs.tail
    exact ⟨o', .set (more_ev (h.more hn) a) c, d⟩
  | .ret a, _, h, hn, _ => ⟨_, .ret (more_ev (h.more hn) a), .ret, trivial⟩
  | .cont, _, h, hn, _ => ⟨_, .cont, .cont h, hn⟩
  | .subRet a b, _, h, hn, hs => by
    obtain ⟨_, c, d, _⟩ := more_ss b h hn (hs.sub a); cases d; exact ⟨_, .subRet (sel_more (h.more hn) a) c, .ret, trivial⟩
  | .subCont a b, _, h, hn, hs => by
    obtain ⟨_, c, d, e⟩ := more_ss b h hn (hs.sub a); cases d with | cont d => exact ⟨_, .subCont (sel_more (h.more hn) a) c, .cont (h.pop d), look_pop e⟩
  | .subNext a b b', _, h, hn, hs => by
    obtain ⟨_, c, d, e⟩ := more_ss b h hn (hs.sub a)
    cases d with | next d =>
    obtain ⟨o', f, g⟩ := more_ss b' (h.pop d) (look_pop e) hs.tail
    exact ⟨o', .subNext (sel_more (h.more hn) a) c f, g⟩

/-! ## The value of a variable that isn't given another -/

/-- From `ρ` to `ρ1`, `v` has kept its value. -/
def Keeps (v : String) (ρ ρ1 : JEnv) : Prop := ∃ E ρ2, ρ1 = E ++ ρ2 ∧ ρ2.map (·.1) = ρ.map (·.1) ∧ v ∉ E.map (·.1) ∧ ρ2.lookup v = ρ.lookup v
omit [Verification.Lang] [JHost] in
theorem Keeps.refl : Keeps v ρ ρ := ⟨[], ρ, rfl, rfl, nofun, rfl⟩
omit [Verification.Lang] [JHost] in
theorem Keeps.val (h : Keeps v ρ ρ1) : ρ1.lookup v = ρ.lookup v := by
  obtain ⟨E, ρ2, rfl, _, h1, h2⟩ := h; rw [look_app h1, h2]
omit [Verification.Lang] [JHost] in
theorem Keeps.pop (h : Keeps v ρ ρ1) : Keeps v ρ (Verification.pop ρ ρ1) := by
  obtain ⟨E, ρ2, rfl, h0, h1, h2⟩ := h
  have hl := congrArg List.length h0; simp only [List.length_map] at hl
  refine ⟨[], ρ2, ?_, h0, nofun, h2⟩
  simp only [Verification.pop, List.length_append, List.nil_append]; rw [show E.length + ρ2.length - ρ.length = E.length by omega, List.drop_left]
omit [Verification.Lang] [JHost] in
theorem Keeps.trans {ρ2} (h : Keeps v ρ ρ1) (hn : ρ1.map (·.1) = ρ.map (·.1)) (h' : Keeps v ρ1 ρ2) : Keeps v ρ ρ2 := by
  obtain ⟨E, r, e, a, b, c⟩ := h'; exact ⟨E, r, e, a.trans hn, b, c.trans h.val⟩
omit [Verification.Lang] [JHost] in
theorem Keeps.names (h : Keeps v ρ ρ1) : (Verification.pop ρ ρ1).map (·.1) = ρ.map (·.1) := by
  obtain ⟨E, ρ2, rfl, h0, _, _⟩ := h
  have hl := congrArg List.length h0; simp only [List.length_map] at hl
  simp only [Verification.pop, List.length_append]; rw [show E.length + ρ2.length - ρ.length = E.length by omega, List.drop_left]; exact h0
omit [Verification.Lang] [JHost] in
theorem Keeps.under {u} (h : Keeps v ((x, u) :: ρ) ρ1) (hx : x ≠ v) : Keeps v ρ ρ1 := by
  obtain ⟨E, ρ2, rfl, h0, h1, h2⟩ := h
  cases ρ2 with
  | nil => cases h0
  | cons p ρ2 =>
    obtain ⟨y, u'⟩ := p
    simp only [List.map_cons, List.cons.injEq] at h0
    obtain ⟨rfl, h0⟩ := h0
    rw [look_cons_ne (Ne.symm hx), look_cons_ne (Ne.symm hx)] at h2
    exact ⟨E ++ [(y, u')], ρ2, by simp, h0, by simp only [List.map_append, List.mem_append, not_or]; exact ⟨h1, by simpa using Ne.symm hx⟩, h2⟩
omit [Verification.Lang] [JHost] in
theorem Keeps.path (h : Keeps v ρ ρ1) (hv : k.getLast? = some v) : look ρ1 k = look ρ k := by
  have : ∀ {k : List String}, k.getLast? = some v → look ρ1 k = look ρ k := by
    intro k; induction k with
    | nil => nofun
    | cons f k ih =>
      intro hk
      cases k with
      | nil => cases hk; exact h.val
      | cons g k => rw [List.getLast?_cons_cons] at hk; rw [look_cons (p := g :: k) nofun, look_cons (p := g :: k) nofun, ih hk]
  exact this hv

/-! ## Statements that are -/

omit [Verification.Lang] [JHost] in
theorem renameS_cons {s ss} : renameS k n v (s :: ss) = if (rename1 k n v s).2 then ((rename1 k n v s).1 :: (renameS k n v ss).1, (renameS k n v ss).2) else ((rename1 k n v s).1 :: ss, false) := by
  rw [renameS]; split <;> rename_i e <;> rw [e] <;> rfl
/-- The statements that are chosen are renamed, and of what `rename1` says it says so too. -/
theorem sel_rename (hl : ∀ x u, ρ.lookup x = some u → ρ'.lookup x = some u) (h : ρ'.lookup n = some w) (hk : look ρ k = some w) {s b} (hb : DSel K ρ s b) :
    DSel K ρ' (rename1 k n v s).1 (renameS k n v b).1 ∧ ((rename1 k n v s).2 = true → (renameS k n v b).2 = true ∨ leaves b = true) := by
  cases hb with
  | block => simp only [rename1]; exact ⟨.block, .inl⟩
  | @ifS _ q t a b hq =>
    simp only [rename1]
    refine ⟨?_, fun h => ?_⟩
    · have := DSel.ifS (a := (renameS k n v a).1) (b := (renameS k n v b).1) (rename_ev h hl hk hq); cases t <;> exact this
    · simp only [Bool.and_eq_true, Bool.or_eq_true] at h; cases t; exact h.2; exact h.1
  | @switch _ e s cs d he =>
    have key : ((renameC k n v cs).1.lookup s = (cs.lookup s).map fun b => (renameS k n v b).1) ∧ ∀ b, cs.lookup s = some b → (renameC k n v cs).2 = true → (renameS k n v b).2 = true ∨ leaves b = true := by
      clear he
      induction cs with
      | nil => exact ⟨rfl, nofun⟩
      | cons c cs ih =>
        obtain ⟨m, b⟩ := c
        simp only [renameC, List.lookup]
        split
        · exact ⟨rfl, fun b h h' => by cases h; simp only [Bool.and_eq_true, Bool.or_eq_true] at h'; exact h'.1⟩
        · exact ⟨ih.1, fun b h h' => ih.2 b h (Bool.and_eq_true_iff.1 h').2⟩
    simp only [rename1]
    refine ⟨?_, fun h => ?_⟩
    · have := DSel.switch (cs := (renameC k n v cs).1) (d := (renameS k n v d).1) (rename_ev h hl hk he)
      rw [key.1] at this; cases hc : cs.lookup s <;> rw [hc] at this <;> exact this
    · simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      cases hc : cs.lookup s with
      | none => exact h.2
      | some b => exact key.2 b hc h.1
theorem rename_ss (hv : k.getLast? = some v) {ρ ss o} : DSs K ρ ss o → ∀ {ρ'}, Ins n w m ρ ρ' → ρ.lookup n = none → Not n ss → look ρ k = some w →
    ∃ o', DSs K ρ' (renameS k n v ss).1 o' ∧ OIns n w m o o' ∧ Out.no n o ∧ ((renameS k n v ss).2 = true → ∀ ρ1, o = .next ρ1 → Keeps v ρ ρ1)
  | .nil, _, h, hn, _, _ => ⟨_, .nil, .next h, hn, fun _ _ e => by cases e; exact .refl⟩
  | .const (ρ := ρ) (x := x) (w := u) a b, _, h, hn, hs, hk => by
    have hx : x ≠ n := by rintro rfl; exact hs.1 (by simp [declared, declared1])
    have hn' : List.lookup n ((x, u) :: ρ) = none := by rw [look_cons_ne (Ne.symm hx)]; exact hn
    have a' := rename_ev h.this (h.more hn) hk a
    rw [renameS_cons]; simp only [rename1]
    by_cases hxv : x ≠ v
    · simp only [show (x != v) = true by simpa using hxv, ite_true]
      obtain ⟨o', c, d, e, f⟩ := rename_ss hv b (.cons hx h) hn' hs.tail (by rw [look_new (by rw [hv]; simpa using Ne.symm hxv)]; exact hk)
      exact ⟨o', .const a' c, d, e, fun h1 ρ1 h2 => (f h1 ρ1 h2).under hxv⟩
    · simp only [show (x != v) = false by simpa using hxv, Bool.false_eq_true, ite_false]
      obtain ⟨o', c, d, e⟩ := more_ss b (.cons hx h) hn' hs.tail
      exact ⟨o', .const a' c, d, e, nofun⟩
  | .decl (ρ := ρ) (x := x) b, _, h, hn, hs, hk => by
    have hx : x ≠ n := by rintro rfl; exact hs.1 (by simp [declared, declared1])
    have hn' : List.lookup n ((x, J.undef) :: ρ) = none := by rw [look_cons_ne (Ne.symm hx)]; exact hn
    rw [renameS_cons]; simp only [rename1]
    by_cases hxv : x ≠ v
    · simp only [show (x != v) = true by simpa using hxv, ite_true]
      obtain ⟨o', c, d, e, f⟩ := rename_ss hv b (.cons hx h) hn' hs.tail (by rw [look_new (by rw [hv]; simpa using Ne.symm hxv)]; exact hk)
      exact ⟨o', .decl c, d, e, fun h1 ρ1 h2 => (f h1 ρ1 h2).under hxv⟩
    · simp only [show (x != v) = false by simpa using hxv, Bool.false_eq_true, ite_false]
      obtain ⟨o', c, d, e⟩ := more_ss b (.cons hx h) hn' hs.tail
      exact ⟨o', .decl c, d, e, nofun⟩
  | .set (ρ := ρ) (x := x) (w := u) a b, _, h, hn, hs, hk => by
    have hx : x ≠ n := by rintro rfl; exact hs.2 (by simp [sets, sets1])
    have hn' : (ρ.set x u).lookup n = none := by rw [jset_look, ite_eq_right (Ne.symm hx)]; exact hn
    have a' := rename_ev h.this (h.more hn) hk a
    rw [renameS_cons]; simp only [rename1]
    by_cases hxv : x ≠ v
    · simp only [show (x != v) = true by simpa using hxv, ite_true]
      obtain ⟨o', c, d, e, f⟩ := rename_ss hv b (h.set hx) hn' hs.tail (by rw [look_set (by rw [hv]; simpa using Ne.symm hxv)]; exact hk)
      refine ⟨o', .set a' c, d, e, fun h1 ρ1 h2 => ?_⟩
      have k1 : Keeps v ρ (ρ.set x u) := ⟨[], _, rfl, jset_names, nofun, by rw [jset_look, ite_eq_right (Ne.symm hxv)]⟩
      exact k1.trans jset_names (f h1 ρ1 h2)
    · simp only [show (x != v) = false by simpa using hxv, Bool.false_eq_true, ite_false]
      obtain ⟨o', c, d, e⟩ := more_ss b (h.set hx) hn' hs.tail
      exact ⟨o', .set a' c, d, e, nofun⟩
  | .ret a, _, h, hn, _, hk => by
    rw [renameS_cons]; simp only [rename1]
    exact ⟨_, .ret (rename_ev h.this (h.more hn) hk a), .ret, trivial, nofun⟩
  | .cont, _, h, hn, _, _ => by rw [renameS_cons]; simp only [rename1]; exact ⟨_, .cont, .cont h, hn, nofun⟩
  | .subRet (s := s) a b, _, h, hn, hs, hk => by
    obtain ⟨s1, _⟩ := sel_rename (v := v) (h.more hn) h.this hk a
    obtain ⟨_, c, d, _⟩ := rename_ss hv b h hn (hs.sub a) hk
    cases d
    rw [renameS_cons]; by_cases hr : (rename1 k n v s).2 = true <;> simp only [hr, ite_true, Bool.false_eq_true, ite_false] <;> exact ⟨_, .subRet s1 c, .ret, trivial, nofun⟩
  | .subCont (s := s) a b, _, h, hn, hs, hk => by
    obtain ⟨s1, _⟩ := sel_rename (v := v) (h.more hn) h.this hk a
    obtain ⟨_, c, d, e, _⟩ := rename_ss hv b h hn (hs.sub a) hk
    cases d with | cont d =>
    rw [renameS_cons]; by_cases hr : (rename1 k n v s).2 = true <;> simp only [hr, ite_true, Bool.false_eq_true, ite_false] <;> exact ⟨_, .subCont s1 c, .cont (h.pop d), look_pop e, nofun⟩
  | .subNext (s := s) a b b', _, h, hn, hs, hk => by
    obtain ⟨s1, s2⟩ := sel_rename (v := v) (h.more hn) h.this hk a
    obtain ⟨_, c, d, e, f⟩ := rename_ss hv b h hn (hs.sub a) hk
    cases d with | next d =>
    rw [renameS_cons]; by_cases hr : (rename1 k n v s).2 = true <;> simp only [hr, ite_true, Bool.false_eq_true, ite_false]
    · have ke := f ((s2 hr).resolve_right fun hlv => absurd rfl (no_next b hlv)) _ rfl
      obtain ⟨o', c', d', e', f'⟩ := rename_ss hv b' (h.pop d) (look_pop e) hs.tail (by rw [ke.pop.path hv]; exact hk)
      exact ⟨o', .subNext s1 c c', d', e', fun h1 ρ1 h2 => ke.pop.trans ke.names (f' h1 ρ1 h2)⟩
    · obtain ⟨o', c', d', e'⟩ := more_ss b' (h.pop d) (look_pop e) hs.tail
      exact ⟨o', .subNext s1 c c', d', e', nofun⟩

/-! ## What they give values to -/

omit [Verification.Lang] [JHost] in
mutual
theorem rename_sets1 : ∀ s : JS, sets1 (rename1 k n v s).1 = sets1 s ∧ ∀ x, giving1 x (rename1 k n v s).1 = giving1 x s
  | .const .. | .decl .. | .set .. | .ret _ | .cont => ⟨rfl, fun _ => rfl⟩
  | .block b => by
    obtain ⟨a, b⟩ := rename_sets b
    exact ⟨by simp only [rename1, sets1, a], fun x => by simp only [rename1, giving1, b]⟩
  | .ifS q a b => by
    obtain ⟨a1, a2⟩ := rename_sets a; obtain ⟨b1, b2⟩ := rename_sets b
    exact ⟨by simp only [rename1, sets1, a1, b1], fun x => by simp only [rename1, giving1, a2, b2]⟩
  | .switch e cs d => by
    obtain ⟨a1, a2⟩ := rename_setsC cs; obtain ⟨b1, b2⟩ := rename_sets d
    exact ⟨by simp only [rename1, sets1, a1, b1], fun x => by simp only [rename1, giving1, a2, b2]⟩
theorem rename_sets : ∀ ss : List JS, sets (renameS k n v ss).1 = sets ss ∧ ∀ x, giving x (renameS k n v ss).1 = giving x ss
  | [] => ⟨rfl, fun _ => rfl⟩
  | s :: ss => by
    obtain ⟨a1, a2⟩ := rename_sets1 s; obtain ⟨b1, b2⟩ := rename_sets ss
    have e : ∀ {l : List JS}, (∀ x, giving x l = giving x ss) → l.isEmpty = ss.isEmpty → ∀ x, giving x ((rename1 k n v s).1 :: l) = giving x (s :: ss) := by
      intro l h1 h2 x
      cases l <;> cases ss <;> simp only [List.isEmpty_nil, List.isEmpty_cons] at h2 <;> first | (cases h2; done) | simp only [giving, a1, a2, h1]
    rw [renameS_cons]; split
    · exact ⟨by simp only [sets, a1, b1], e b2 (by cases ss with | nil => rfl | cons s ss => rw [renameS_cons]; split <;> rfl)⟩
    · exact ⟨by simp only [sets, a1], e (fun _ => rfl) rfl⟩
theorem rename_setsC : ∀ cs : List (String × List JS), setsC (renameC k n v cs).1 = setsC cs ∧ ∀ x, givingC x (renameC k n v cs).1 = givingC x cs
  | [] => ⟨rfl, fun _ => rfl⟩
  | (m, b) :: cs => by
    obtain ⟨a1, a2⟩ := rename_sets b; obtain ⟨b1, b2⟩ := rename_setsC cs
    exact ⟨by simp only [renameC, setsC, a1, b1], fun x => by simp only [renameC, givingC, a2, b2]⟩
end

/-! ## All -/

theorem looked_ev : ∀ {q : JE} {u}, DEv K ρ q u → ∀ p ∈ looked q, ∃ w, DEv K ρ p w
  | .isNull _, _, .isNull h, p, hp => by simp only [looked, List.mem_singleton] at hp; subst hp; exact ⟨_, h⟩
  | .eqs e _, _, .eqs h, p, hp => by
    unfold looked at hp; split at hp
    · rename_i e'; cases e'
    · rename_i e'; cases e'; cases h with | mem h => simp only [List.mem_singleton] at hp; subst hp; exact ⟨_, h⟩
    all_goals (first | (rename_i e'; cases e'; done) | (cases hp; done))
  | .not _, _, .not h, p, hp => looked_ev h p (by simpa only [looked] using hp)
  | .and _ _, _, .andF h, p, hp | .and _ _, _, .andT h _, p, hp => looked_ev h p (by simpa only [looked] using hp)
  | .or _ _, _, .orT h, p, hp | .or _ _, _, .orF h _, p, hp => looked_ev h p (by simpa only [looked] using hp)
  | .var _, _, _, _, hp | .big .., _, _, _, hp | .num .., _, _, _, hp | .ncmp .., _, _, _, hp | .str _, _, _, _, hp | .bool _, _, _, _, hp | .null, _, _, _, hp
  | .obj .., _, _, _, hp | .arr _, _, _, _, hp | .spread .., _, _, _, hp | .mem .., _, _, _, hp | .idx .., _, _, _, hp | .cond .., _, _, _, hp
  | .call .., _, _, _, hp | .prim .., _, _, _, hp | .host .., _, _, _, hp => by simp [looked] at hp
omit [Verification.Lang] [JHost] in
theorem root_key : ∀ {p : JE} {v k}, rootOf p = some v → key p = some k → k.getLast? = some v
  | .var x, _, _, h, h' => by cases h; cases h'; rfl
  | .mem e f, _, _, h, h' => by
    obtain ⟨q, a, rfl⟩ := Option.map_eq_some_iff.1 h'
    have := root_key (p := e) h a
    cases q with | nil => cases this | cons => rw [List.getLast?_cons_cons]; exact this
  | .idx e f, _, _, h, h' => by
    obtain ⟨q, a, rfl⟩ := Option.map_eq_some_iff.1 h'
    have := root_key (p := e) h a
    cases q with | nil => cases this | cons => rw [List.getLast?_cons_cons]; exact this

section
open Leanto.Backend.Body (Side Since At State Ends Ended BeforeOk)
variable {V β : Type} {L : Side V β}
omit [Verification.Lang] [JHost] in
/-- A path that has a value has it with `n` there as well. -/
theorem path_more (hi : Ins n w m ρ1 ρ1') (hn : ρ1.lookup n = none) {p u} (h : look ρ1 p = some u) : look ρ1' p = some u := by
  by_cases e : p.getLast? = some n
  · obtain ⟨x, e', hx⟩ := Flow.root_in h
    rw [e] at e'; cases e'
    exact absurd hx fun hx => by have := in_vnames.1 hx; rw [hn] at this; cases this
  · rw [← h]; exact look_root (x := n) (fun z hz => hi.look hz) e
omit [Verification.Lang] [JHost] in
/-- What has changed, told without `n`. -/
theorem since_less {S c0 ρ0 σ0 σ} (hl : ρ0.length ≤ ρ.length) (hn : n ∉ ρ0.map (·.1)) (hi : Ins n w ρ.length ρ1 ρ1') (hv : c0.vars.lookup n = none)
    (h : Since L S c0 ρ0 σ0 ρ1' σ) : Since L S c0 ρ0 σ0 ρ1 σ := by
  obtain ⟨A, B, e1, e2, hb⟩ := hi.split
  obtain ⟨E, e⟩ := h.ext
  have eB : ∃ F, B.map (·.1) = F ++ ρ0.map (·.1) := by
    rw [e2, List.map_append, List.map_cons, show A.map (·.1) ++ (n, w).1 :: B.map (·.1) = (A.map (·.1) ++ [n]) ++ B.map (·.1) by simp] at e
    rcases List.append_eq_append_iff.1 e with ⟨F, _, a⟩ | ⟨F, _, a⟩
    · exact ⟨F, a⟩
    · have := congrArg List.length a; simp only [List.length_append, List.length_map] at this
      obtain rfl : F = [] := List.length_eq_zero_iff.1 (by omega)
      exact ⟨[], by simpa using a.symm⟩
  obtain ⟨F, eB⟩ := eB
  have ne : ∀ x ∈ ρ0.map (·.1), x ≠ n := fun x hx e => hn (e ▸ hx)
  refine { h with
    ext := ⟨A.map (·.1) ++ F, by rw [e1, List.map_append, eB, List.append_assoc]⟩, once := ?_, same := fun x hx hs => by rw [← hi.look (ne x hx)]; exact h.same x hx hs
    vals := fun x y t w a b d => h.vals x y t w a b (by rw [hi.look (by rintro rfl; rw [hv] at a; cases a)]; exact d) }
  have := h.once
  rw [e2] at this; rw [e1]
  exact this.sublist (List.Sublist.map _ ((List.Sublist.refl A).append (List.sublist_cons_self _ _)))
theorem at_less {S c0 ρ0 σ0 c1 σ γ} (hl : ρ0.length ≤ ρ.length) (hn : n ∉ ρ0.map (·.1)) (hi : Ins n w ρ.length ρ1 ρ1') (hv : c0.vars.lookup n = none) (hn1 : ρ1.lookup n = none)
    (h : At L S c0 ρ0 σ0 c1 ρ1' σ γ) : At L S c0 ρ0 σ0 c1 ρ1 σ γ := by
  have s := since_less hl hn hi hv h.since
  have hs := h.state
  refine ⟨⟨{ hs with
    once := s.once, only := fun x hx => ?_, vars := fun x y t w a b d => ?_
    facts := fun p t k ns a w v d b => hs.facts p t k ns a w v d (path_more hi hn1 b)
    named := fun p t k ns a w d b => hs.named p t k ns a w d (path_more hi hn1 b)
    nots := fun p t k a w v d b => hs.nots p t k a w v d (path_more hi hn1 b) }, h.ghost.clear⟩, s, h.under, h.used⟩
  · have hx' : x ≠ n := fun e => by subst e; have := in_vnames.1 hx; rw [hn1] at this; cases this
    exact hs.only x (in_vnames.2 (by rw [hi.look hx']; exact in_vnames.1 hx))
  · exact hs.vars x y t w a b (hi.more hn1 x w d)
omit [Verification.Lang] [JHost] in
theorem parted_is {f : JE → Option Ty} {vars ss ss'} (h : parted f vars ss = some ss') : ∃ n t p k v s rest, ss = s :: rest ∧ ss' = .const n t p :: (renameS k n v (s :: rest)).1 := by
  cases ss with
  | nil => cases h
  | cons s rest =>
    simp only [parted, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨p, _, v, _, k, _, t, _, h⟩ := h
    split at h
    · cases h
    · cases h; exact ⟨_, _, _, _, _, _, _, rfl, rfl⟩
/-- **What `parted` gives does what the statements do that it was given.** -/
theorem parted_ok {ty : Tree.Cx β → JE → Option Ty} : BeforeOk L K (fun c ss => parted (ty c) (c.vars.map (·.1) ++ c.unset) ss) where
  nil _ := rfl
  sets := by
    intro c ss ss' h
    obtain ⟨n, t, p, k, v, s, rest, rfl, rfl⟩ := parted_is h
    simp only [sets, sets1, List.nil_append, (rename_sets (k := k) (n := n) (v := v) (s :: rest)).1]
  does := by
    intro T S c0 ρ0 σ0 c ρ σ γ last _ Q o ss ss' h hA hd E
    have hs := hA.state

    cases ss with
    | nil => cases h
    | cons s rest =>
      simp only [parted, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨p, hp, v, hv, k, hk, t, _, h⟩ := h
      split at h
      · cases h
      rename_i hno
      simp only [Option.some.injEq] at h; subst h
      generalize hn : nameOf _ k t = n at hno ⊢
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, List.contains_eq_mem, decide_eq_false_iff_not] at hno
      obtain ⟨⟨n1, n2⟩, n3⟩ := hno
      rw [List.mem_append, not_or] at n1
      have hv0 : c.vars.lookup n = none := look_none n1.1
      have hnρ : n ∉ ρ.map (·.1) := fun h => (Bool.or_eq_true_iff.1 (hs.only n h)).elim (fun h => n1.1 (in_vnames.2 h)) fun h => n1.2 (List.contains_iff_mem.1 h)
      have hm := List.mem_of_find?_eq_some hp
      have hw : ∃ w, DEv K ρ p w := by
        split at hm
        · obtain ⟨_, _, hsel, _, _⟩ := sub_inv (by exact trivial) hd
          cases hsel with | ifS hq => exact looked_ev hq p hm
        · obtain ⟨_, _, hsel, _, _⟩ := sub_inv (by exact trivial) hd
          cases hsel with | switch hq => cases hq with | mem hq => simp only [List.mem_singleton] at hm; subst hm; exact ⟨_, hq⟩
        · cases hm
      obtain ⟨w, hw⟩ := hw
      obtain ⟨o', a, b, hno', _⟩ := rename_ss (n := n) (w := w) (m := ρ.length) (root_key hv hk) hd (.here rfl) (look_none hnρ) ⟨n2, n3⟩ (key_look hw hk).2
      refine ⟨o', .const hw a, ?_⟩
      have eG : ∀ x, giving x (JS.const n t p :: (renameS k n v (s :: rest)).1) = giving x (s :: rest) := by
        intro x
        have : ∃ s' r', (renameS k n v (s :: rest)).1 = s' :: r' := by rw [renameS_cons]; split <;> exact ⟨_, _, rfl⟩
        obtain ⟨s', r', e⟩ := this
        rw [← (rename_sets (k := k) (n := n) (v := v) (s :: rest)).2 x, e]; simp [giving, sets1]
      have hl : ρ0.length ≤ ρ.length := by obtain ⟨E, e⟩ := hA.since.ext; have := congrArg List.length e; simp at this; omega
      have hn0 : n ∉ ρ0.map (·.1) := fun h => hnρ (hA.since.vars_mem h)
      have hc0 : c0.vars.lookup n = none := by
        cases e : c0.vars.lookup n with
        | none => rfl
        | some q => rw [hA.under.vars _ _ e] at hv0; cases hv0
      cases b with
      | ret => exact E
      | cont hi => exact fun σ1 h1 => E σ1 (since_less hl hn0 hi hc0 h1)
      | next hi =>
        refine ⟨fun c1 b1 σ1 γ1 h1 hB hf he => E.1 c1 b1 σ1 γ1 h1 (at_less hl hn0 hi hc0 hno' hB) hf ⟨he.under, fun z hz => he.gave z ((eG z).trans hz), fun x t ht => (eG x).symm.trans (he.still x t ht)⟩, ?_⟩
        exact fun x t v w σ1 h1 h2 h3 h4 _ => E.2 x t v w σ1 h1 (fun u hu => h2 u (hi.more hno' x u hu)) h3 (since_less hl hn0 hi hc0 h4) (by simp)

end
end Leanto.Backend.Python.Parts
