import Leanto.Backend.Dyn.ExprProof
/-!
# Values by their types

What the values of a type are, in the proved tree and in the code; and lists, which are pairs of a head and a tail.
-/
namespace Leanto.Backend.Dyn.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Check.Read hiding Lang
open Leanto.Backend.Tree Leanto.Backend.Dyn

variable [Hold] {W : W} {t : Ty} {d : Data} {w : J} {v : Val} {c : Cx}

omit [Hold] in
theorem no_null (h : ∀ l, t ≠ .data l) : W.nullable t = false ∧ W.data t = none := by
  have : W.data t = none := by unfold Dyn.W.data; split; exact absurd rfl (h _); rfl
  exact ⟨by simp [Dyn.W.nullable, this], this⟩
theorem same_nat (h : Same W .nat w v) : ∃ n : Nat, w = .big n ∧ v = .int n := by
  have := no_null (W := W) (t := .nat) nofun
  cases h <;> first | exact ⟨_, rfl, rfl⟩ | simp_all
theorem same_int (h : Same W .int w v) : ∃ i, w = .big i ∧ v = .int i := by
  have := no_null (W := W) (t := .int) nofun
  cases h <;> first | exact ⟨_, rfl, rfl⟩ | simp_all
theorem same_str (h : Same W .str w v) : ∃ s, w = .str s ∧ v = .str s := by
  have := no_null (W := W) (t := .str) nofun
  cases h <;> first | exact ⟨_, rfl, rfl⟩ | simp_all
theorem same_chr (h : Same W .char w v) : ∃ n : Nat, n.isValidChar ∧ w = .num n ∧ v = Hold.chr n := by
  have := no_null (W := W) (t := .char) nofun
  cases h <;> first | exact ⟨_, by assumption, rfl, rfl⟩ | simp_all
theorem same_u {k} (h : Same W (.u k) w v) : ∃ n, n < 2 ^ k ∧ w = .num n ∧ v = Hold.u k n := by
  have := no_null (W := W) (t := .u k) nofun
  cases h <;> first | exact ⟨_, by assumption, rfl, rfl⟩ | simp_all
/-- Values of one type. -/
def Alls (W : Dyn.W) (u : Ty) (js : List J) (vs : List Val) : Prop := SameL W (List.replicate js.length u) js vs
theorem same_arr {u} (h : Same W (.arr u) w v) : ∃ js vs, w = .arr js ∧ v = .tup vs ∧ Alls W u js vs := by
  have := no_null (W := W) (t := .arr u) nofun
  cases h <;> first | exact ⟨_, _, rfl, rfl, by assumption⟩ | simp_all
theorem Alls.nil {u} : Alls W u [] [] := SameL.nil
theorem Alls.cons {u j js v vs} (h : Same W u j v) (hs : Alls W u js vs) : Alls W u (j :: js) (v :: vs) := SameL.cons h hs
theorem Alls.ind {u} {P : List J → List Val → Prop} (h0 : P [] []) (h1 : ∀ {j js v vs}, Same W u j v → Alls W u js vs → P js vs → P (j :: js) (v :: vs)) :
    ∀ {js vs}, Alls W u js vs → P js vs
  | [], _, h => by cases h; exact h0
  | _ :: _, _, h => by cases h with | cons a b => exact h1 a b (Alls.ind h0 h1 b)
theorem Alls.length {u js vs} (h : Alls W u js vs) : js.length = vs.length := (SameL.length h).2
theorem Alls.append {u js vs js' vs'} (h : Alls W u js vs) (h' : Alls W u js' vs') : Alls W u (js ++ js') (vs ++ vs') :=
  Alls.ind (P := fun js vs => Alls W u (js ++ js') (vs ++ vs')) h' (fun a _ b => .cons a b) h
theorem Alls.reverse {u js vs} (h : Alls W u js vs) : Alls W u js.reverse vs.reverse :=
  Alls.ind (P := fun js vs => Alls W u js.reverse vs.reverse) .nil (fun a _ b => by
    rw [List.reverse_cons, List.reverse_cons]; exact b.append (.cons a .nil)) h
theorem Alls.drop {u} : ∀ {js vs} (n : Nat), Alls W u js vs → Alls W u (js.drop n) (vs.drop n)
  | _, _, 0, h => h
  | [], _, _ + 1, h => by cases h; exact .nil
  | _ :: _, _, n + 1, h => by cases h with | cons a b => exact Alls.drop n b
theorem Alls.take {u} : ∀ {js vs} (n : Nat), Alls W u js vs → Alls W u (js.take n) (vs.take n)
  | _, _, 0, _ => .nil
  | [], _, _ + 1, h => by cases h; exact .nil
  | _ :: _, _, n + 1, h => by cases h with | cons a b => exact .cons a (Alls.take n b)
theorem Alls.set {u j v} (hj : Same W u j v) : ∀ {js vs} (n : Nat), Alls W u js vs → Alls W u (js.set n j) (vs.set n v)
  | [], _, _, h => by cases h; exact .nil
  | _ :: _, _, 0, h => by cases h with | cons a b => exact .cons hj b
  | _ :: _, _, n + 1, h => by cases h with | cons a b => exact .cons a (Alls.set hj n b)
theorem Alls.get {u js vs} (h : Alls W u js vs) {i : Nat} {j} (hi : js[i]? = some j) : ∃ v, vs[i]? = some v ∧ Same W u j v := by
  have hl := (List.getElem?_eq_some_iff.1 hi).1
  obtain ⟨j', v, h1, h2, h3⟩ := sameL_get h (i := i) (t := u) (by simp [hl])
  rw [hi] at h1; cases h1; exact ⟨v, h2, h3⟩


/-- What is a number is held as one, whatever type it is of. -/
theorem same_num {n} (h : Same W t w v) (e : w = .num n) : v = Hold.chr n ∨ ∃ k, v = Hold.u k n := by
  revert e
  refine Same.rec (motive_1 := fun _ w v _ => w = .num n → v = Hold.chr n ∨ ∃ k, v = Hold.u k n) (motive_2 := fun _ _ _ _ => True) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ trivial (by intros; trivial) h
  all_goals intros
  all_goals first
    | contradiction
    | (rename_i ih e; exact ih e)
    | (rename_i e; cases e; first | exact .inl rfl | exact .inr ⟨_, rfl⟩)
theorem same_word {s} (h : Same W t w v) (e : w = .str s) : v = .str s ∨ ∃ b, v = Hold.enum b (W.word s) := by
  revert e
  refine Same.rec (motive_1 := fun _ w v _ => w = .str s → v = .str s ∨ ∃ b, v = Hold.enum b (W.word s)) (motive_2 := fun _ _ _ _ => True) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ trivial (by intros; trivial) h
  all_goals intros
  all_goals first
    | contradiction
    | (rename_i ih e; exact ih e)
    | (rename_i e; cases e; first | exact .inl rfl | exact .inr ⟨_, rfl⟩)

/-! ## Lists -/

/-- The list of `vs`, and then `r`. -/
def ofItems (vs : List Val) (r : Val := .nil) : Val := vs.foldr Hold.cons r
omit [Hold] in
/-- What a list's type is. -/
theorem elem_of (hc : c.w = W) (hW : W.okTypes = true) {u} (h : elemOf c t = some u) :
    ∃ d n k, W.data t = some d ∧ d.ctors = [n, (k, [("head", u), ("tail", t)])] ∧ d.kind = .list := by
  simp only [Backend.Tree.elemOf, Option.bind_eq_bind, Option.bind_eq_some_iff, data_w hc] at h
  obtain ⟨d, hd, h⟩ := h
  split at h <;> try cases h
  rename_i hk; simp only [Bool.or_eq_true, beq_iff_eq] at hk
  have hk : d.kind = .list := hk.resolve_right fun e => (W.fine hW hd).chars e
  obtain ⟨_, n, k, u', hc'⟩ := (W.fine hW hd).list hk
  rw [hc'] at h; simp at h; subst h
  exact ⟨d, _, k, hd, hc', hk⟩
theorem list_of {n k u js vs r l} (hd : W.data t = some d) (hk : d.kind = .list) (hc : d.ctors = [n, (k, [("head", u), ("tail", t)])])
    (h : Alls W u js vs) (hr : Same W t l r) : Same W t (js.foldr (fun h t => .obj [("head", h), ("tail", t)]) l) (ofItems vs r) :=
  Alls.ind (P := fun js vs => Same W t (js.foldr (fun h t => .obj [("head", h), ("tail", t)]) l) (ofItems vs r)) hr (fun a _ b => .cons hd hk hc a b) h
theorem null_list (hW : W.okTypes = true) (hd : W.data t = some d) (hk : d.kind = .list) : Same W t .null .nil := .null ((nullable_iff hd).2 (.inl ((W.fine hW hd).list hk).1))
theorem list_each (hW : W.okTypes = true) {n k u} (hd : W.data t = some d) (hk : d.kind = .list) (hc : d.ctors = [n, (k, [("head", u), ("tail", t)])]) :
    ∀ {w v}, Same W t w v → ∃ js vs, w.list? = some js ∧ v = ofItems vs ∧ Alls W u js vs := by
  intro w v h
  generalize hs : sizeOf w = m
  induction m using Nat.strongRecOn generalizing w v with
  | _ m ih =>
    rcases same_list hW h hd hk with ⟨rfl, rfl⟩ | ⟨_, _, _, _, a, _, _, hc', rfl, rfl, h1, h2⟩
    · exact ⟨[], [], rfl, rfl, .nil⟩
    · rw [hc] at hc'; simp at hc'; obtain ⟨_, _, rfl⟩ := hc'
      obtain ⟨js, vs, e1, rfl, b⟩ := ih _ (by subst hs; simp; omega) h2 rfl
      exact ⟨_, a :: vs, by simp [J.list?, e1], rfl, .cons h1 b⟩
omit [Hold] in
theorem nums_of : ∀ cs : List Nat, J.nums? (cs.map .num) = some cs
  | [] => rfl
  | c :: cs => by simp [J.nums?, nums_of cs]
theorem alls_chars : ∀ {cs : List Nat}, (∀ a ∈ cs, Nat.isValidChar a) → Alls W .char (cs.map .num) (cs.map Hold.chr)
  | [], _ => .nil
  | c :: cs, h => .cons (.chr (h c (by simp))) (alls_chars fun a ha => h a (by simp [ha]))
theorem chars_alls {js vs} (h : Alls W .char js vs) : ∃ cs : List Nat, js = cs.map .num ∧ vs = cs.map Hold.chr ∧ ∀ a ∈ cs, Nat.isValidChar a :=
  Alls.ind (P := fun js vs => ∃ cs : List Nat, js = cs.map .num ∧ vs = cs.map Hold.chr ∧ ∀ a ∈ cs, Nat.isValidChar a) ⟨[], rfl, rfl, by simp⟩
    (fun h _ ⟨cs, e1, e2, e3⟩ => by
      obtain ⟨n, hn, rfl, rfl⟩ := same_chr h
      refine ⟨n :: cs, by simp [e1], by simp [e2], fun a ha => ?_⟩
      rcases List.mem_cons.1 ha with rfl | ha
      · exact hn
      · exact e3 a ha) h

/-! ## Objects with other values for some of their fields -/

section
variable [Dy] {M : Module} {σ : Env}
/-- What `new` has for the field `f`, in both, if it has any. -/
def New (W : Dyn.W) (M : Module) (σ : Env) (xs : List (String × X)) (ws : List (String × J)) (f : String) (u : Ty) : Prop :=
  xs.lookup f = none ∧ ws.lookup f = none ∨ ∃ x w v, xs.lookup f = some x ∧ ws.lookup f = some w ∧ Evals M σ x v ∧ Same W u w v
theorem news_ok {ts : List (String × Ty)} : ∀ {fs : List String} {us xs ws vs}, fs.mapM (List.lookup · ts) = some us → Each M σ xs vs → SameL W us ws vs →
    ∀ {f u}, ts.lookup f = some u → New W M σ (fs.zip xs) (fs.zip ws) f u
  | [], _, _, _, _, _, _, _, _, _, _ => .inl ⟨rfl, rfl⟩
  | g :: fs, us, xs, ws, vs, h, hx, hs, f, u, hf => by
    rw [List.mapM_cons] at h
    obtain ⟨u0, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨us', h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    cases hs with | cons s1 s2 =>
    cases hx with | cons e1 e2 =>
    simp only [New, List.zip_cons_cons]
    by_cases e : f = g
    · subst e; rw [hf] at h1; cases h1
      exact .inr ⟨_, _, _, look_cons_eq, look_cons_eq, e1, s1⟩
    · rw [look_cons_ne e, look_cons_ne e]; exact news_ok h2 e2 s2 hf
/-- The values of all fields: `ps f` gives the old one of `f`. -/
theorem copied {g : String → String} {ps : String → X} {nx nw} : ∀ {ts : List (String × Ty)} {js vs}, SameL W (ts.map (·.2)) js vs → (ts.map (g ·.1)).Nodup →
    (∀ f u, (f, u) ∈ ts → New W M σ nx nw f u) → (∀ f u v, (f, u) ∈ ts → ((ts.map (g ·.1)).zip vs).lookup (g f) = some v → Evals M σ (ps f) v) →
    ∃ js' vs', Each M σ (ts.map fun p => (nx.lookup p.1).getD (ps p.1)) vs' ∧ SameL W (ts.map (·.2)) js' vs' ∧ override ((ts.map (·.1)).zip js) nw = (ts.map (·.1)).zip js'
  | [], _, _, .nil, _, _, _ => ⟨[], [], .nil, .nil, rfl⟩
  | (f, u) :: ts, _, _, .cons (j := j) (v := v) h1 h2, hn, hb, hp => by
    simp only [List.map_cons, List.nodup_cons] at hn
    obtain ⟨js', vs', a, b, c⟩ := copied (g := g) (ps := ps) h2 hn.2 (fun f u hm => hb f u (.tail _ hm)) (fun f' u' v' hm hl => hp f' u' v' (.tail _ hm) (by
      simp only [List.map_cons, List.zip_cons_cons]
      rw [look_cons_ne (by intro e; exact hn.1 (e ▸ List.mem_map_of_mem (f := (g ·.1)) hm))]; exact hl))
    rcases hb f u (.head _) with ⟨e1, e2⟩ | ⟨x, w, v', e1, e2, e3, h⟩
    · refine ⟨j :: js', v :: vs', ?_, .cons h1 b, ?_⟩
      · simp only [List.map_cons, e1, Option.getD_none]
        exact .cons (hp f u v (.head _) (by simp only [List.map_cons, List.zip_cons_cons]; exact look_cons_eq)) a
      · simp only [override, List.map_cons, List.zip_cons_cons, e2, Option.getD_none] at c ⊢; rw [c]
    · refine ⟨w :: js', v' :: vs', ?_, .cons h b, ?_⟩
      · simp only [List.map_cons, e1, Option.getD_some]; exact .cons e3 a
      · simp only [override, List.map_cons, List.zip_cons_cons, e2, Option.getD_some] at c ⊢; rw [c]
end
omit [Hold] in
theorem nodup_inj {α β} {g : α → β} : ∀ {l : List α} {a b}, (l.map g).Nodup → a ∈ l → b ∈ l → g a = g b → a = b
  | x :: l, a, b, hn, ha, hb, h => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
    rcases List.mem_cons.1 ha with e1 | ha' <;> rcases List.mem_cons.1 hb with e2 | hb'
    · rw [e1, e2]
    · subst e1; exact absurd h.symm (hn.1 _ hb')
    · subst e2; exact absurd h (hn.1 _ ha')
    · exact nodup_inj hn.2 ha' hb' h
omit [Hold] in
/-- The classes of a union have names of their own. -/
theorem ctor_names (F : Fine W t d) {k k'} (h : k ∈ d.ctors.map (·.1)) (h' : k' ∈ d.ctors.map (·.1)) : (W.ctor d k == W.ctor d k') = decide (k = k') := by
  by_cases e : k = k'
  · simp [e]
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h; obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h'
    simp only [e, decide_false, beq_eq_false_iff_ne]
    intro h; exact e (congrArg (·.1) (nodup_inj F.classes ha hb h))
omit [Hold] in
/-- What two constructors that hold nothing are written as tells them apart. -/
theorem enum_inj (hW : W.okTypes = true) (hd : W.data t = some d) (hs : d.shape = .enum) {a b} (ha : a ∈ d.ctors.map (·.1)) (hb : b ∈ d.ctors.map (·.1)) (h : W.word a = W.word b) : a = b := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha; obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
  exact congrArg (·.1) (nodup_inj ((W.fine hW hd).words hs) hp hq h)
/-- Two strings, or constructors that hold nothing, of one type: what they are held as is one where they are. -/
theorem same_strs (hW : W.okTypes = true) {a b v v'} (h : Same W t (.str a) v) (h' : Same W t (.str b) v') :
    (v = .str a ∧ v' = .str b) ∨ ∃ n, v = Hold.enum n (W.word a) ∧ v' = Hold.enum n (W.word b) ∧ (W.word a = W.word b → a = b) := by
  generalize e : J.str a = w at h
  revert e v'
  refine Same.rec (motive_1 := fun t w v _ => ∀ {v'}, Same W t (.str b) v' → J.str a = w → (v = .str a ∧ v' = .str b) ∨ ∃ n, v = Hold.enum n (W.word a) ∧ v' = Hold.enum n (W.word b) ∧ (W.word a = W.word b → a = b))
    (motive_2 := fun _ _ _ _ => True) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ trivial (by intros; trivial) h
  case refine_2 =>
    intro t d n k f u w v hd hs hc _ _ ih v' h' e
    rcases same_opt hW h' hd hs hc with ⟨e, _⟩ | ⟨_, h'⟩
    · cases e
    · exact ih h' e
  case refine_5 =>
    intro s v' h' e; cases e
    obtain ⟨_, e, rfl⟩ := same_str h'; cases e; exact .inl ⟨rfl, rfl⟩
  case refine_14 =>
    intro t d s hd hs hm v' h' e; cases e
    obtain ⟨_, hm', e, rfl⟩ := same_enum hW h' hd hs; cases e
    exact .inr ⟨_, rfl, rfl, enum_inj hW hd hs hm hm'⟩
  all_goals intros; contradiction
end Leanto.Backend.Dyn.Tree
