import Leanto.Backend.Go.GoSame
/-!
# What the values of a type look like

`W.ok` is what the proofs ask of a module's types, for the kernel to work out: names that differ, and constructors as each kind of
type has them. Then what a value of each kind of type is, in the proved tree and in Go.
-/
namespace Leanto.Backend.Go.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Tree
open RuntimeGo
open Check.Read Model

/-- A structure's name that means a structure of its own: the runtime's types, and slices, are made otherwise. -/
def isOwn (t : String) : Bool :=
  !(["rt.Chars", "rt.Nat", "rt.Int", "rt.List", "rt.Pair", "true", "false", "nil"].contains t) && !['[', ']'].isPrefixOf t.toList
/-- The type that `l` names. -/
def W.okData (W : W) (l : String) (d : Data) : Bool :=
  (l == "Bool") == (d.shape == .bool) && (l != "Bool" || d.kind == .bool) &&
  decide (d.ctors.map (·.1)).Nodup && decide (d.ctors.map (W.ctor d ·.1)).Nodup &&
  (d.ctors.all fun (_, fs) => decide (fs.map (·.1)).Nodup && decide (fs.map (W.field ·.1)).Nodup && !(fs.map (·.1)).contains "tag") &&
  (d.shape == .nul) == (d.kind == .opt || d.kind == .list || d.kind == .map || d.kind == .chars) &&
  match d.kind with
  | .opt => match d.ctors with | [(_, []), (_, [_])] => true | _ => false
  | .list => match d.ctors with | [(_, []), (_, [(h, _), (t, u)])] => h == "head" && t == "tail" && decide (u = .data l) | _ => false
  | .chars => match d.ctors with | [(_, []), (_, [(h, u'), (t, u)])] => h == "head" && t == "tail" && decide (u' = .char) && decide (u = .data l) | _ => false
  | .map => match d.ctors with | [(_, []), _] => isOwn d.base | _ => false
  | _ => match d.shape with
    | .bool => true
    | .pair => match d.ctors with | [(_, [_, _])] => true | _ => false
    | .struct => match d.ctors with | [_] => isOwn d.base | _ => false
    | .enum => d.ctors.all fun (k, fs) => fs.isEmpty && isOwn (W.ctor d k)
    | .union => d.ctors.all fun (k, _) => isOwn (W.ctor d k)
    | .opt | .nul => false
def W.ok (W : W) : Bool := W.field "head" == "Head" && W.field "tail" == "Tail" && W.types.all fun (l, d) => W.okData l d
/-- The names, besides those of the file, that code uses: no variable has one. -/
def builtins : List String :=
  ["uint8", "uint16", "uint32", "uint64", "rune"] ++ (["NatOf", "IntOf", "NatFromString", "IntFromString", "Same", "Some", "HostStr", "HostChar", "StrChars",
    "StrOfChars", "CharOfNat", "Len", "SetAt", "Push", "Append", "Slice", "OfList", "SliceOfChars", "ToList", "CharsOf", "Cons", "ConsChar", "PairOf",
    "Reverse", "ReverseOnto", "ReverseChars", "ReverseCharsOnto", "StrLt"].map ("rt." ++ ·))
/-- Names that no variable has. -/
def W.reserved (W : W) : List String :=
  ["true", "false", "nil", "_"] ++ builtins ++ W.fns.map (·.2) ++ W.types.flatMap fun (_, d) => if d.shape == .enum then d.ctors.map (W.ctor d ·.1) else []

theorem lookup_mem {α} : ∀ {l : List (String × α)} {k a}, l.lookup k = some a → (k, a) ∈ l
  | (k', b) :: l, k, a, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i e; cases h; rw [eq_of_beq e]; exact .head _
    · exact .tail _ (lookup_mem h)
theorem lookup_of_mem {α} : ∀ {l : List (String × α)} {k a}, (l.map (·.1)).Nodup → (k, a) ∈ l → l.lookup k = some a
  | (k', b) :: l, k, a, hn, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 h with e | hm
    · cases e; simp [List.lookup]
    · have : (k == k') = false := by
        simp only [beq_eq_false_iff_ne]; rintro rfl; exact hn.1 (List.mem_map.2 ⟨(k, a), hm, rfl⟩)
      simp only [List.lookup, this]; exact lookup_of_mem hn.2 hm

/-- What `W.ok` says of a type. -/
structure Fine (W : W) (t : Ty) (d : Data) : Prop where
  ctors : (d.ctors.map (·.1)).Nodup
  variants : (d.ctors.map (W.ctor d ·.1)).Nodup
  names : ∀ k fs, (k, fs) ∈ d.ctors → (fs.map (·.1)).Nodup ∧ (fs.map (W.field ·.1)).Nodup ∧ "tag" ∉ fs.map (·.1)
  opt : d.kind = .opt → ∃ n k f u, d.ctors = [(n, []), (k, [(f, u)])]
  list : d.kind = .list → ∃ n k u, d.ctors = [(n, []), (k, [("head", u), ("tail", t)])]
  chars : d.kind = .chars → ∃ n k, d.ctors = [(n, []), (k, [("head", .char), ("tail", t)])]
  map : d.kind = .map → isOwn d.base = true ∧ ∃ n k fs, d.ctors = [(n, []), (k, fs)]
  bool : t = boolTy → d.shape = .bool ∧ plain d
  pair : plain d → d.shape = .pair → ∃ k a b, d.ctors = [(k, [a, b])]
  struct : plain d → d.shape = .struct → isOwn d.base = true ∧ ∃ k fs, d.ctors = [(k, fs)]
  own : plain d → d.shape = .enum ∨ d.shape = .union → ∀ k ∈ d.ctors.map (·.1), isOwn (W.ctor d k) = true
  enum : plain d → d.shape = .enum → ∀ k fs, (k, fs) ∈ d.ctors → fs = []
  shape : d.shape = .nul ↔ d.kind = .opt ∨ d.kind = .list ∨ d.kind = .map ∨ d.kind = .chars

theorem W.fine {W : Tree.W} (h : W.ok = true) {t d} (hd : W.data t = some d) : Fine W t d := by
  unfold Tree.W.data at hd; split at hd <;> try cases hd
  rename_i l
  have hm := lookup_mem hd
  simp only [Tree.W.ok, Bool.and_eq_true] at h
  have h := List.all_eq_true.1 h.2 _ hm
  simp only [Tree.W.okData, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  have hs : d.shape = .nul ↔ d.kind = .opt ∨ d.kind = .list ∨ d.kind = .map ∨ d.kind = .chars := by
    cases e : d.shape <;> cases e' : d.kind <;> simp [e, e'] at h6 ⊢ <;> revert h6 <;> decide
  refine ⟨h3, h4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hs⟩
  · intro k fs hm
    have := List.all_eq_true.1 h5 _ hm
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  · intro hk; rw [hk] at h7; dsimp only at h7
    split at h7
    · rename_i e; exact ⟨_, _, _, _, e⟩
    · cases h7
  · intro hk; rw [hk] at h7; dsimp only at h7
    split at h7
    · rename_i e
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h7
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h7; exact ⟨_, _, _, e⟩
    · cases h7
  · intro hk; rw [hk] at h7; dsimp only at h7
    split at h7
    · rename_i e
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h7
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h7; exact ⟨_, _, e⟩
    · cases h7
  · intro hk; rw [hk] at h7; dsimp only at h7
    split at h7
    · rename_i e; exact ⟨h7, _, _, _, e⟩
    · cases h7
  · intro e; cases e
    simp only [beq_self_eq_true, bne_self_eq_false, Bool.false_or, beq_iff_eq] at h1 h2
    refine ⟨beq_iff_eq.1 h1.symm, ?_⟩
    simp [plain, h2]
  all_goals
    intro hp hs'
    have hc : d.kind ≠ .chars := fun e => by have := hs.2 (.inr (.inr (.inr e))); simp_all
  · split at h7 <;> try (rename_i e; first | exact absurd e hp.1 | exact absurd e hp.2.1 | exact absurd e hp.2.2 | exact absurd e hc)
    rw [hs'] at h7; dsimp only at h7; split at h7
    · rename_i e; exact ⟨_, _, _, e⟩
    · cases h7
  · split at h7 <;> try (rename_i e; first | exact absurd e hp.1 | exact absurd e hp.2.1 | exact absurd e hp.2.2 | exact absurd e hc)
    rw [hs'] at h7; dsimp only at h7; split at h7
    · rename_i e; exact ⟨h7, _, _, e⟩
    · cases h7
  · split at h7 <;> try (rename_i e; first | exact absurd e hp.1 | exact absurd e hp.2.1 | exact absurd e hp.2.2 | exact absurd e hc)
    intro k hk
    obtain ⟨⟨k, fs⟩, hm, rfl⟩ := List.mem_map.1 hk
    rcases hs' with e | e <;> rw [e] at h7 <;> have := List.all_eq_true.1 h7 _ hm <;> simp_all
  · split at h7 <;> try (rename_i e; first | exact absurd e hp.1 | exact absurd e hp.2.1 | exact absurd e hp.2.2 | exact absurd e hc)
    intro k fs hk
    rw [hs'] at h7
    have := List.all_eq_true.1 h7 _ hk; simp at this; exact this.1

/-! ## Fields -/

section
variable {W : Tree.W}
theorem SameL.length : ∀ {ts js vs}, SameL W ts js vs → ts.length = js.length ∧ js.length = vs.length
  | _, _, _, .nil => ⟨rfl, rfl⟩
  | _, _, _, .cons _ h => by have := SameL.length h; simp [this]
theorem sameL_get : ∀ {ts js vs}, SameL W ts js vs → ∀ {i : Nat} {t}, ts[i]? = some t → ∃ j v, js[i]? = some j ∧ vs[i]? = some v ∧ Same W t j v
  | _, _, _, .nil, _, _, h => by simp at h
  | _, _, _, .cons h _, 0, _, e => by simp at e; subst e; exact ⟨_, _, rfl, rfl, h⟩
  | _, _, _, .cons _ h, i + 1, _, e => by simpa using sameL_get h (by simpa using e)
/-- A field of a type is one of the value. (`g`: what Go calls it.) -/
theorem field_get {g : String → String} : ∀ {fs : List (String × Ty)} {js vs}, SameL W (fs.map (·.2)) js vs → (fs.map (·.1)).Nodup → (fs.map (g ·.1)).Nodup →
    ∀ {f u}, fs.lookup f = some u → ∃ j v, ((fs.map (·.1)).zip js).lookup f = some j ∧ ((fs.map (g ·.1)).zip vs).lookup (g f) = some v ∧ Same W u j v
  | [], _, _, _, _, _, _, _, h => by cases h
  | (f', u') :: fs, _, _, .cons h hs, hn, hg, f, u, hf => by
    simp only [List.map_cons, List.nodup_cons] at hn hg
    simp only [List.lookup] at hf
    split at hf
    · rename_i e; cases hf; have e := eq_of_beq e; subst e
      exact ⟨_, _, by simp [List.lookup], by simp [List.lookup], h⟩
    · rename_i e
      have hm := lookup_mem hf
      have e' : (g f == g f') = false := by
        simp only [beq_eq_false_iff_ne]; intro e; exact hg.1 (e ▸ List.mem_map_of_mem (f := (g ·.1)) hm)
      obtain ⟨j, v, h1, h2, h3⟩ := field_get hs hn.2 hg.2 hf
      exact ⟨j, v, by simp only [List.map_cons, List.zip_cons_cons, List.lookup, e]; exact h1,
        by simp only [List.map_cons, List.zip_cons_cons, List.lookup, e']; exact h2, h3⟩
theorem zip_none {α} {fs : List String} {xs : List α} {f} (h : f ∉ fs) : (fs.zip xs).lookup f = none := by
  rw [List.lookup_eq_none_iff]; intro p hp
  exact bne_iff_ne.2 fun e => h (by rw [e]; exact (List.of_mem_zip (a := p.1) (b := p.2) hp).1)

/-! ## The values of each kind of type -/

variable {t : Ty} {d : Data} {w : J} {v : Val}
theorem same_opt (hW : W.ok = true) (h : Same W t w v) (hd : W.data t = some d) (hk : d.kind = .opt) :
    (w = .null ∧ v = .nil) ∨ ∃ n k f u j u', d.ctors = [n, (k, [(f, u)])] ∧ w = .obj [(f, j)] ∧ v = .ptr u' ∧ Same W u j u' := by
  have hs := (W.fine hW hd).shape
  cases h with
  | none => exact .inl ⟨rfl, rfl⟩
  | some h1 _ h3 h4 => rw [hd] at h1; cases h1; exact .inr ⟨_, _, _, _, _, _, h3, rfl, rfl, h4⟩
  | bool => have hb := (W.fine hW hd).bool rfl; simp_all [plain]
  | _ => first | (cases hd; done) | (simp_all [plain]; done)
theorem same_list (hW : W.ok = true) (h : Same W t w v) (hd : W.data t = some d) (hk : d.kind = .list) :
    (w = .null ∧ v = .nil) ∨ ∃ n k u j a l r, d.ctors = [n, (k, [("head", u), ("tail", t)])] ∧ w = .obj [("head", j), ("tail", l)] ∧
      v = Model.cons a r ∧ Same W u j a ∧ Same W t l r := by
  have hs := (W.fine hW hd).shape
  cases h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons h1 _ h3 h4 h5 => rw [hd] at h1; cases h1; exact .inr ⟨_, _, _, _, _, _, _, h3, rfl, rfl, h4, h5⟩
  | bool => have hb := (W.fine hW hd).bool rfl; simp_all [plain]
  | _ => first | (cases hd; done) | (simp_all [plain]; done)
theorem same_chars (hW : W.ok = true) (h : Same W t w v) (hd : W.data t = some d) (hk : d.kind = .chars) :
    (w = .null ∧ v = .chars []) ∨ ∃ n k l cs, ∃ a : Nat, d.ctors = [n, (k, [("head", .char), ("tail", t)])] ∧ w = .obj [("head", .num a), ("tail", l)] ∧
      v = .chars (a :: cs) ∧ a.isValidChar ∧ Same W t l (.chars cs) := by
  have hs := (W.fine hW hd).shape
  cases h with
  | noChars => exact .inl ⟨rfl, rfl⟩
  | chars h1 _ h3 h4 h5 => rw [hd] at h1; cases h1; exact .inr ⟨_, _, _, _, _, h3, rfl, rfl, h4, h5⟩
  | bool => have hb := (W.fine hW hd).bool rfl; simp_all [plain]
  | _ => first | (cases hd; done) | (simp_all [plain]; done)
theorem same_map (hW : W.ok = true) (h : Same W t w v) (hd : W.data t = some d) (hk : d.kind = .map) :
    (w = .null ∧ v = .nil) ∨ ∃ n k fs js vs, d.ctors = [n, (k, fs)] ∧ w = .obj ((fs.map (·.1)).zip js) ∧
      v = .ptr (.data d.base ((fs.map (W.field ·.1)).zip vs)) ∧ SameL W (fs.map (·.2)) js vs := by
  have hs := (W.fine hW hd).shape
  cases h with
  | leaf => exact .inl ⟨rfl, rfl⟩
  | node h1 _ h3 h4 => rw [hd] at h1; cases h1; exact .inr ⟨_, _, _, _, _, h3, rfl, rfl, h4⟩
  | bool => have hb := (W.fine hW hd).bool rfl; simp_all [plain]
  | _ => first | (cases hd; done) | (simp_all [plain]; done)
/-- What a value is of a type that holds fields. -/
theorem same_plain (hW : W.ok = true) (h : Same W t w v) (hd : W.data t = some d) (hk : plain d) (hc : d.kind ≠ .chars) (hb : t ≠ boolTy) :
    (∃ k a b js vs, d.shape = .pair ∧ d.ctors = [(k, [a, b])] ∧ SameL W [a.2, b.2] js vs ∧ w = .arr js ∧ v = .data "rt.Pair" (["A", "B"].zip vs)) ∨
    (∃ s, d.shape = .enum ∧ s ∈ d.ctors.map (·.1) ∧ w = .str s ∧ v = .data (W.ctor d s) []) ∨
    (∃ k fs js vs, d.shape = .struct ∧ d.ctors = [(k, fs)] ∧ SameL W (fs.map (·.2)) js vs ∧ w = .obj ((fs.map (·.1)).zip js) ∧
      v = .data d.base ((fs.map (W.field ·.1)).zip vs)) ∨
    ∃ k fs js vs, d.shape = .union ∧ d.ctors.lookup k = some fs ∧ SameL W (fs.map (·.2)) js vs ∧ w = .obj (("tag", .str k) :: (fs.map (·.1)).zip js) ∧
      v = .data (W.ctor d k) ((fs.map (W.field ·.1)).zip vs) := by
  cases h with
  | pair h1 h2 h3 h4 h5 =>
    rw [hd] at h1; cases h1
    obtain ⟨k, a, b, e⟩ := (W.fine hW hd).pair h2 h3
    rw [e] at h4; cases h4
    exact .inl ⟨_, _, _, _, _, h3, e, h5, rfl, rfl⟩
  | enum h1 _ h3 h4 => rw [hd] at h1; cases h1; exact .inr (.inl ⟨_, h3, h4, rfl, rfl⟩)
  | struct h1 _ h3 h4 h5 => rw [hd] at h1; cases h1; exact .inr (.inr (.inl ⟨_, _, _, _, h3, h4, h5, rfl, rfl⟩))
  | union h1 _ h3 h4 h5 => rw [hd] at h1; cases h1; exact .inr (.inr (.inr ⟨_, _, _, _, h3, h4, h5, rfl, rfl⟩))
  | bool => exact absurd rfl hb
  | _ => first | (cases hd; done) | (simp_all [plain]; done)
theorem same_boolTy (hW : W.ok = true) (h : Same W boolTy w v) : ∃ b, w = .bool b ∧ v = .bool b := by
  generalize ht : boolTy = t at h
  cases h with
  | bool => exact ⟨_, rfl, rfl⟩
  | nat | int | str | chr | u | fn | arr => cases ht
  | noChars h | chars h | nil h | cons h | none h | some h | leaf h | node h | pair h | enum h | struct h | union h =>
    have hb := (W.fine hW h).bool ht.symm; have hs := (W.fine hW h).shape; simp_all [plain]
theorem not_bool (hW : W.ok = true) (hd : W.data t = some d) (hs : d.shape ≠ .bool) : t ≠ boolTy := fun e => hs ((W.fine hW hd).bool e).1

/-! ## Which constructor a value has -/

theorem not_chars (hW : W.ok = true) (hd : W.data t = some d) (hs : d.shape ≠ .nul) : d.kind ≠ .chars := fun e =>
  hs ((W.fine hW hd).shape.2 (.inr (.inr (.inr e))))
theorem is_union (hW : W.ok = true) (h : Same W t w v) (hd : W.data t = some d) (hk : plain d) (hs : d.shape = .union) :
    ∃ k fs js vs, d.ctors.lookup k = some fs ∧ SameL W (fs.map (·.2)) js vs ∧ w = .obj (("tag", .str k) :: (fs.map (·.1)).zip js) ∧
      v = .data (W.ctor d k) ((fs.map (W.field ·.1)).zip vs) ∧ ∀ k', Is d k' w ↔ k' = k := by
  rcases same_plain hW h hd hk (not_chars hW hd (by rw [hs]; nofun)) (not_bool hW hd (by rw [hs]; nofun)) with
    ⟨_, _, _, _, _, e, _⟩ | ⟨_, e, _⟩ | ⟨_, _, _, _, e, _⟩ | ⟨k, fs, js, vs, _, h1, h2, rfl, rfl⟩
  iterate 3 · rw [hs] at e; cases e
  refine ⟨k, fs, js, vs, h1, h2, rfl, rfl, fun k' => ?_⟩
  rw [Is, ite_eq_right hk.1]
  constructor
  · rintro ⟨o, e, h⟩; cases e; simp [List.lookup] at h; exact h.symm
  · rintro rfl; exact ⟨_, rfl, by simp [List.lookup]⟩
/-- A value has one of the constructors, and only that. -/
theorem is_one (hW : W.ok = true) (h : Same W t w v) (hd : W.data t = some d) (ht : tagged d) :
    ∃ k ∈ d.ctors.map (·.1), Is d k w ∧ ∀ k' ∈ d.ctors.map (·.1), Is d k' w → k' = k := by
  have F := W.fine hW hd
  rcases ht with hk | ⟨hk, hs⟩
  · obtain ⟨n, k, f, u, hc⟩ := F.opt hk
    have hn := F.ctors; rw [hc] at hn; simp at hn
    rcases same_opt hW h hd hk with ⟨rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl, rfl, _⟩
    · refine ⟨n, by simp [hc], by simp [Is, hk, hc], ?_⟩
      intro k' _ h; simp [Is, hk, hc] at h; exact h.symm
    · refine ⟨k, by simp [hc], by simp [Is, hk, hc, hn], ?_⟩
      intro k' h1 h; simp [Is, hk, hc] at h h1; rcases h1 with rfl | h1; exact absurd rfl h; exact h1
  · obtain ⟨k, fs, _, _, h1, _, _, _, h2⟩ := is_union hW h hd hk hs
    exact ⟨k, List.mem_map_of_mem (f := (·.1)) (lookup_mem h1), (h2 k).2 rfl, fun k' _ h => (h2 k').1 h⟩
end

end Leanto.Backend.Go.Tree
