import Leanto.Backend.Rust.RustSame
/-!
# What the values of a type look like

`W.ok` is what the proofs ask of a module's types, for the kernel to work out: names that differ, and constructors as each kind of
type has them. Then what a value of each kind of type is, in the proved tree and in Rust, and what a pattern finds in it.
-/
namespace Leanto.Backend.Rust.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Read Model

/-- A path of the file's own, and not one that the runtime has. -/
def isOwn : List String → Bool
  | [_] => true | [t, k] => !(k == "ZERO" && (t == "Nat" || t == "Int")) | _ => false
def isPair (p : List String) : Bool := isOwn p && p matches [_, _]
/-- The type that `l` names. -/
def W.okData (W : W) (l : String) (d : Data) : Bool :=
  (l == "Bool") == (d.shape == .bool) && (l != "Bool" || d.kind == .bool) &&
  decide (d.ctors.map (·.1)).Nodup && decide (d.ctors.map (W.variant ·.1)).Nodup &&
  (d.ctors.all fun (_, fs) => decide (fs.map (·.1)).Nodup && decide (fs.map (W.field ·.1)).Nodup && !(fs.map (·.1)).contains "tag") &&
  (d.shape == .nul) == (d.kind == .opt || d.kind == .list || d.kind == .map) &&
  match d.kind with
  | .opt => match d.ctors with | [(_, []), (_, [_])] => true | _ => false
  | .list => match d.ctors with | [(_, []), (_, [(h, _), (t, u)])] => h == "head" && t == "tail" && decide (u = .data l) | _ => false
  | .map => match d.ctors with | [(_, []), (_, fs)] => decide (fs.map (·.1) = ["size", "key", "val", "left", "right"]) | _ => false
  | _ => match d.shape with
    | .bool => true
    | .pair => match d.ctors with | [_] => true | _ => false
    | .struct => match d.ctors with | [(_, fs)] => !fs.isEmpty || isOwn (base d) | _ => false
    | .enum => d.ctors.all fun (k, fs) => fs.isEmpty && isPair (W.ctor d k)
    | .union => d.ctors.all fun (k, fs) => !fs.isEmpty || isPair (W.ctor d k)
    | .opt | .nul => false
def W.ok (W : W) : Bool := W.types.all fun (l, d) => W.okData l d && decide (base d ≠ ["true"] ∧ base d ≠ ["false"] ∧ base d ≠ ["None"])
/-- Names that no variable has: those of functions, and of what is written by one name. -/
def W.reserved (W : W) : List String :=
  ["true", "false", "None", "Some"] ++ W.fns.map (·.2) ++ W.types.flatMap fun (_, d) => match base d with | [x] => [x] | _ => []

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
  variants : (d.ctors.map (W.variant ·.1)).Nodup
  names : ∀ k fs, (k, fs) ∈ d.ctors → (fs.map (·.1)).Nodup ∧ (fs.map (W.field ·.1)).Nodup ∧ "tag" ∉ fs.map (·.1)
  opt : d.kind = .opt → ∃ n k f u, d.ctors = [(n, []), (k, [(f, u)])]
  list : d.kind = .list → ∃ n k u, d.ctors = [(n, []), (k, [("head", u), ("tail", t)])]
  map : d.kind = .map → ∃ n k fs, d.ctors = [(n, []), (k, fs)] ∧ fs.map (·.1) = ["size", "key", "val", "left", "right"]
  bool : t = boolTy → d.shape = .bool ∧ plain d
  one : plain d → d.shape = .pair ∨ d.shape = .struct → ∃ k fs, d.ctors = [(k, fs)] ∧ (d.shape = .struct → fs = [] → isOwn (base d) = true)
  own : plain d → d.shape = .enum ∨ d.shape = .union → ∀ k fs, (k, fs) ∈ d.ctors → fs = [] → isPair (W.ctor d k) = true
  enum : plain d → d.shape = .enum → ∀ k fs, (k, fs) ∈ d.ctors → fs = []
  shape : plain d ↔ d.shape ≠ .nul
  reserved : ∀ x, base d = [x] → x ∈ W.reserved
  plainName : ∀ x, base d = [x] → x ∉ ["true", "false", "None"]

instance : LawfulBEq Kind where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  rfl {a} := by cases a <;> decide
instance : DecidableEq Kind := fun a b => decidable_of_iff ((a == b) = true) beq_iff_eq

theorem W.fine {W : Tree.W} (h : W.ok = true) {t d} (hd : W.data t = some d) : Fine W t d := by
  unfold Tree.W.data at hd; split at hd <;> try cases hd
  rename_i l
  have hm := lookup_mem hd
  have h := List.all_eq_true.1 h _ hm
  simp only [Tree.W.okData, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h0⟩, h2⟩, h3⟩, h4⟩, h6⟩, h5⟩, h7⟩ := h
  have hp : plain d → (match d.shape with
    | .bool => true
    | .pair => match d.ctors with | [_] => true | _ => false
    | .struct => match d.ctors with | [(_, fs)] => !fs.isEmpty || isOwn (base d) | _ => false
    | .enum => d.ctors.all fun (k, fs) => fs.isEmpty && isPair (W.ctor d k)
    | .union => d.ctors.all fun (k, fs) => !fs.isEmpty || isPair (W.ctor d k)
    | .opt | .nul => false) = true := by
    intro ⟨p1, p2, p3⟩
    cases hk : d.kind <;> rw [hk] at h5 p1 p2 p3 <;> first | exact h5 | exact absurd rfl p1 | exact absurd rfl p2 | exact absurd rfl p3
  refine ⟨h2, h3, fun k fs hk => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := List.all_eq_true.1 h4 _ hk; simpa [and_assoc] using this
  · intro e; rw [e] at h5; dsimp only at h5; split at h5
    · rename_i n k f hc; exact ⟨n, k, f.1, f.2, hc⟩
    · cases h5
  · intro e; rw [e] at h5; dsimp only at h5; split at h5
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h5
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h5; exact ⟨_, _, _, hc⟩
    · cases h5
  · intro e; rw [e] at h5; dsimp only at h5; split at h5
    · rename_i hc; simp only [decide_eq_true_eq] at h5; exact ⟨_, _, _, hc, h5⟩
    · cases h5
  · intro e; cases e
    have hs : d.shape = .bool := by simpa using h1
    have hk : d.kind = .bool := by
      simpa using h0
    exact ⟨hs, by simp [plain, hk]⟩
  · intro p e
    have h := hp p
    rcases e with e | e <;> rw [e] at h <;> dsimp only at h <;> split at h <;> try cases h
    · rename_i c hc; exact ⟨c.1, c.2, hc, fun e' => by rw [e] at e'; cases e'⟩
    · rename_i k fs hc; exact ⟨k, fs, hc, fun _ e => by subst e; simpa using h⟩
  · intro p e k fs hk hf
    have h := hp p
    rcases e with e | e <;> rw [e] at h <;> dsimp only at h <;> have h := List.all_eq_true.1 h _ hk <;> subst hf <;> simpa using h
  · intro p e k fs hk
    have h := hp p
    rw [e] at h; have h := List.all_eq_true.1 h _ hk
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h; exact h.1
  · unfold plain; revert h6; cases d.kind <;> cases d.shape <;> simp
  · intro x hx
    refine List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hm, ?_⟩)
    simp [hx]
  · intro x hx; rw [hx] at h7; simpa using h7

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
/-- A field of a type is one of the value. (`g`: what Rust calls it.) -/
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
    (w = .null ∧ v = .none) ∨ ∃ n k f u j u', d.ctors = [n, (k, [(f, u)])] ∧ w = .obj [(f, j)] ∧ v = .some u' ∧ Same W u j u' := by
  cases h with
  | none => exact .inl ⟨rfl, rfl⟩
  | some h1 _ h3 h4 => rw [hd] at h1; cases h1; exact .inr ⟨_, _, _, _, _, _, h3, rfl, rfl, h4⟩
  | nat | int | str | chr | u | fn | arr => cases hd
  | bool => first | exact absurd hk ((W.fine hW hd).bool rfl).2.1 | exact absurd hk ((W.fine hW hd).bool rfl).2.2.1 | exact absurd hk ((W.fine hW hd).bool rfl).2.2.2
  | nil h | cons h | leaf h | node h => rw [hd] at h; cases h; simp_all
  | pair h h' | enum h h' | struct h h' | union h h' => rw [hd] at h; cases h; exact absurd hk h'.1
theorem same_list (hW : W.ok = true) (h : Same W t w v) (hd : W.data t = some d) (hk : d.kind = .list) :
    (w = .null ∧ v = .list []) ∨ ∃ n k u j a l us, d.ctors = [n, (k, [("head", u), ("tail", t)])] ∧ w = .obj [("head", j), ("tail", l)] ∧
      v = .list (a :: us) ∧ Same W u j a ∧ Same W t l (.list us) := by
  cases h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons h1 _ h3 h4 h5 => rw [hd] at h1; cases h1; exact .inr ⟨_, _, _, _, _, _, _, h3, rfl, rfl, h4, h5⟩
  | nat | int | str | chr | u | fn | arr => cases hd
  | bool => first | exact absurd hk ((W.fine hW hd).bool rfl).2.1 | exact absurd hk ((W.fine hW hd).bool rfl).2.2.1 | exact absurd hk ((W.fine hW hd).bool rfl).2.2.2
  | none h | some h | leaf h | node h => rw [hd] at h; cases h; simp_all
  | pair h h' | enum h h' | struct h h' | union h h' => rw [hd] at h; cases h; exact absurd hk h'.2.1
theorem same_map (hW : W.ok = true) (h : Same W t w v) (hd : W.data t = some d) (hk : d.kind = .map) :
    (w = .null ∧ v = .leaf) ∨ ∃ n k fs js vs, d.ctors = [n, (k, fs)] ∧ w = .obj ((fs.map (·.1)).zip js) ∧
      v = .data ["rt", "Node"] ((fs.map (·.1)).zip vs) ∧ SameL W (fs.map (·.2)) js vs := by
  cases h with
  | leaf => exact .inl ⟨rfl, rfl⟩
  | node h1 _ h3 _ h5 => rw [hd] at h1; cases h1; exact .inr ⟨_, _, _, _, _, h3, rfl, rfl, h5⟩
  | nat | int | str | chr | u | fn | arr => cases hd
  | bool => first | exact absurd hk ((W.fine hW hd).bool rfl).2.1 | exact absurd hk ((W.fine hW hd).bool rfl).2.2.1 | exact absurd hk ((W.fine hW hd).bool rfl).2.2.2
  | none h | some h | nil h | cons h => rw [hd] at h; cases h; simp_all
  | pair h h' | enum h h' | struct h h' | union h h' => rw [hd] at h; cases h; exact absurd hk h'.2.2
/-- What a value is of a type that holds fields. -/
theorem same_plain (h : Same W t w v) (hd : W.data t = some d) (hk : plain d) (hb : t ≠ boolTy) :
    (∃ k fs js vs, d.shape = .pair ∧ d.ctors = [(k, fs)] ∧ SameL W (fs.map (·.2)) js vs ∧ w = .arr js ∧ v = .tuple vs) ∨
    (∃ s, d.shape = .enum ∧ s ∈ d.ctors.map (·.1) ∧ w = .str s ∧ v = .data (W.ctor d s) []) ∨
    (∃ k fs js vs, d.shape = .struct ∧ d.ctors = [(k, fs)] ∧ SameL W (fs.map (·.2)) js vs ∧ w = .obj ((fs.map (·.1)).zip js) ∧
      v = .data (base d) ((fs.map (W.field ·.1)).zip vs)) ∨
    ∃ k fs js vs, d.shape = .union ∧ d.ctors.lookup k = some fs ∧ SameL W (fs.map (·.2)) js vs ∧ w = .obj (("tag", .str k) :: (fs.map (·.1)).zip js) ∧
      v = .data (W.ctor d k) ((fs.map (W.field ·.1)).zip vs) := by
  cases h with
  | pair h1 _ h3 h4 h5 => rw [hd] at h1; cases h1; exact .inl ⟨_, _, _, _, h3, h4, h5, rfl, rfl⟩
  | enum h1 _ h3 h4 => rw [hd] at h1; cases h1; exact .inr (.inl ⟨_, h3, h4, rfl, rfl⟩)
  | struct h1 _ h3 h4 h5 => rw [hd] at h1; cases h1; exact .inr (.inr (.inl ⟨_, _, _, _, h3, h4, h5, rfl, rfl⟩))
  | union h1 _ h3 h4 h5 => rw [hd] at h1; cases h1; exact .inr (.inr (.inr ⟨_, _, _, _, h3, h4, h5, rfl, rfl⟩))
  | nat | int | str | chr | u | fn | arr => cases hd
  | bool => exact absurd rfl hb
  | none h h' | some h h' => rw [hd] at h; cases h; exact absurd h' hk.1
  | nil h h' | cons h h' => rw [hd] at h; cases h; exact absurd h' hk.2.1
  | leaf h h' | node h h' => rw [hd] at h; cases h; exact absurd h' hk.2.2
theorem same_boolTy (hW : W.ok = true) (h : Same W boolTy w v) : ∃ b, w = .bool b ∧ v = .bool b := by
  generalize ht : boolTy = t at h
  cases h with
  | bool => exact ⟨_, rfl, rfl⟩
  | nat | int | str | chr | u | fn | arr => cases ht
  | none h h' | some h h' => exact absurd h' ((W.fine hW h).bool ht.symm).2.1
  | nil h h' | cons h h' => exact absurd h' ((W.fine hW h).bool ht.symm).2.2.1
  | leaf h h' | node h h' => exact absurd h' ((W.fine hW h).bool ht.symm).2.2.2
  | pair h _ h' | enum h _ h' | struct h _ h' | union h _ h' => rw [((W.fine hW h).bool ht.symm).1] at h'; cases h'
theorem not_bool (hW : W.ok = true) (hd : W.data t = some d) (hs : d.shape ≠ .bool) : t ≠ boolTy := fun e => hs ((W.fine hW hd).bool e).1

/-! ## Which constructor a value has -/

/-- `w` is of constructor `k` of `d`. -/
def Is (d : Data) (k : String) (w : J) : Prop :=
  if d.kind = .opt then (w = .null ↔ d.ctors.head?.map (·.1) = some k) else ∃ o, w = .obj o ∧ o.lookup "tag" = some (.str k)
/-- Types whose values tell their constructors apart so. -/
def tagged (d : Data) : Prop := d.kind = .opt ∨ plain d ∧ d.shape = .union
theorem is_union (hW : W.ok = true) (h : Same W t w v) (hd : W.data t = some d) (hk : plain d) (hs : d.shape = .union) :
    ∃ k fs js vs, d.ctors.lookup k = some fs ∧ SameL W (fs.map (·.2)) js vs ∧ w = .obj (("tag", .str k) :: (fs.map (·.1)).zip js) ∧
      v = .data (W.ctor d k) ((fs.map (W.field ·.1)).zip vs) ∧ ∀ k', Is d k' w ↔ k' = k := by
  rcases same_plain h hd hk (not_bool hW hd (by rw [hs]; nofun)) with ⟨_, _, _, _, e, _⟩ | ⟨_, e, _⟩ | ⟨_, _, _, _, e, _⟩ | ⟨k, fs, js, vs, _, h1, h2, rfl, rfl⟩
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

end Leanto.Backend.Rust.Tree
