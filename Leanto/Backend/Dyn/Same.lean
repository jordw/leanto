import Leanto.Backend.Dyn.Gives
import Leanto.Backend.Rows
/-!
# One value, in the proved tree and in the code

`Same W t w v`: `w`, a value of the proved tree (JS.lean), and `v`, one of the model (Model.lean), are the same value of type `t`.
A language says how it holds what the three don't hold alike (`Hold`).

An option of what is never `null` is the value itself, or `null`; where the tree has looked, it uses the option as the value.
-/
namespace Leanto.Backend.Dyn
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Tree
open Leanto.Backend.Go (Data Kind)

class Hold where
  chr : Nat → Val
  u : Nat → Nat → Val
  cons : Val → Val → Val
  pair : List Val → Val
  /-- a constructor, by the type's name and its own, of a type whose constructors hold nothing -/
  enum : String → String → Val
  chr_inj : ∀ {a b}, chr a = chr b → a = b
  u_inj : ∀ {w a b}, u w a = u w b → a = b
  cons_inj : ∀ {a b c d}, cons a b = cons c d → a = c ∧ b = d
  pair_inj : ∀ {a b}, pair a = pair b → a = b
  enum_inj : ∀ {t a b}, enum t a = enum t b → a = b
  /-- a variable that has one of these has a value -/
  held : (∀ n, held (chr n) = some (chr n)) ∧ (∀ w n, held (u w n) = some (u w n)) ∧ (∀ a b, held (cons a b) = some (cons a b)) ∧ (∀ vs, held (pair vs) = some (pair vs)) ∧
    ∀ t s, held (enum t s) = some (enum t s)
  /-- only `null` is held as nothing -/
  full : (∀ n, chr n ≠ .nil) ∧ (∀ w n, u w n ≠ .nil) ∧ (∀ a b, cons a b ≠ .nil) ∧ (∀ vs, pair vs ≠ .nil) ∧ ∀ t s, enum t s ≠ .nil

/-- A module's types, and the names of their fields and constructors. -/
structure W where
  types : Table Data
  field : String → String
  variant : String → String
  /-- a constructor of a type whose constructors hold nothing -/
  word : String → String
  fns : Table String
  sigs : Table (List Ty × Ty)
def W.data (W : W) : Ty → Option Data | .data l => W.types.lookup l | _ => none
/-- The class of a constructor. -/
def W.ctor (W : W) (d : Data) (k : String) : String := d.base ++ W.variant k

/-- `null` is one of the values. -/
def W.nullable (W : W) (t : Ty) : Bool := (W.data t).any fun d => d.shape == .nul || d.shape == .opt
/-- A type with an empty constructor, and one that is an object: `null`, or an object of the fields. -/
def boxed (d : Data) : Prop := d.shape = .nul ∧ d.kind ≠ .list

variable [Hold]
mutual
inductive Same (W : W) : Ty → J → Val → Prop where
  | null {t} : W.nullable t = true → Same W t .null .nil
  | some {t d n k f u w v} : W.data t = .some d → d.shape = .opt → d.ctors = [n, (k, [(f, u)])] → w ≠ .null → Same W u w v → Same W t w v
  | nat {n : Nat} : Same W .nat (.big n) (.int n)
  | int {i} : Same W .int (.big i) (.int i)
  | str {s} : Same W .str (.str s) (.str s)
  | chr {n : Nat} : n.isValidChar → Same W .char (.num n) (Hold.chr n)
  | u {w n} : n < 2 ^ w → Same W (.u w) (.num n) (Hold.u w n)
  | bool {b} : Same W boolTy (.bool b) (.bool b)
  | fn {k a r} : Same W (.fn a r) (.fn k (.fn a r)) (.fn k)
  | arr {t js vs} : SameL W (List.replicate js.length t) js vs → Same W (.arr t) (.arr js) (.tup vs)
  | cons {t d n k u h a j v} : W.data t = some d → d.kind = .list → d.ctors = [n, (k, [("head", u), ("tail", t)])] →
      Same W u h a → Same W t j v → Same W t (.obj [("head", h), ("tail", j)]) (Hold.cons a v)
  | boxed {t d n k fs js vs} : W.data t = some d → boxed d → d.ctors = [n, (k, fs)] → SameL W (fs.map (·.2)) js vs →
      Same W t (.obj ((fs.map (·.1)).zip js)) (.data d.base ((fs.map (W.field ·.1)).zip vs))
  | pair {t d k fs js vs} : W.data t = some d → d.shape = .pair → d.ctors = [(k, fs)] → SameL W (fs.map (·.2)) js vs → Same W t (.arr js) (Hold.pair vs)
  | enum {t d s} : W.data t = some d → d.shape = .enum → s ∈ d.ctors.map (·.1) → Same W t (.str s) (Hold.enum d.base (W.word s))
  | struct {t d k fs js vs} : W.data t = some d → d.shape = .struct → d.ctors = [(k, fs)] → SameL W (fs.map (·.2)) js vs →
      Same W t (.obj ((fs.map (·.1)).zip js)) (.data d.base ((fs.map (W.field ·.1)).zip vs))
  | union {t d k fs js vs} : W.data t = some d → d.shape = .union → d.ctors.lookup k = some fs → SameL W (fs.map (·.2)) js vs →
      Same W t (.obj (("tag", .str k) :: (fs.map (·.1)).zip js)) (.data (W.ctor d k) ((fs.map (W.field ·.1)).zip vs))
inductive SameL (W : W) : List Ty → List J → List Val → Prop where
  | nil : SameL W [] [] []
  | cons {t ts j js v vs} : Same W t j v → SameL W ts js vs → SameL W (t :: ts) (j :: js) (v :: vs)
end

/-! ## What is asked of a module's types -/

/-- The type that `l` names. -/
def W.okData (W : W) (l : String) (d : Data) : Bool :=
  (l == "Bool") == (d.shape == .bool) &&
  decide (d.ctors.map (·.1)).Nodup && decide (d.ctors.map (W.ctor d ·.1)).Nodup &&
  (d.ctors.all fun (_, fs) => decide (fs.map (·.1)).Nodup && decide (fs.map (W.field ·.1)).Nodup && !(fs.map (·.1)).contains "tag") &&
  (d.kind == .opt) == ((d.shape == .nul || d.shape == .opt) && d.kind != .list && d.kind != .map) &&
  (d.kind != .list || d.shape == .nul) && (d.kind != .map || d.shape == .nul) && d.kind != .chars && (d.shape == .opt || !(d.ctors.map (·.1)).contains "?none") &&
  match d.shape with
  | .bool => true
  | .opt => match d.ctors with | [(n, []), (_, [(_, u)])] => n == "?none" && !W.nullable u | _ => false
  | .nul => if d.kind == .list then match d.ctors with | [(_, []), (_, [(h, _), (t, u)])] => h == "head" && t == "tail" && decide (u = .data l) | _ => false
    else match d.ctors with | [(_, []), (_, _)] => true | _ => false
  | .pair => match d.ctors with | [(_, [_, _])] => true | _ => false
  | .struct => match d.ctors with | [_] => true | _ => false
  | .enum => (d.ctors.all fun (_, fs) => fs.isEmpty) && decide (d.ctors.map (W.word ·.1)).Nodup
  | .union => true
def W.okTypes (W : W) : Bool := W.types.list.all fun (l, d) => W.okData l d

/-- What `W.okTypes` says of a type. -/
structure Fine (W : W) (t : Ty) (d : Data) : Prop where
  ctors : (d.ctors.map (·.1)).Nodup
  classes : (d.ctors.map (W.ctor d ·.1)).Nodup
  names : ∀ k fs, (k, fs) ∈ d.ctors → (fs.map (·.1)).Nodup ∧ (fs.map (W.field ·.1)).Nodup ∧ "tag" ∉ fs.map (·.1)
  bool : t = boolTy ↔ d.shape = .bool
  opt : d.kind = .opt ↔ (d.shape = .nul ∨ d.shape = .opt) ∧ d.kind ≠ .list ∧ d.kind ≠ .map
  list : d.kind = .list → d.shape = .nul ∧ ∃ n k u, d.ctors = [(n, []), (k, [("head", u), ("tail", t)])]
  map : d.kind = .map → d.shape = .nul
  bare : d.shape = .opt → ∃ k f u, d.ctors = [("?none", []), (k, [(f, u)])] ∧ W.nullable u = false
  boxed : d.shape = .nul → d.kind ≠ .list → ∃ n k fs, d.ctors = [(n, []), (k, fs)]
  pair : d.shape = .pair → ∃ k a b, d.ctors = [(k, [a, b])]
  struct : d.shape = .struct → ∃ k fs, d.ctors = [(k, fs)]
  enum : d.shape = .enum → ∀ k fs, (k, fs) ∈ d.ctors → fs = []
  words : d.shape = .enum → (d.ctors.map (W.word ·.1)).Nodup
  user : d.shape ≠ .opt → "?none" ∉ d.ctors.map (·.1)
  chars : d.kind ≠ .chars

omit [Hold] in
theorem W.fine {W : Dyn.W} (h : W.okTypes = true) {t d} (hd : W.data t = some d) : Fine W t d := by
  unfold Dyn.W.data at hd; split at hd <;> try cases hd
  rename_i l
  have h := List.all_eq_true.1 h _ (Table.mem hd)
  simp only [Dyn.W.okData, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h11⟩, h10⟩, h9⟩ := h
  have hopt : d.kind = .opt ↔ (d.shape = .nul ∨ d.shape = .opt) ∧ d.kind ≠ .list ∧ d.kind ≠ .map := by
    cases e : d.shape <;> cases e' : d.kind <;> simp [e, e'] at h6 ⊢ <;> revert h6 <;> decide
  refine ⟨h3, h4, ?_, ?_, hopt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simpa using h11⟩
  · intro k fs hm
    have := List.all_eq_true.1 h5 _ hm
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  · have h1 := beq_iff_eq.1 h1
    constructor
    · intro e; cases e; rw [beq_self_eq_true] at h1; exact beq_iff_eq.1 h1.symm
    · intro e; rw [e] at h1; have := beq_iff_eq.1 (h1.trans (by decide)); rw [this]; rfl
  · intro hk
    have hs : d.shape = .nul := by revert h7; rw [hk]; cases d.shape <;> decide
    rw [hs] at h9; dsimp only at h9
    simp only [hk, show (Kind.list == Kind.list) = true from rfl, ite_true] at h9
    split at h9
    · rename_i e; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h9
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h9; exact ⟨hs, _, _, _, e⟩
    · cases h9
  · intro hk; revert h8; rw [hk]; cases d.shape <;> decide
  · intro hs; rw [hs] at h9; dsimp only at h9; split at h9
    · rename_i e; simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h9; obtain ⟨rfl, h9⟩ := h9; exact ⟨_, _, _, e, h9⟩
    · cases h9
  · intro hs hk; rw [hs] at h9; dsimp only at h9
    have : (d.kind == Kind.list) = false := by revert hk; cases d.kind <;> first | (intro h; exact absurd rfl h) | (intro _; rfl)
    simp only [this, Bool.false_eq_true, ite_false] at h9
    split at h9
    · rename_i e; exact ⟨_, _, _, e⟩
    · cases h9
  · intro hs; rw [hs] at h9; dsimp only at h9; split at h9
    · rename_i e; exact ⟨_, _, _, e⟩
    · cases h9
  · intro hs; rw [hs] at h9; dsimp only at h9; split at h9
    · rename_i e; exact ⟨_, _, e⟩
    · cases h9
  · intro hs k fs hm; rw [hs] at h9; dsimp only at h9
    simpa using List.all_eq_true.1 (Bool.and_eq_true_iff.1 h9).1 _ hm
  · intro hs; rw [hs] at h9; dsimp only at h9
    exact of_decide_eq_true (Bool.and_eq_true_iff.1 h9).2
  · intro hs hm
    have : (d.shape == Shape.opt) = false := by revert hs; cases d.shape <;> first | (intro h; exact absurd rfl h) | (intro _; rfl)
    rw [this] at h10; simp at h10; obtain ⟨p, hp, e⟩ := List.mem_map.1 hm; exact h10 p.2 (by rw [← e]; exact hp)

/-! ## Fields -/

section
variable {W : W}
instance : Rows (Same W) (SameL W) where
  nil := .nil
  cons := .cons
  inv h := by cases h <;> first | trivial | exact ⟨‹_›, ‹_›⟩
theorem SameL.length {ts js vs} (h : SameL W ts js vs) : ts.length = js.length ∧ js.length = vs.length := rows_length h

/-! ## The values of each kind of type -/

variable {t : Ty} {d : Data} {w : J} {v : Val}
omit [Hold] in
theorem nullable_iff (hd : W.data t = some d) : W.nullable t = true ↔ d.shape = .nul ∨ d.shape = .opt := by
  simp [Dyn.W.nullable, hd]
/-- `null` alone is held as nothing, and of a type that has it. -/
theorem same_nil_iff (h : Same W t w v) : (v = .nil ↔ w = .null) ∧ (w = .null → W.nullable t = true) := by
  refine Same.rec (motive_1 := fun t w v _ => (v = .nil ↔ w = .null) ∧ (w = .null → W.nullable t = true)) (motive_2 := fun _ _ _ _ => True)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ trivial (by intros; trivial) h
  · exact fun h => ⟨by simp, fun _ => h⟩
  · exact fun _ _ _ hw _ ih => ⟨⟨fun e => absurd (ih.1.1 e) hw, fun e => absurd e hw⟩, fun e => absurd e hw⟩
  all_goals
    intros; refine ⟨⟨fun e => ?_, fun e => ?_⟩, fun e => ?_⟩ <;>
    first
    | cases e; done
    | exact absurd e (Hold.full.1 _)
    | exact absurd e (Hold.full.2.1 _ _)
    | exact absurd e (Hold.full.2.2.1 _ _)
    | exact absurd e (Hold.full.2.2.2.1 _)
    | exact absurd e (Hold.full.2.2.2.2 _ _)
theorem same_held (h : Same W t w v) : held v = Option.some v := by
  refine Same.rec (motive_1 := fun _ _ v _ => held v = Option.some v) (motive_2 := fun _ _ _ _ => True) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ trivial (by intros; trivial) h
  all_goals intros
  all_goals first
    | rfl
    | assumption
    | exact Hold.held.1 _
    | exact Hold.held.2.1 _ _
    | exact Hold.held.2.2.1 _ _
    | exact Hold.held.2.2.2.1 _
    | exact Hold.held.2.2.2.2 _ _
theorem same_nil (h : Same W t w v) : isNil v = w.isNull := by
  have h1 : isNil v = true ↔ v = .nil := by cases v <;> simp [isNil]
  exact Bool.eq_iff_iff.2 (h1.trans ((same_nil_iff h).1.trans (by cases w <;> simp [J.isNull])))
theorem same_not_null (h : Same W t w v) (hn : W.nullable t = false) : w ≠ .null := fun e => by rw [(same_nil_iff h).2 e] at hn; cases hn

/-- What the values of a type are, by its shape. -/
theorem same_opt (hW : W.okTypes = true) (h : Same W t w v) (hd : W.data t = some d) (hs : d.shape = .opt) {n k f u} (hc : d.ctors = [n, (k, [(f, u)])]) :
    (w = .null ∧ v = .nil) ∨ w ≠ .null ∧ Same W u w v := by
  have F := W.fine hW hd
  cases h with
  | null => exact .inl ⟨rfl, rfl⟩
  | some h1 _ h3 h4 h5 => rw [hd] at h1; cases h1; rw [hc] at h3; cases h3; exact .inr ⟨h4, h5⟩
  | bool => have hb := F.bool.1 rfl; rw [hs] at hb; cases hb
  | cons h1 h2 => rw [hd] at h1; cases h1; have := (F.list h2).1; rw [hs] at this; cases this
  | boxed h1 h2 => rw [hd] at h1; cases h1; have := h2.1; rw [hs] at this; cases this
  | pair h1 h2 | enum h1 h2 | struct h1 h2 | union h1 h2 => rw [hd] at h1; cases h1; rw [hs] at h2; cases h2
  | _ => cases hd
theorem same_list (hW : W.okTypes = true) (h : Same W t w v) (hd : W.data t = some d) (hk : d.kind = .list) :
    (w = .null ∧ v = .nil) ∨ ∃ n k u j a l r, d.ctors = [n, (k, [("head", u), ("tail", t)])] ∧ w = .obj [("head", j), ("tail", l)] ∧
      v = Hold.cons a r ∧ Same W u j a ∧ Same W t l r := by
  obtain ⟨hs, _⟩ := (W.fine hW hd).list hk
  cases h with
  | null => exact .inl ⟨rfl, rfl⟩
  | cons h1 _ h3 h4 h5 => rw [hd] at h1; cases h1; exact .inr ⟨_, _, _, _, _, _, _, h3, rfl, rfl, h4, h5⟩
  | bool => have hb := (W.fine hW hd).bool.1 rfl; rw [hs] at hb; cases hb
  | boxed h1 h2 => rw [hd] at h1; cases h1; exact absurd hk h2.2
  | some h1 h2 | pair h1 h2 | enum h1 h2 | struct h1 h2 | union h1 h2 => rw [hd] at h1; cases h1; rw [hs] at h2; cases h2
  | _ => cases hd
theorem same_boxed (hW : W.okTypes = true) (h : Same W t w v) (hd : W.data t = some d) (hb : boxed d) :
    (w = .null ∧ v = .nil) ∨ ∃ n k fs js vs, d.ctors = [n, (k, fs)] ∧ w = .obj ((fs.map (·.1)).zip js) ∧
      v = .data d.base ((fs.map (W.field ·.1)).zip vs) ∧ SameL W (fs.map (·.2)) js vs := by
  obtain ⟨hs, hk⟩ := hb
  cases h with
  | null => exact .inl ⟨rfl, rfl⟩
  | boxed h1 _ h3 h4 => rw [hd] at h1; cases h1; exact .inr ⟨_, _, _, _, _, h3, rfl, rfl, h4⟩
  | bool => have hb := (W.fine hW hd).bool.1 rfl; rw [hs] at hb; cases hb
  | cons h1 h2 => rw [hd] at h1; cases h1; exact absurd h2 hk
  | some h1 h2 | pair h1 h2 | enum h1 h2 | struct h1 h2 | union h1 h2 => rw [hd] at h1; cases h1; rw [hs] at h2; cases h2
  | _ => cases hd
theorem same_pair (hW : W.okTypes = true) (h : Same W t w v) (hd : W.data t = some d) (hs : d.shape = .pair) :
    ∃ k a b js vs, d.ctors = [(k, [a, b])] ∧ SameL W [a.2, b.2] js vs ∧ w = .arr js ∧ v = Hold.pair vs := by
  have F := W.fine hW hd
  cases h with
  | null h => rcases (nullable_iff hd).1 h with e | e <;> rw [hs] at e <;> cases e
  | pair h1 h2 h3 h4 => rw [hd] at h1; cases h1; obtain ⟨k, a, b, e⟩ := F.pair hs; rw [e] at h3; cases h3; exact ⟨_, _, _, _, _, e, h4, rfl, rfl⟩
  | bool => have hb := F.bool.1 rfl; rw [hs] at hb; cases hb
  | cons h1 h2 => rw [hd] at h1; cases h1; have := (F.list h2).1; rw [hs] at this; cases this
  | boxed h1 h2 => rw [hd] at h1; cases h1; have := h2.1; rw [hs] at this; cases this
  | some h1 h2 | enum h1 h2 | struct h1 h2 | union h1 h2 => rw [hd] at h1; cases h1; rw [hs] at h2; cases h2
  | _ => cases hd
theorem same_enum (hW : W.okTypes = true) (h : Same W t w v) (hd : W.data t = some d) (hs : d.shape = .enum) :
    ∃ s, s ∈ d.ctors.map (·.1) ∧ w = .str s ∧ v = Hold.enum d.base (W.word s) := by
  have F := W.fine hW hd
  cases h with
  | null h => rcases (nullable_iff hd).1 h with e | e <;> rw [hs] at e <;> cases e
  | enum h1 _ h3 => rw [hd] at h1; cases h1; exact ⟨_, h3, rfl, rfl⟩
  | bool => have hb := F.bool.1 rfl; rw [hs] at hb; cases hb
  | cons h1 h2 => rw [hd] at h1; cases h1; have := (F.list h2).1; rw [hs] at this; cases this
  | boxed h1 h2 => rw [hd] at h1; cases h1; have := h2.1; rw [hs] at this; cases this
  | some h1 h2 | pair h1 h2 | struct h1 h2 | union h1 h2 => rw [hd] at h1; cases h1; rw [hs] at h2; cases h2
  | _ => cases hd
theorem same_struct (hW : W.okTypes = true) (h : Same W t w v) (hd : W.data t = some d) (hs : d.shape = .struct) :
    ∃ k fs js vs, d.ctors = [(k, fs)] ∧ SameL W (fs.map (·.2)) js vs ∧ w = .obj ((fs.map (·.1)).zip js) ∧ v = .data d.base ((fs.map (W.field ·.1)).zip vs) := by
  have F := W.fine hW hd
  cases h with
  | null h => rcases (nullable_iff hd).1 h with e | e <;> rw [hs] at e <;> cases e
  | struct h1 _ h3 h4 => rw [hd] at h1; cases h1; exact ⟨_, _, _, _, h3, h4, rfl, rfl⟩
  | bool => have hb := F.bool.1 rfl; rw [hs] at hb; cases hb
  | cons h1 h2 => rw [hd] at h1; cases h1; have := (F.list h2).1; rw [hs] at this; cases this
  | boxed h1 h2 => rw [hd] at h1; cases h1; have := h2.1; rw [hs] at this; cases this
  | some h1 h2 | pair h1 h2 | enum h1 h2 | union h1 h2 => rw [hd] at h1; cases h1; rw [hs] at h2; cases h2
  | _ => cases hd
theorem same_union (hW : W.okTypes = true) (h : Same W t w v) (hd : W.data t = some d) (hs : d.shape = .union) :
    ∃ k fs js vs, d.ctors.lookup k = some fs ∧ SameL W (fs.map (·.2)) js vs ∧ w = .obj (("tag", .str k) :: (fs.map (·.1)).zip js) ∧
      v = .data (W.ctor d k) ((fs.map (W.field ·.1)).zip vs) ∧ ∀ k', Is d k' w ↔ k' = k := by
  have F := W.fine hW hd
  cases h with
  | null h => rcases (nullable_iff hd).1 h with e | e <;> rw [hs] at e <;> cases e
  | @union _ _ k _ _ _ h1 _ h3 h4 =>
    rw [hd] at h1; cases h1
    refine ⟨_, _, _, _, h3, h4, rfl, rfl, fun k' => ?_⟩
    have hk : d.kind ≠ .opt := fun e => by rcases (F.opt.1 e).1 with e | e <;> rw [hs] at e <;> cases e
    rw [Is, ite_eq_right hk]
    constructor
    · rintro ⟨o, e, h⟩; cases e; simp [List.lookup] at h; exact h.symm
    · rintro rfl; exact ⟨_, rfl, by simp [List.lookup]⟩
  | bool => have hb := F.bool.1 rfl; rw [hs] at hb; cases hb
  | cons h1 h2 => rw [hd] at h1; cases h1; have := (F.list h2).1; rw [hs] at this; cases this
  | boxed h1 h2 => rw [hd] at h1; cases h1; have := h2.1; rw [hs] at this; cases this
  | some h1 h2 | pair h1 h2 | enum h1 h2 | struct h1 h2 => rw [hd] at h1; cases h1; rw [hs] at h2; cases h2
  | _ => cases hd
theorem same_bool (hW : W.okTypes = true) (h : Same W boolTy w v) : ∃ b, w = .bool b ∧ v = .bool b := by
  have key : ∀ {t}, Same W t w v → t = boolTy → ∃ b, w = .bool b ∧ v = .bool b := by
    intro t h e
    have no : ∀ {d}, W.data t = some d → d.shape = .bool := fun hd => (W.fine hW hd).bool.1 e
    cases h with
    | bool => exact ⟨_, rfl, rfl⟩
    | null hn =>
      cases hd : W.data t with
      | none => simp [Dyn.W.nullable, hd] at hn
      | some d => rcases (nullable_iff hd).1 hn with e | e <;> rw [no hd] at e <;> cases e
    | cons h1 h2 => have := ((W.fine hW h1).list h2).1; rw [no h1] at this; cases this
    | boxed h1 h2 => have := h2.1; rw [no h1] at this; cases this
    | some h1 h2 | pair h1 h2 | enum h1 h2 | struct h1 h2 | union h1 h2 => rw [no h1] at h2; cases h2
    | _ => cases e
  exact key h rfl
/-- Of the fields `fs`, those that are looked at: a function goes by `Data.inside`, a constructor by `Data.made`. -/
def looked (is : List String) (fs : List (String × Ty)) : List (String × Ty) := fs.filter fun (f, _) => Names.has is f
/-- The nodes of a map whose class is `c`, and whether it is made of nothing else. -/
def nodes (c : String) : Val → List Val × Bool
  | .nil => ([], true)
  | .data b [s, k, v, (l, x), (r, y)] =>
    if b = c ∧ l = "left" ∧ r = "right" then (.data b [s, k, v, (l, x), (r, y)] :: ((nodes c x).1 ++ (nodes c y).1), (nodes c x).2 && (nodes c y).2) else ([], false)
  | _ => ([], false)
/-- Whether `fs` are the fields of a node of the map `t`. -/
def isNode (W : Dyn.W) (t : Ty) (fs : List (String × Ty)) : Bool := match fs with
  | [_, _, _, (l, a), (r, b)] => W.field l == "left" && W.field r == "right" && decide (a = t) && decide (b = t)
  | _ => false
/-- A map of the type `t` is made of nodes, which are maps of this type. -/
theorem nodes_same (hW : W.okTypes = true) (hd : W.data t = some d) (hb : boxed d) {n k fs} (hc : d.ctors = [n, (k, fs)]) (hn : isNode W t fs = true) :
    ∀ (m : Nat) {w v}, sizeOf v < m → Same W t w v → ∃ us, nodes d.base v = (us, true) ∧ ∀ u ∈ us, ∃ j, Same W t j u ∧ u ≠ .nil := by
  intro m
  induction m with | zero => exact fun h => absurd h (Nat.not_lt_zero _) | succ m ih => ?_
  intro w v hm hv
  rcases same_boxed hW hv hd hb with ⟨_, rfl⟩ | ⟨_, _, _, js, vs, hc', e, rfl, sv⟩
  · exact ⟨[], by rw [nodes], nofun⟩
  · rw [hc] at hc'; cases hc'
    unfold isNode at hn; split at hn
    · rename_i s k v l a r b
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hn
      obtain ⟨⟨⟨hl, hr⟩, rfl⟩, rfl⟩ := hn
      match js, vs, sv with
      | _, [v1, v2, v3, v4, v5], .cons h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 .nil)))) =>
        obtain ⟨xs, ex, hx⟩ := ih (by simp at hm ⊢; omega) h4
        obtain ⟨ys, ey, hy⟩ := ih (by simp at hm ⊢; omega) h5
        refine ⟨.data d.base [(W.field s.1, v1), (W.field k.1, v2), (W.field v.1, v3), ("left", v4), ("right", v5)] :: (xs ++ ys), ?_, fun u hu => ?_⟩
        · simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right, hl, hr]
          rw [nodes, ite_eq_left ⟨rfl, rfl, rfl⟩, ex, ey]; rfl
        · rcases List.mem_cons.1 hu with rfl | hu
          · exact ⟨_, by have := hv; simpa only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right, hl, hr] using this, nofun⟩
          · rcases List.mem_append.1 hu with h | h
            · exact hx u h
            · exact hy u h
    · cases hn
/-- They are the value's. -/
theorem looked_at {fs : List (String × Ty)} {js vs k} (F : Fine W t d) (hm : (k, fs) ∈ d.ctors) (h : SameL W (fs.map (·.2)) js vs) {is f u} (hf : (f, u) ∈ looked is fs) :
    ∃ j v, ((fs.map (W.field ·.1)).zip vs).lookup (W.field f) = some v ∧ Same W u j v := by
  obtain ⟨n1, n2, _⟩ := F.names _ _ hm
  obtain ⟨j, v, _, h2, h3⟩ := field_get (g := W.field) h n1 n2 (lookup_of_mem n1 (List.mem_filter.1 hf).1)
  exact ⟨j, v, h2, h3⟩
end

end Leanto.Backend.Dyn
