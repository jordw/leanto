import Leanto.Backend.Rows
import Lean.Elab.Command
/-!
# One value, in the proved tree and in Go or Rust

`Same W t w v`: `w`, a value of the proved tree (JS.lean), and `v`, one of the language's model, are the same value of type `t`. The
languages hold a value of each kind of type each in its own way, which `Held` says. `W.okTypes` is what the proofs ask of a module's types,
for the kernel to work out: names that differ, and constructors as each kind of type has them (`Fine`). Then what a value of each kind of
type is.

(Python, Ruby and Java hold an option as its value or `null`, and no object for it: Dyn/Same.lean.)
-/
namespace Leanto.Backend.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)

/-- A module's types, and the names of their fields and constructors. -/
structure W where
  types : Table Data
  field : String → String
  variant : String → String
  fns : Table String
  sigs : Table (List Ty × Ty)
def W.data (W : W) : Ty → Option Data | .data l => W.types.lookup l | _ => none
def Cx.w {β} (c : Cx β) : W := ⟨c.types, c.field, c.variant, c.fns, c.sigs⟩
theorem data_eq {β} {W : W} {c : Cx β} (hc : c.w = W) (t : Ty) : c.data t = W.data t := by rw [← hc]; cases t <;> rfl

/-! ## What is asked of a module's types -/

/-- The type that `l` names. -/
def W.okData (W : W) (l : String) (d : Data) : Bool :=
  (l == "Bool") == (d.shape == .bool) && (l != "Bool" || d.kind == .bool) &&
  decide (d.ctors.map (·.1)).Nodup && decide (d.ctors.map (W.variant ·.1)).Nodup &&
  (d.ctors.all fun (_, fs) => decide (fs.map (·.1)).Nodup && decide (fs.map (W.field ·.1)).Nodup && !(fs.map (·.1)).contains "tag") &&
  (d.shape == .nul) == (d.kind == .opt || d.kind == .list || d.kind == .map || d.kind == .chars) &&
  match d.kind with
  | .opt => match d.ctors with | [(_, []), (_, [_])] => true | _ => false
  | .list => match d.ctors with | [(_, []), (_, [(h, _), (t, u)])] => h == "head" && t == "tail" && decide (u = .data l) | _ => false
  | .chars => match d.ctors with | [(_, []), (_, [(h, u'), (t, u)])] => h == "head" && t == "tail" && decide (u' = .char) && decide (u = .data l) | _ => false
  | .map => match d.ctors with | [(_, []), _] => true | _ => false
  | _ => match d.shape with
    | .bool | .union => true
    | .pair => match d.ctors with | [(_, [_, _])] => true | _ => false
    | .struct => match d.ctors with | [_] => true | _ => false
    | .enum => d.ctors.all fun (_, fs) => fs.isEmpty
    | .opt | .nul => false
def W.okTypes (W : W) : Bool := W.types.list.all fun (l, d) => W.okData l d

/-- What `W.okTypes` says of a type. -/
structure Fine (W : W) (t : Ty) (d : Data) : Prop where
  ctors : (d.ctors.map (·.1)).Nodup
  variants : (d.ctors.map (W.variant ·.1)).Nodup
  names : ∀ k fs, (k, fs) ∈ d.ctors → (fs.map (·.1)).Nodup ∧ (fs.map (W.field ·.1)).Nodup ∧ "tag" ∉ fs.map (·.1)
  opt : d.kind = .opt → ∃ n k f u, d.ctors = [(n, []), (k, [(f, u)])]
  list : d.kind = .list → ∃ n k u, d.ctors = [(n, []), (k, [("head", u), ("tail", t)])]
  chars : d.kind = .chars → ∃ n k, d.ctors = [(n, []), (k, [("head", .char), ("tail", t)])]
  map : d.kind = .map → ∃ n k fs, d.ctors = [(n, []), (k, fs)]
  bool : t = boolTy → d.shape = .bool ∧ plain d
  pair : d.shape = .pair → ∃ k a b, d.ctors = [(k, [a, b])]
  struct : d.shape = .struct → ∃ k fs, d.ctors = [(k, fs)]
  enum : d.shape = .enum → ∀ k fs, (k, fs) ∈ d.ctors → fs = []
  noOpt : d.shape ≠ .opt
  shape : d.shape = .nul ↔ d.kind = .opt ∨ d.kind = .list ∨ d.kind = .map ∨ d.kind = .chars

theorem W.fineTypes {W : W} (h : W.okTypes = true) {t d} (hd : W.data t = some d) : Fine W t d := by
  unfold Tree.W.data at hd; split at hd <;> try cases hd
  rename_i l
  have h := List.all_eq_true.1 h _ (Table.mem hd)
  simp only [Tree.W.okData, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  have hs : d.shape = .nul ↔ d.kind = .opt ∨ d.kind = .list ∨ d.kind = .map ∨ d.kind = .chars := by
    cases e : d.shape <;> cases e' : d.kind <;> simp [e, e'] at h6 ⊢ <;> revert h6 <;> decide
  -- what the kinds that have a shape of their own don't settle
  have rest : d.shape ≠ .nul → (match d.shape with
      | .bool | .union => true
      | .pair => match d.ctors with | [(_, [_, _])] => true | _ => false
      | .struct => match d.ctors with | [_] => true | _ => false
      | .enum => d.ctors.all fun (_, fs) => fs.isEmpty
      | .opt | .nul => false) = true := by
    intro hn
    have hn := fun h => hn (hs.2 h)
    cases hk : d.kind <;> rw [hk] at h7 hn <;> first | exact h7 | exact absurd (by simp) hn
  refine ⟨h3, h4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hs⟩
  · intro k fs hm
    have := List.all_eq_true.1 h5 _ hm
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  · intro hk; rw [hk] at h7; dsimp only at h7; split at h7
    · rename_i e; exact ⟨_, _, _, _, e⟩
    · cases h7
  · intro hk; rw [hk] at h7; dsimp only at h7; split at h7
    · rename_i e; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h7
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h7; exact ⟨_, _, _, e⟩
    · cases h7
  · intro hk; rw [hk] at h7; dsimp only at h7; split at h7
    · rename_i e; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h7
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h7; exact ⟨_, _, e⟩
    · cases h7
  · intro hk; rw [hk] at h7; dsimp only at h7; split at h7
    · rename_i e; exact ⟨_, _, _, e⟩
    · cases h7
  · intro e; cases e
    simp only [beq_self_eq_true, bne_self_eq_false, Bool.false_or, beq_iff_eq] at h1 h2
    exact ⟨beq_iff_eq.1 h1.symm, by simp [plain, h2]⟩
  · intro e; have h := rest (by rw [e]; nofun); rw [e] at h; dsimp only at h; split at h
    · rename_i e; exact ⟨_, _, _, e⟩
    · cases h
  · intro e; have h := rest (by rw [e]; nofun); rw [e] at h; dsimp only at h; split at h
    · rename_i e; exact ⟨_, _, e⟩
    · cases h
  · intro e k fs hk; have h := rest (by rw [e]; nofun); rw [e] at h
    simpa using List.all_eq_true.1 h _ hk
  · intro e; have h := rest (by rw [e]; nofun); rw [e] at h; cases h

/-! ## Values -/

/-- How a language holds the values of each kind of type. `P`: what a class of values is called. -/
class Held (V : Type) (P : outParam Type) where
  /-- the proved tree's own numbers, which are as the language's runtime has them -/
  jnat : Nat → J
  jint : Int → J
  nat : Nat → V
  int : Int → V
  str : String → V
  chr : Nat → V
  u : Nat → Nat → V
  bool : Bool → V
  fn : Nat → V
  arr : List V → V
  list : List V → V
  /-- a list of characters, where that is a type of its own -/
  chars : List Nat → V
  none : V
  some : V → V
  /-- a map: empty, and a node of the type `d` with these fields, which `field` names -/
  leaf : V
  node (field : String → String) (d : Data) : List (String × Ty) → List V → V
  pair : List V → V
  data : P → List (String × V) → V
  /-- a structure's name, and that of the constructor `k` -/
  base : Data → P
  ctor : W → Data → String → P
  ctor_fns : ∀ {W d k fs}, ctor { W with fns := fs } d k = ctor W d k
  -- What is held tells what it is held for.
  nat_inj : ∀ {a b}, nat a = nat b → a = b
  int_inj : ∀ {a b}, int a = int b → a = b
  str_inj : ∀ {a b}, str a = str b → a = b
  chr_inj : ∀ {a b}, chr a = chr b → a = b
  u_inj : ∀ {w a b}, u w a = u w b → a = b
  bool_inj : ∀ {a b}, bool a = bool b → a = b
  fn_inj : ∀ {a b}, fn a = fn b → a = b
  arr_inj : ∀ {a b}, arr a = arr b → a = b
  list_inj : ∀ {a b}, list a = list b → a = b
  chars_inj : ∀ {a b}, chars a = chars b → a = b
  some_inj : ∀ {a b}, some a = some b → a = b
  not_none : ∀ {a}, none ≠ some a
  not_leaf : ∀ {f d fs vs}, leaf ≠ node f d fs vs
  node_inj : ∀ {f d fs vs vs'}, fs.length = vs.length → fs.length = vs'.length → node f d fs vs = node f d fs vs' → vs = vs'
  pair_inj : ∀ {a b}, a.length = 2 → b.length = 2 → pair a = pair b → a = b
  data_inj : ∀ {p q a b}, data p a = data q b → p = q ∧ a = b
  ctor_inj : ∀ {W d k k'}, ctor W d k = ctor W d k' → W.variant k = W.variant k'
  /-- what the language's proofs ask of a module: more than what is asked of its types here -/
  ok : W → Bool
  okTypes : ∀ {W}, ok W = true → W.okTypes = true
-- (`simp` writes out what a language's own instance says.)
attribute [simp] Held.jnat Held.jint Held.nat Held.int Held.str Held.chr Held.u Held.bool Held.fn Held.arr Held.list Held.chars Held.none
  Held.some Held.leaf Held.node Held.pair Held.data Held.base Held.ctor

variable {V P : Type} [H : Held V P]
mutual
inductive Same (W : W) : Ty → J → V → Prop where
  | nat {n} : Same W .nat (H.jnat n) (H.nat n)
  | int {i} : Same W .int (H.jint i) (H.int i)
  | str {s} : Same W .str (.str s) (H.str s)
  | chr {n : Nat} : n.isValidChar → Same W .char (.num n) (H.chr n)
  | u {w n} : n < 2 ^ w → Same W (.u w) (.num n) (H.u w n)
  | bool {b} : Same W boolTy (.bool b) (H.bool b)
  | fn {k a r} : Same W (.fn a r) (.fn k (.fn a r)) (H.fn k)
  | arr {t js vs} : SameL W (List.replicate js.length t) js vs → Same W (.arr t) (.arr js) (H.arr vs)
  | noChars {t d} : W.data t = .some d → d.kind = .chars → Same W t .null (H.chars [])
  | chars {t d n k j} {a : Nat} {cs} : W.data t = .some d → d.kind = .chars → d.ctors = [n, (k, [("head", .char), ("tail", t)])] →
      a.isValidChar → Same W t j (H.chars cs) → Same W t (.obj [("head", .num a), ("tail", j)]) (H.chars (a :: cs))
  | nil {t d} : W.data t = .some d → d.kind = .list → Same W t .null (H.list [])
  | cons {t d n k u h a j vs} : W.data t = .some d → d.kind = .list → d.ctors = [n, (k, [("head", u), ("tail", t)])] →
      Same W u h a → Same W t j (H.list vs) → Same W t (.obj [("head", h), ("tail", j)]) (H.list (a :: vs))
  | none {t d} : W.data t = .some d → d.kind = .opt → Same W t .null H.none
  | some {t d n k f u j v} : W.data t = .some d → d.kind = .opt → d.ctors = [n, (k, [(f, u)])] → Same W u j v →
      Same W t (.obj [(f, j)]) (H.some v)
  | leaf {t d} : W.data t = .some d → d.kind = .map → Same W t .null H.leaf
  | node {t d n k fs js vs} : W.data t = .some d → d.kind = .map → d.ctors = [n, (k, fs)] → SameL W (fs.map (·.2)) js vs →
      Same W t (.obj ((fs.map (·.1)).zip js)) (H.node W.field d fs vs)
  | pair {t d k fs js vs} : W.data t = .some d → plain d → d.shape = .pair → d.ctors = [(k, fs)] → SameL W (fs.map (·.2)) js vs →
      Same W t (.arr js) (H.pair vs)
  | enum {t d s} : W.data t = .some d → plain d → d.shape = .enum → s ∈ d.ctors.map (·.1) → Same W t (.str s) (H.data (H.ctor W d s) [])
  | struct {t d k fs js vs} : W.data t = .some d → plain d → d.shape = .struct → d.ctors = [(k, fs)] → SameL W (fs.map (·.2)) js vs →
      Same W t (.obj ((fs.map (·.1)).zip js)) (H.data (H.base d) ((fs.map (W.field ·.1)).zip vs))
  | union {t d k fs js vs} : W.data t = .some d → plain d → d.shape = .union → d.ctors.lookup k = .some fs → SameL W (fs.map (·.2)) js vs →
      Same W t (.obj (("tag", .str k) :: (fs.map (·.1)).zip js)) (H.data (H.ctor W d k) ((fs.map (W.field ·.1)).zip vs))
inductive SameL (W : W) : List Ty → List J → List V → Prop where
  | nil : SameL W [] [] []
  | cons {t ts j js v vs} : Same W t j v → SameL W ts js vs → SameL W (t :: ts) (j :: js) (v :: vs)
end

variable {W : W}
instance : Rows (V := V) (Same W) (SameL W) where
  nil := .nil
  cons := .cons
  inv h := by cases h <;> first | trivial | exact ⟨‹_›, ‹_›⟩
theorem SameL.length {ts js} {vs : List V} (h : SameL W ts js vs) : ts.length = js.length ∧ js.length = vs.length := rows_length h

/-- `W` where the functions have the names `fs`: each file has its own. -/
def W.names (W : Tree.W) (fs : Table String) : Tree.W := { W with fns := fs }
mutual
/-- How a value is held isn't a matter of the functions' names. -/
theorem Same.at (fs) {t w} {v : V} : Same W t w v → Same (W.names fs) t w v
  | .nat => .nat | .int => .int | .str => .str | .chr h => .chr h | .u h => .u h | .bool => .bool | .fn => .fn
  | .arr h => .arr (h.at fs)
  | .noChars a b => .noChars a b | .chars a b c d e => .chars a b c d (e.at fs)
  | .nil a b => .nil a b | .cons a b c d e => .cons a b c (d.at fs) (e.at fs)
  | .none a b => .none a b | .some a b c d => .some a b c (d.at fs)
  | .leaf a b => .leaf a b | .node a b c d => .node (W := W.names fs) a b c (d.at fs)
  | .pair a b c d e => .pair a b c d (e.at fs) | .enum a b c d => H.ctor_fns ▸ .enum (W := W.names fs) a b c d
  | .struct a b c d e => .struct (W := W.names fs) a b c d (e.at fs) | .union a b c d e => H.ctor_fns ▸ .union (W := W.names fs) a b c d (e.at fs)
theorem SameL.at (fs) {ts ws} {vs : List V} : SameL W ts ws vs → SameL (W.names fs) ts ws vs
  | .nil => .nil
  | .cons a b => .cons (a.at fs) (b.at fs)
end

/-! ## The values of each kind of type -/

section
variable {t : Ty} {d : Data} {w : J} {v : V}
theorem W.fine (hW : H.ok W = true) (hd : W.data t = some d) : Fine W t d := W.fineTypes (H.okTypes hW) hd
local macro "others" : tactic => `(tactic| first | (cases ‹W.data _ = some d›; done) | (simp_all [plain]; done))
theorem same_opt (hW : H.ok W = true) (h : Same W t w v) (hd : W.data t = some d) (hk : d.kind = .opt) :
    (w = .null ∧ v = H.none) ∨ ∃ n k f u j u', d.ctors = [n, (k, [(f, u)])] ∧ w = .obj [(f, j)] ∧ v = H.some u' ∧ Same W u j u' := by
  have hs := (W.fine hW hd).shape
  cases h with
  | none => exact .inl ⟨rfl, rfl⟩
  | some h1 _ h3 h4 => rw [hd] at h1; cases h1; exact .inr ⟨_, _, _, _, _, _, h3, rfl, rfl, h4⟩
  | bool => have hb := (W.fine hW hd).bool rfl; simp_all
  | _ => others
theorem same_list (hW : H.ok W = true) (h : Same W t w v) (hd : W.data t = some d) (hk : d.kind = .list) :
    (w = .null ∧ v = H.list []) ∨ ∃ n k u j a l us, d.ctors = [n, (k, [("head", u), ("tail", t)])] ∧ w = .obj [("head", j), ("tail", l)] ∧
      v = H.list (a :: us) ∧ Same W u j a ∧ Same W t l (H.list us) := by
  have hs := (W.fine hW hd).shape
  cases h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons h1 _ h3 h4 h5 => rw [hd] at h1; cases h1; exact .inr ⟨_, _, _, _, _, _, _, h3, rfl, rfl, h4, h5⟩
  | bool => have hb := (W.fine hW hd).bool rfl; simp_all
  | _ => others
theorem same_chars (hW : H.ok W = true) (h : Same W t w v) (hd : W.data t = some d) (hk : d.kind = .chars) :
    (w = .null ∧ v = H.chars []) ∨ ∃ n k l cs, ∃ a : Nat, d.ctors = [n, (k, [("head", .char), ("tail", t)])] ∧ w = .obj [("head", .num a), ("tail", l)] ∧
      v = H.chars (a :: cs) ∧ a.isValidChar ∧ Same W t l (H.chars cs) := by
  have hs := (W.fine hW hd).shape
  cases h with
  | noChars => exact .inl ⟨rfl, rfl⟩
  | chars h1 _ h3 h4 h5 => rw [hd] at h1; cases h1; exact .inr ⟨_, _, _, _, _, h3, rfl, rfl, h4, h5⟩
  | bool => have hb := (W.fine hW hd).bool rfl; simp_all
  | _ => others
theorem same_map (hW : H.ok W = true) (h : Same W t w v) (hd : W.data t = some d) (hk : d.kind = .map) :
    (w = .null ∧ v = H.leaf) ∨ ∃ n k fs js vs, d.ctors = [n, (k, fs)] ∧ w = .obj ((fs.map (·.1)).zip js) ∧
      v = H.node W.field d fs vs ∧ SameL W (fs.map (·.2)) js vs := by
  have hs := (W.fine hW hd).shape
  cases h with
  | leaf => exact .inl ⟨rfl, rfl⟩
  | node h1 _ h3 h4 => rw [hd] at h1; cases h1; exact .inr ⟨_, _, _, _, _, h3, rfl, rfl, h4⟩
  | bool => have hb := (W.fine hW hd).bool rfl; simp_all
  | _ => others
theorem not_chars (hW : H.ok W = true) (hd : W.data t = some d) (hs : d.shape ≠ .nul) : d.kind ≠ .chars := fun e =>
  hs ((W.fine hW hd).shape.2 (.inr (.inr (.inr e))))
theorem plain_of (hW : H.ok W = true) (hd : W.data t = some d) (hs : d.shape ≠ .nul) : plain d := by
  have := (W.fine hW hd).shape
  exact ⟨fun e => hs (this.2 (.inl e)), fun e => hs (this.2 (.inr (.inl e))), fun e => hs (this.2 (.inr (.inr (.inl e))))⟩
theorem not_bool (hW : H.ok W = true) (hd : W.data t = some d) (hs : d.shape ≠ .bool) : t ≠ boolTy := fun e => hs ((W.fine hW hd).bool e).1
/-- What a value is of a type that holds fields. -/
theorem same_plain (hW : H.ok W = true) (h : Same W t w v) (hd : W.data t = some d) (hk : plain d) (hc : d.kind ≠ .chars) (hb : t ≠ boolTy) :
    (∃ k fs js vs, d.shape = .pair ∧ d.ctors = [(k, fs)] ∧ SameL W (fs.map (·.2)) js vs ∧ w = .arr js ∧ v = H.pair vs) ∨
    (∃ s, d.shape = .enum ∧ s ∈ d.ctors.map (·.1) ∧ w = .str s ∧ v = H.data (H.ctor W d s) []) ∨
    (∃ k fs js vs, d.shape = .struct ∧ d.ctors = [(k, fs)] ∧ SameL W (fs.map (·.2)) js vs ∧ w = .obj ((fs.map (·.1)).zip js) ∧
      v = H.data (H.base d) ((fs.map (W.field ·.1)).zip vs)) ∨
    ∃ k fs js vs, d.shape = .union ∧ d.ctors.lookup k = some fs ∧ SameL W (fs.map (·.2)) js vs ∧ w = .obj (("tag", .str k) :: (fs.map (·.1)).zip js) ∧
      v = H.data (H.ctor W d k) ((fs.map (W.field ·.1)).zip vs) := by
  cases h with
  | pair h1 _ h3 h4 h5 => rw [hd] at h1; cases h1; exact .inl ⟨_, _, _, _, h3, h4, h5, rfl, rfl⟩
  | enum h1 _ h3 h4 => rw [hd] at h1; cases h1; exact .inr (.inl ⟨_, h3, h4, rfl, rfl⟩)
  | struct h1 _ h3 h4 h5 => rw [hd] at h1; cases h1; exact .inr (.inr (.inl ⟨_, _, _, _, h3, h4, h5, rfl, rfl⟩))
  | union h1 _ h3 h4 h5 => rw [hd] at h1; cases h1; exact .inr (.inr (.inr ⟨_, _, _, _, h3, h4, h5, rfl, rfl⟩))
  | bool => exact absurd rfl hb
  | _ => others
theorem same_boolTy (hW : H.ok W = true) (h : Same W boolTy w v) : ∃ b, w = .bool b ∧ v = H.bool b := by
  generalize ht : boolTy = t at h
  cases h with
  | bool => exact ⟨_, rfl, rfl⟩
  | nat | int | str | chr | u | fn | arr => cases ht
  | noChars h | chars h | nil h | cons h | none h | some h | leaf h | node h | pair h | enum h | struct h | union h =>
    have hb := (W.fine hW h).bool ht.symm; have hs := (W.fine hW h).shape; simp_all [plain]

theorem same_nat (h : Same W .nat w v) : ∃ n, w = H.jnat n ∧ v = H.nat n := by
  cases h with | nat => exact ⟨_, rfl, rfl⟩ | _ => simp_all [Tree.W.data]
theorem same_int (h : Same W .int w v) : ∃ i, w = H.jint i ∧ v = H.int i := by
  cases h with | int => exact ⟨_, rfl, rfl⟩ | _ => simp_all [Tree.W.data]
theorem same_str (h : Same W .str w v) : ∃ s, w = .str s ∧ v = H.str s := by
  cases h with | str => exact ⟨_, rfl, rfl⟩ | _ => simp_all [Tree.W.data]
theorem same_chr (h : Same W .char w v) : ∃ n : Nat, n.isValidChar ∧ w = .num n ∧ v = H.chr n := by
  cases h with | chr h => exact ⟨_, h, rfl, rfl⟩ | _ => simp_all [Tree.W.data]
theorem same_u {k} (h : Same W (.u k) w v) : ∃ n, n < 2 ^ k ∧ w = .num n ∧ v = H.u k n := by
  cases h with | u h => exact ⟨_, h, rfl, rfl⟩ | _ => simp_all [Tree.W.data]
theorem same_fn {a r} (h : Same W (.fn a r) w v) : ∃ k, w = .fn k (.fn a r) ∧ v = H.fn k := by
  cases h with | fn => exact ⟨_, rfl, rfl⟩ | _ => simp_all [Tree.W.data]
theorem same_arr {u} (h : Same W (.arr u) w v) : ∃ js vs, w = .arr js ∧ v = H.arr vs ∧ Alls (SameL W) u js vs := by
  cases h with | arr h => exact ⟨_, _, rfl, rfl, h⟩ | _ => simp_all [Tree.W.data]

theorem one_of {α β} {g : α → β} : ∀ {l : List α} {a b}, (l.map g).Nodup → a ∈ l → b ∈ l → g a = g b → a = b
  | x :: l, a, b, hn, ha, hb, e => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 ha with ea | ha <;> rcases List.mem_cons.1 hb with eb | hb
    · rw [ea, eb]
    · exact absurd (List.mem_map.2 ⟨b, hb, by rw [← e, ea]⟩) hn.1
    · exact absurd (List.mem_map.2 ⟨a, ha, by rw [e, eb]⟩) hn.1
    · exact one_of hn.2 ha hb e
/-! ## Which constructor a value has -/

theorem is_union (hW : H.ok W = true) (h : Same W t w v) (hd : W.data t = some d) (hk : plain d) (hs : d.shape = .union) :
    ∃ k fs js vs, d.ctors.lookup k = some fs ∧ SameL W (fs.map (·.2)) js vs ∧ w = .obj (("tag", .str k) :: (fs.map (·.1)).zip js) ∧
      v = H.data (H.ctor W d k) ((fs.map (W.field ·.1)).zip vs) ∧ ∀ k', Is d k' w ↔ k' = k := by
  rcases same_plain hW h hd hk (not_chars hW hd (by rw [hs]; nofun)) (not_bool hW hd (by rw [hs]; nofun)) with
    ⟨_, _, _, _, e, _⟩ | ⟨_, e, _⟩ | ⟨_, _, _, _, e, _⟩ | ⟨k, fs, js, vs, _, h1, h2, rfl, rfl⟩
  iterate 3 · rw [hs] at e; cases e
  refine ⟨k, fs, js, vs, h1, h2, rfl, rfl, fun k' => ?_⟩
  rw [Is, ite_eq_right hk.1]
  constructor
  · rintro ⟨o, e, h⟩; cases e; simp [List.lookup] at h; exact h.symm
  · rintro rfl; exact ⟨_, rfl, by simp [List.lookup]⟩
/-- A value has one of the constructors, and only that. -/
theorem is_one (hW : H.ok W = true) (h : Same W t w v) (hd : W.data t = some d) (ht : tagged d) :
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
/-- What has a tag is of a type that has them. -/
theorem tag_tagged (hW : H.ok W = true) (h : Same W t w v) (hd : W.data t = some d) {o s} (hw : w = .obj o) (ho : o.lookup "tag" = some s) :
    plain d ∧ d.shape = .union := by
  have F := W.fine hW hd
  have fields : ∀ {k fs js}, (k, fs) ∈ d.ctors → w = .obj ((fs.map (·.1)).zip js) → False := fun hm e => by
    rw [hw] at e; cases e; rw [zip_none (F.names _ _ hm).2.2] at ho; cases ho
  have named : ∀ {j l}, w = .obj [("head", j), ("tail", l)] → False := fun e => by rw [hw] at e; cases e; simp [List.lookup] at ho
  have null : w ≠ .null := by rw [hw]; nofun
  by_cases hk : d.kind = .opt
  · rcases same_opt hW h hd hk with ⟨e, _⟩ | ⟨n, k, f, u, j, _, hc, e, _⟩
    · exact absurd e null
    · exact (fields (k := k) (fs := [(f, u)]) (js := [j]) (by simp [hc]) e).elim
  by_cases hk' : d.kind = .list
  · rcases same_list hW h hd hk' with ⟨e, _⟩ | ⟨_, _, _, _, _, _, _, _, e, _⟩
    · exact absurd e null
    · exact (named e).elim
  by_cases hc' : d.kind = .chars
  · rcases same_chars hW h hd hc' with ⟨e, _⟩ | ⟨_, _, _, _, _, _, e, _⟩
    · exact absurd e null
    · exact (named e).elim
  by_cases hk'' : d.kind = .map
  · rcases same_map hW h hd hk'' with ⟨e, _⟩ | ⟨n, k, fs, _, _, hc, e, _⟩
    · exact absurd e null
    · exact (fields (k := k) (fs := fs) (by simp [hc]) e).elim
  have hp : plain d := ⟨hk, hk', hk''⟩
  refine ⟨hp, ?_⟩
  by_cases hb : t = boolTy
  · subst hb; obtain ⟨b, e, _⟩ := same_boolTy hW h; rw [hw] at e; cases e
  rcases same_plain hW h hd hp hc' hb with ⟨_, _, _, _, _, _, _, e, _⟩ | ⟨_, _, _, e, _⟩ | ⟨k, fs, _, _, _, hc, _, e, _⟩ | ⟨_, _, _, _, e, _⟩
  · rw [hw] at e; cases e
  · rw [hw] at e; cases e
  · exact (fields (k := k) (fs := fs) (by simp [hc]) e).elim
  · exact e
/-- What the proofs of Known.lean ask of values. -/
def Typed (V : Type) {P} [Held V P] (W : Tree.W) (t : Ty) (w : J) : Prop := ∃ v : V, Same W t w v
theorem same_kinds (hW : H.ok W = true) : Kinds W.data (Typed V W) where
  tag := fun ⟨_, h⟩ hd hw ho => .inl <| tag_tagged hW h hd hw ho
  one := fun ⟨_, h⟩ hd ht => is_one hW h hd ht

theorem ctor_inj (hW : H.ok W = true) (hd : W.data t = some d) {k k'} (h : k ∈ d.ctors.map (·.1)) (h' : k' ∈ d.ctors.map (·.1))
    (e : H.ctor W d k = H.ctor W d k') : k = k' := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h'
  exact congrArg Prod.fst (one_of (g := fun p => W.variant p.1) (W.fine hW hd).variants ha hb (H.ctor_inj e))

/-! ## A value of the language is one of the proved tree -/

theorem zip_inj {ts js js'} {vs vs' : List V} {fs : List String} (hl : fs.length = ts.length) (h : SameL W ts js vs) (h' : SameL W ts js' vs')
    (e : fs.zip vs = fs.zip vs') : vs = vs' :=
  zip_snd (hl.trans (h.length.1.trans h.length.2)) (hl.trans (h'.length.1.trans h'.length.2)) e
mutual
/-- What the language holds says what the proved tree holds. -/
theorem Same.unique (hW : H.ok W = true) {t w w'} {u : V} : Same W t w u → Same W t w' u → w = w'
  | .nat, h' => by obtain ⟨_, rfl, e⟩ := same_nat h'; rw [H.nat_inj e]
  | .int, h' => by obtain ⟨_, rfl, e⟩ := same_int h'; rw [H.int_inj e]
  | .str, h' => by obtain ⟨_, rfl, e⟩ := same_str h'; rw [H.str_inj e]
  | .chr _, h' => by obtain ⟨_, _, rfl, e⟩ := same_chr h'; rw [H.chr_inj e]
  | .u _, h' => by obtain ⟨_, _, rfl, e⟩ := same_u h'; rw [H.u_inj e]
  | .bool, h' => by obtain ⟨_, rfl, e⟩ := same_boolTy hW h'; rw [H.bool_inj e]
  | .fn, h' => by obtain ⟨_, rfl, e⟩ := same_fn h'; rw [H.fn_inj e]
  | .arr h, h' => by
    obtain ⟨js, vs, rfl, e, b⟩ := same_arr h'
    cases H.arr_inj e
    have l := h.length.2.trans (Alls.length b).symm
    unfold Alls at b; rw [← l] at b
    rw [SameL.unique hW h b]
  | .noChars hd hk, h' => by
    rcases same_chars hW h' hd hk with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, e, _⟩
    · rfl
    · cases H.chars_inj e
  | .chars hd hk _ _ h, h' => by
    rcases same_chars hW h' hd hk with ⟨_, e⟩ | ⟨_, _, _, _, _, _, rfl, e, _, h2⟩
    · cases H.chars_inj e
    · cases H.chars_inj e; rw [Same.unique hW h h2]
  | .nil hd hk, h' => by
    rcases same_list hW h' hd hk with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, e, _⟩
    · rfl
    · cases H.list_inj e
  | .cons hd hk hc h1 h2, h' => by
    rcases same_list hW h' hd hk with ⟨_, e⟩ | ⟨_, _, _, _, _, _, _, hc', rfl, e, h1', h2'⟩
    · cases H.list_inj e
    · cases H.list_inj e; rw [hc] at hc'; cases hc'; rw [Same.unique hW h1 h1', Same.unique hW h2 h2']
  | .none hd hk, h' => by
    rcases same_opt hW h' hd hk with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, e, _⟩
    · rfl
    · exact absurd e H.not_none
  | .some hd hk hc h, h' => by
    rcases same_opt hW h' hd hk with ⟨_, e⟩ | ⟨_, _, _, _, _, _, hc', rfl, e, h2⟩
    · exact absurd e.symm H.not_none
    · cases H.some_inj e; rw [hc] at hc'; cases hc'; rw [Same.unique hW h h2]
  | .leaf hd hk, h' => by
    rcases same_map hW h' hd hk with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, e, _⟩
    · rfl
    · exact absurd e H.not_leaf
  | .node hd hk hc h, h' => by
    rcases same_map hW h' hd hk with ⟨_, e⟩ | ⟨_, _, _, _, _, hc', rfl, e, h2⟩
    · exact absurd e.symm H.not_leaf
    · rw [hc] at hc'; cases hc'
      have l := h.length; have l' := h2.length; simp only [List.length_map] at l l'
      cases H.node_inj (l.1.trans l.2) (l'.1.trans l'.2) e; rw [SameL.unique hW h h2]
  | .pair (fs := fs) hd hp hs hc h, h' => by
    rcases same_plain hW h' hd hp (not_chars hW hd (by rw [hs]; nofun)) (not_bool hW hd (by rw [hs]; nofun)) with
      ⟨_, _, _, _, _, hc', h2, rfl, e⟩ | ⟨_, e, _⟩ | ⟨_, _, _, _, e, _⟩ | ⟨_, _, _, _, e, _⟩ <;> try (rw [hs] at e; cases e)
    rw [hc] at hc'; cases hc'
    have two : (fs.map (·.2)).length = 2 := by obtain ⟨_, _, _, e'⟩ := (W.fine hW hd).pair hs; rw [hc] at e'; cases e'; rfl
    have l := h.length; have l' := h2.length
    cases H.pair_inj (l.2.symm.trans (l.1.symm.trans two)) (l'.2.symm.trans (l'.1.symm.trans two)) e; rw [SameL.unique hW h h2]
  | .enum hd hp hs hm, h' => by
    rcases same_plain hW h' hd hp (not_chars hW hd (by rw [hs]; nofun)) (not_bool hW hd (by rw [hs]; nofun)) with
      ⟨_, _, _, _, e, _⟩ | ⟨_, _, hm', rfl, e⟩ | ⟨_, _, _, _, e, _⟩ | ⟨_, _, _, _, e, _⟩ <;> try (rw [hs] at e; cases e)
    rw [ctor_inj hW hd hm hm' (H.data_inj e).1]
  | .struct hd hp hs hc h, h' => by
    rcases same_plain hW h' hd hp (not_chars hW hd (by rw [hs]; nofun)) (not_bool hW hd (by rw [hs]; nofun)) with
      ⟨_, _, _, _, e, _⟩ | ⟨_, e, _⟩ | ⟨_, _, _, _, _, hc', h2, rfl, e⟩ | ⟨_, _, _, _, e, _⟩ <;> try (rw [hs] at e; cases e)
    rw [hc] at hc'; cases hc'
    cases zip_inj (by simp) h h2 (H.data_inj e).2; rw [SameL.unique hW h h2]
  | .union hd hp hs hc h, h' => by
    obtain ⟨_, _, _, _, hc', h2, rfl, e, _⟩ := is_union hW h' hd hp hs
    cases ctor_inj hW hd (List.mem_map_of_mem (f := (·.1)) (lookup_mem hc)) (List.mem_map_of_mem (f := (·.1)) (lookup_mem hc')) (H.data_inj e).1
    rw [hc] at hc'; cases hc'
    cases zip_inj (by simp) h h2 (H.data_inj e).2; rw [SameL.unique hW h h2]
theorem SameL.unique (hW : H.ok W = true) {ts ws ws'} {us : List V} : SameL W ts ws us → SameL W ts ws' us → ws = ws'
  | .nil, h' => by cases h'; rfl
  | .cons a b, h' => by cases h' with | cons a' b' => rw [Same.unique hW a a', SameL.unique hW b b']
end

/-! ## Lists -/

/-- What a list's type is. -/
theorem elem_of {β} {c : Cx β} (hc : c.w = W) (hW : H.ok W = true) {u} (h : elemOf c t = some u) :
    ∃ d n k, W.data t = some d ∧ d.ctors = [n, (k, [("head", u), ("tail", t)])] ∧ (d.kind = .list ∨ d.kind = .chars ∧ u = .char) := by
  simp only [elemOf, Option.bind_eq_bind, Option.bind_eq_some_iff, data_eq hc] at h
  obtain ⟨d, hd, h⟩ := h
  split at h <;> try cases h
  rename_i hk; simp only [Bool.or_eq_true, beq_iff_eq] at hk
  rcases hk with hk | hk
  · obtain ⟨n, k, u', hc'⟩ := (W.fine hW hd).list hk
    rw [hc'] at h; simp at h; subst h
    exact ⟨d, _, k, hd, hc', .inl hk⟩
  · obtain ⟨n, k, hc'⟩ := (W.fine hW hd).chars hk
    rw [hc'] at h; simp at h; subst h
    exact ⟨d, _, k, hd, hc', .inr ⟨hk, rfl⟩⟩
theorem list_of {n k u js} {vs : List V} (hd : W.data t = some d) (hk : d.kind = .list) (hc : d.ctors = [n, (k, [("head", u), ("tail", t)])])
    (h : Alls (SameL W) u js vs) : Same W t (jlist js) (H.list vs) :=
  Alls.ind (P := fun js vs => Same W t (jlist js) (H.list vs)) (.nil hd hk) (fun a _ b => .cons hd hk hc a b) h
theorem list_each (hW : H.ok W = true) {n k u} (hd : W.data t = some d) (hk : d.kind = .list) (hc : d.ctors = [n, (k, [("head", u), ("tail", t)])]) :
    ∀ {w} {v : V}, Same W t w v → ∃ js vs, w.list? = some js ∧ v = H.list vs ∧ Alls (SameL W) u js vs := by
  intro w v h
  generalize hs : sizeOf w = m
  induction m using Nat.strongRecOn generalizing w v with
  | _ m ih =>
    rcases same_list hW h hd hk with ⟨rfl, rfl⟩ | ⟨_, _, _, _, a, _, _, hc', rfl, rfl, h1, h2⟩
    · exact ⟨[], [], rfl, rfl, .nil⟩
    · rw [hc] at hc'; simp at hc'; obtain ⟨_, _, rfl⟩ := hc'
      obtain ⟨js, vs, e1, e2, b⟩ := ih _ (by subst hs; simp; omega) h2 rfl
      cases H.list_inj e2
      exact ⟨_, a :: _, by simp [J.list?, e1], rfl, .cons h1 b⟩
end

/-! ## For one language

What is said above of `Held` is said in a language's proofs of the values themselves. -/

open Lean Elab Command Meta in
/-- `restate a b for V`: the theorems `a` and `b` of this file about the values `V`, with what `Held V` says written out. -/
elab "restate " ids:ident+ " for " v:ident : command => liftTermElabM do
  let V := mkConst (← realizeGlobalConstNoOverloadWithInfo v)
  let P ← mkFreshExprMVar (mkSort 1)
  let H ← synthInstance (← mkAppM ``Held #[V, P])
  let P ← instantiateMVars P
  for id in ids do
    let from_ := (``Tree.Same).getPrefix ++ id.getId
    let e := mkApp3 (mkConst from_) V P H
    let type ← transform (← instantiateForall (← getConstInfo from_).type #[V, P, H]) (pre := fun e => do
      match ← unfoldProjInst? e with
      | some e => return .visit e.headBeta
      | none => return .continue)
    let name := (← getCurrNamespace) ++ id.getId
    addDecl (.thmDecl { name, levelParams := [], type, value := e })
    addDeclarationRangesFromSyntax name id
end Leanto.Backend.Tree
