import Leanto.Backend.Rust.RustEvals
import Leanto.Backend.Values
/-!
# How Rust holds a value

`Same W t w v` (Values.lean) says that `w`, a value of the proved tree, and `v`, one of the model of Rust (RustModel.lean), are the same value
of type `t`. Here: what Rust holds a value of each kind of type as, and what else `W.ok` asks of a module's types.
-/
namespace Leanto.Backend.Rust.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Leanto.Backend.Tree
open Code Model

abbrev W := Backend.Tree.W
def W.ctor (W : W) (d : Data) (k : String) : List String := base d ++ [W.variant k]
/-- A path of the file's own, and not one that the runtime has. -/
def isOwn : List String → Bool
  | [_] => true | [t, k] => !(k == "ZERO" && (t == "Nat" || t == "Int")) | _ => false
def isPair (p : List String) : Bool := isOwn p && p matches [_, _]
def W.own (W : W) (d : Data) : Bool :=
  (d.kind != .map || match d.ctors with | [_, (_, fs)] => decide (fs.map (·.1) = ["size", "key", "val", "left", "right"]) | _ => false) &&
  (d.shape != .struct || d.ctors.all fun (_, fs) => !fs.isEmpty || isOwn (base d)) &&
  (d.shape != .enum && d.shape != .union || d.ctors.all fun (k, fs) => !fs.isEmpty || isPair (W.ctor d k)) &&
  decide (base d ≠ ["true"] ∧ base d ≠ ["false"] ∧ base d ≠ ["None"] ∧ d.kind ≠ .chars)
def W.ok (W : W) : Bool := W.okTypes && W.types.list.all fun (_, d) => W.own d
/-- Names that no variable has: those of functions, and of what is written by one name. -/
def W.reserved (W : W) : List String :=
  ["true", "false", "None", "Some"] ++ W.fns.list.map (·.2) ++ W.types.list.flatMap fun (_, d) => match base d with | [x] => [x] | _ => []

instance : Held Val (List String) where
  jnat n := .rnat (natOf n)
  jint i := .rint (intOf i)
  nat := .nat
  int := .int
  str := .str
  chr := .chr
  u := .u
  bool := .bool
  fn := .fn
  arr := .arr
  list := .list
  chars cs := .list (cs.map .chr)
  none := .none
  some := .some
  leaf := .leaf
  node _ _ fs vs := .data ["rt", "Node"] ((fs.map (·.1)).zip vs)
  pair := .tuple
  data := .data
  base := base
  ctor := W.ctor
  ctor_fns := rfl
  nat_inj := by simp
  int_inj := by simp
  str_inj := by simp
  chr_inj := by simp
  u_inj := by simp
  bool_inj := by simp
  fn_inj := by simp
  arr_inj := by simp
  list_inj := by simp
  chars_inj h := by simpa [List.map_inj_right (f := Val.chr) (fun _ _ => Val.chr.inj)] using h
  some_inj := by simp
  not_none := nofun
  not_leaf := nofun
  node_inj h h' e := zip_snd (by simpa using h) (by simpa using h') (Val.data.inj e).2
  pair_inj _ _ e := Val.tuple.inj e
  data_inj := by simp
  ctor_inj h := by simpa [W.ctor] using h
  ok := W.ok
  okTypes h := by simp only [W.ok, Bool.and_eq_true] at h; exact h.1

abbrev Same (W : W) : Ty → J → Val → Prop := Backend.Tree.Same W
abbrev SameL (W : W) : List Ty → List J → List Val → Prop := Backend.Tree.SameL W

/-- What `W.ok` says of a type. -/
structure Fine (W : W) (t : Ty) (d : Data) : Prop extends Backend.Tree.Fine W t d where
  node : d.kind = .map → ∃ n k fs, d.ctors = [(n, []), (k, fs)] ∧ fs.map (·.1) = ["size", "key", "val", "left", "right"]
  ownBase : d.shape = .struct → ∀ k, (k, []) ∈ d.ctors → isOwn (base d) = true
  own : d.shape = .enum ∨ d.shape = .union → ∀ k, (k, []) ∈ d.ctors → isPair (W.ctor d k) = true
  reserved : ∀ x, base d = [x] → x ∈ W.reserved
  plainName : ∀ x, base d = [x] → x ∉ ["true", "false", "None"]
  noChars : d.kind ≠ .chars
theorem W.fine {W : Tree.W} (h : W.ok = true) {t d} (hd : W.data t = some d) : Fine W t d := by
  have F := Backend.Tree.W.fine (V := Val) h hd
  unfold Backend.Tree.W.data at hd; split at hd <;> try cases hd
  have hm := Table.mem hd
  simp only [Tree.W.ok, Bool.and_eq_true] at h
  have h := List.all_eq_true.1 h.2 _ hm
  simp only [Tree.W.own, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨F, fun e => ?_, fun e k hk => ?_, fun e k hk => ?_, fun x hx => ?_, fun x hx => ?_, h4.2.2.2⟩
  · obtain ⟨n, k, fs, hc⟩ := F.map e
    have := h1.resolve_left (· e); rw [hc] at this
    exact ⟨n, k, fs, hc, by simpa using this⟩
  · simpa using List.all_eq_true.1 (h2.resolve_left (· e)) _ hk
  · simpa using List.all_eq_true.1 (h3.resolve_left fun ⟨a, b⟩ => e.elim a b) _ hk
  · exact List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hm, by simp [hx]⟩)
  · rw [hx] at h4; simp only [ne_eq, List.cons.injEq, and_true] at h4; simp [h4]

restate same_opt same_list same_map same_plain same_boolTy same_nat same_int same_str same_chr same_u same_arr plain_of not_bool is_union elem_of list_of list_each ctor_inj for Val

end Leanto.Backend.Rust.Tree
