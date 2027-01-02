import Leanto.Backend.Go.GoEvals
import Leanto.Backend.Values
/-!
# How Go holds a value

`Same W t w v` (Values.lean) says that `w`, a value of the proved tree, and `v`, one of the model of Go (GoModel.lean), are the same value of
type `t`. Here: what Go holds a value of each kind of type as, and what else `W.ok` asks of a module's types.
-/
namespace Leanto.Backend.Go.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Tree
open RuntimeGo
open Check.Code Model

abbrev W := Backend.Tree.W
def W.ctor (W : W) (d : Data) (k : String) : String := d.base ++ W.variant k
/-- A structure's name that means a structure of its own: the runtime's types, and slices, are made otherwise. -/
def isOwn (t : String) : Bool :=
  !(["rt.Chars", "rt.Nat", "rt.Int", "rt.List", "rt.Pair", "true", "false", "nil"].contains t) && !['[', ']'].isPrefixOf t.toList
/-- The structures of a type are its own. -/
def W.own (W : W) (d : Data) : Bool :=
  (d.kind != .map && d.shape != .struct || isOwn d.base) && (d.shape != .enum && d.shape != .union || d.ctors.all fun (k, _) => isOwn (W.ctor d k))
def W.ok (W : W) : Bool := W.field "head" == "Head" && W.field "tail" == "Tail" && W.okTypes && W.types.list.all fun (_, d) => W.own d
/-- The names, besides those of the file, that code uses: no variable has one. -/
def builtins : List String :=
  ["uint8", "uint16", "uint32", "uint64", "rune"] ++ (["NatOf", "IntOf", "NatFromString", "IntFromString", "Same", "Some", "HostStr", "HostChar", "IsStr", "IsChar", "StrChars",
    "StrOfChars", "CharOfNat", "Len", "SetAt", "Push", "Append", "Slice", "OfList", "SliceOfChars", "ToList", "CharsOf", "Cons", "ConsChar", "PairOf",
    "Reverse", "ReverseOnto", "ReverseChars", "ReverseCharsOnto", "StrLt"].map ("rt." ++ ·))
/-- Names that no variable has. -/
def W.reserved (W : W) : List String :=
  ["true", "false", "nil", "_"] ++ builtins ++ W.fns.list.map (·.2) ++ W.types.list.flatMap fun (_, d) => if d.shape == .enum then d.ctors.map (W.ctor d ·.1) else []

theorem items_of : ∀ vs, items (ofItems vs) = some vs
  | [] => rfl
  | v :: vs => by simp [ofItems, items, Model.cons] ; exact items_of vs
instance : Held Val String where
  jnat n := .gnat (natOf n)
  jint i := .gint (intOwned i)
  nat := .nat
  int := .int
  str := .str
  chr := .chr
  u := .u
  bool := .bool
  fn := .fn
  arr := .arr
  list vs := ofItems vs
  chars := .chars
  none := .nil
  some := .ptr
  leaf := .nil
  node field d fs vs := .ptr (.data d.base ((fs.map (field ·.1)).zip vs))
  pair vs := .data "rt.Pair" (["A", "B"].zip vs)
  data := .data
  base d := d.base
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
  list_inj h := by simpa [items_of] using congrArg items h
  chars_inj := by simp
  some_inj := by simp
  not_none := nofun
  not_leaf := nofun
  node_inj h h' e := zip_snd (by simpa using h) (by simpa using h') (Val.data.inj (Val.ptr.inj e)).2
  pair_inj h h' e := zip_snd (fs := ["A", "B"]) h.symm h'.symm (Val.data.inj e).2
  data_inj := by simp
  ctor_inj h := by simpa [W.ctor] using h
  ok := W.ok
  okTypes h := by simp only [W.ok, Bool.and_eq_true] at h; exact h.1.2

abbrev Same (W : W) : Ty → J → Val → Prop := Backend.Tree.Same W
abbrev SameL (W : W) : List Ty → List J → List Val → Prop := Backend.Tree.SameL W

/-- What `W.ok` says of a type. -/
structure Fine (W : W) (t : Ty) (d : Data) : Prop extends Backend.Tree.Fine W t d where
  ownBase : d.kind = .map ∨ d.shape = .struct → isOwn d.base = true
  own : d.shape = .enum ∨ d.shape = .union → ∀ k ∈ d.ctors.map (·.1), isOwn (W.ctor d k) = true
theorem W.fine {W : Tree.W} (h : W.ok = true) {t d} (hd : W.data t = some d) : Fine W t d := by
  have F := Backend.Tree.W.fine (V := Val) h hd
  unfold Backend.Tree.W.data at hd; split at hd <;> try cases hd
  simp only [Tree.W.ok, Bool.and_eq_true] at h
  have h := List.all_eq_true.1 h.2 _ (Table.mem hd)
  simp only [Tree.W.own, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at h
  refine ⟨F, fun e => h.1.resolve_left fun ⟨a, b⟩ => e.elim a b, fun e k hk => ?_⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hk
  exact List.all_eq_true.1 (h.2.resolve_left fun ⟨a, b⟩ => e.elim a b) _ hp

restate same_opt same_list same_chars same_map same_plain same_boolTy same_nat same_int same_str same_chr same_u same_arr plain_of not_bool not_chars is_union elem_of list_of list_each ctor_inj for Val

theorem Same.held {W : Tree.W} {t w} {v : Val} (h : Same W t w v) : Model.held v = some v := by
  cases h with
  | cons => rfl
  | nil => rfl
  | _ => rfl
theorem SameL.held {W : Tree.W} : ∀ {ts ws} {vs : List Val}, SameL W ts ws vs → vs.mapM Model.held = some vs
  | _, _, _, .nil => rfl
  | _, _, _, .cons h hs => by rw [List.mapM_cons, Same.held h, SameL.held hs]; rfl

end Leanto.Backend.Go.Tree
