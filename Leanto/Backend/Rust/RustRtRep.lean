import Leanto.Backend.Rust.RustRtArray
import Leanto.Backend.Rust.RustRuntime
/-!
# What the runtime returns, of the values of a program

`Rep t v u`: `u`, a value of the runtime's code (RustRt.lean), is `v`, one of a program (RustModel.lean), as the type `t` has it: a
number is small or big, and a list is in blocks. An element of a list or of an array, and what a node holds, is of a type that the
functions of rt.rs know nothing of, so `el` has it as it is.

`Yields gs ts t vs v`: every one of `gs` returns `v`, however `vs` are held, and whatever `Arc::get_mut` and `Arc::try_unwrap` answer.
-/
namespace Leanto.Backend.Rust.Rt
open Correctness.Runtime Correctness.Runtime.Rust Correctness.Runtime.RustList
open Model (Val)
set_option maxRecDepth 8000

inductive T where
  | nat | int
  /-- a literal that is a `u64`, an `i64`, a `usize` -/
  | lit64 | liti64 | litsize
  /-- `u8` to `u64`; `usize` is 0 -/
  | u (w : Nat)
  | str | chr | bool | list | arr | vec
  /-- a map, and the node that one has which isn't empty -/
  | map | node
  | any
  deriving DecidableEq, Repr

/-- An element. -/
def el : Val → V
  | .chr n => if n.isValidChar then .c (Char.ofNat n) else .any (.chr n)
  | v => .any v
def uname (w : Nat) : String := if w = 0 then "usize" else if w = 8 then "u8" else if w = 16 then "u16" else if w = 32 then "u32" else "u64"
def nodeOf (fs : List (String × V)) : V := .o "Node" fs
def Rep : T → Val → V → Prop
  | .nat, .nat k, u => ∃ a : N, a.Ok ∧ a.val = k ∧ u = natV a
  | .int, .int i, u => ∃ a : Z, a.Ok ∧ a.val = i ∧ u = intV a
  | .lit64, .lit i, u => ∃ k : Nat, k < 2 ^ 64 ∧ i = k ∧ u = .i "u64" k
  | .liti64, .lit i, u => HostRust.I64 i ∧ u = .i "i64" i
  | .litsize, .lit i, u => ∃ k : Nat, k < 2 ^ 64 ∧ i = k ∧ u = .lit k
  | .u w, .u w' k, u => w' = w ∧ k < 2 ^ (if w = 0 then 64 else w) ∧ u = .i (uname w) k
  | .str, .str s, u => u = .s s.toList
  | .chr, .chr k, u => k.isValidChar ∧ u = .c (Char.ofNat k)
  | .bool, .bool b, u => u = .b b
  | .list, .list xs, u => ∃ l : L V, l.Ok ∧ l.val = xs.map el ∧ u = listV l
  | .arr, .arr xs, u => u = arrV (xs.map el)
  | .vec, .arr xs, u => u = .vec (xs.map el)
  | .map, .leaf, u => u = leafV
  | .map, .data p [(a, s), (b, k), (c, v), (d, l), (e, r)], u =>
    p = ["rt", "Node"] ∧ a = "size" ∧ b = "key" ∧ c = "val" ∧ d = "left" ∧ e = "right" ∧ u = nodeV (el s) (el k) (el v) (el l) (el r)
  | .node, .data p [(a, s), (b, k), (c, v), (d, l), (e, r)], u =>
    p = ["rt", "Node"] ∧ a = "size" ∧ b = "key" ∧ c = "val" ∧ d = "left" ∧ e = "right" ∧
      u = nodeOf [("size", el s), ("key", el k), ("val", el v), ("left", el l), ("right", el r)]
  | .any, v, u => u = el v
  | _, _, _ => False
inductive Reps : List T → List Val → List V → Prop where
  | nil : Reps [] [] []
  | cons {t ts v vs u us} : Rep t v u → Reps ts vs us → Reps (t :: ts) (v :: vs) (u :: us)

/-! ## One value has one meaning -/

theorem of_valid {k : Nat} (h : k.isValidChar) : (Char.ofNat k).toNat = k := by
  simp [Char.ofNat, h, Char.ofNatAux, Char.toNat]
theorem el_one {a b} (h : el a = el b) : a = b := by
  have c : ∀ {k v}, el v = .c (Char.ofNat k) → k.isValidChar → v = .chr k := by
    intro k v e hk
    cases v <;> simp only [el] at e <;> try (cases e; done)
    split at e
    · rename_i hv; have := congrArg Char.toNat (V.c.inj e); rw [of_valid hv, of_valid hk] at this; rw [this]
    · cases e
  have an : ∀ {v w}, el v = .any w → v = w := by
    intro v w e
    cases v <;> simp only [el] at e <;> first | (exact V.any.inj e) | (split at e; cases e; exact V.any.inj e)
  cases hb : el b with
  | c x =>
    cases b <;> simp only [el] at hb <;> try (cases hb; done)
    split at hb
    · rename_i hv; rw [show el (.chr _) = _ from ite_eq_left hv] at h; exact c h hv
    · cases hb
  | any w => rw [hb] at h; rw [an h, an hb]
  | _ => cases b <;> simp only [el] at hb <;> first | (cases hb; done) | (split at hb <;> cases hb)
theorem els_one : ∀ {xs ys : List Val}, xs.map el = ys.map el → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    rw [List.map_cons, List.map_cons] at h; obtain ⟨h1, h2⟩ := List.cons.inj h; rw [el_one h1, els_one h2]
theorem natV_one {a b : N} (h : natV a = natV b) : a = b := by
  cases a <;> cases b <;> simp [natV] at h <;> first | (rw [h]) | (rw [Int.natCast_inj.1 h])
theorem intV_one {a b : Z} (h : intV a = intV b) : a = b := by
  cases a <;> cases b <;> simp [intV] at h <;> rw [h]
theorem listV_one : ∀ {a b : L V}, listV a = listV b → a = b
  | .none, .none, _ => rfl
  | .none, .some _ _ _, h => by simp [listV] at h
  | .some _ _ _, .none, h => by simp [listV] at h
  | .some is t k, .some js u j, h => by
    simp only [listV, V.o.injEq, List.cons.injEq, Prod.mk.injEq, V.some.injEq, V.vec.injEq, V.i.injEq, true_and, and_true, Int.natCast_inj] at h
    obtain ⟨⟨rfl, h⟩, rfl⟩ := h; rw [listV_one h]
theorem Rep.map_is {v u} (h : Rep .map v u) : (v = .leaf ∧ u = leafV) ∨ ∃ s k x l r, v = .data ["rt", "Node"] [("size", s), ("key", k), ("val", x), ("left", l), ("right", r)] ∧
    u = nodeV (el s) (el k) (el x) (el l) (el r) := by
  unfold Rep at h
  split at h <;> first | (exact h.elim) | (simp only [reduceCtorEq] at *; done) | skip
  · exact .inl ⟨rfl, h⟩
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, h⟩ := h; exact .inr ⟨_, _, _, _, _, rfl, h⟩
theorem Rep.node_is {v u} (h : Rep .node v u) : ∃ s k x l r, v = .data ["rt", "Node"] [("size", s), ("key", k), ("val", x), ("left", l), ("right", r)] ∧
    u = nodeOf [("size", el s), ("key", el k), ("val", el x), ("left", el l), ("right", el r)] := by
  unfold Rep at h
  split at h <;> first | (exact h.elim) | (simp only [reduceCtorEq] at *; done) | skip
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, h⟩ := h; exact ⟨_, _, _, _, _, rfl, h⟩
theorem Rep.one {t a b u} (h : Rep t a u) (h' : Rep t b u) : a = b := by
  cases t
  case any => exact el_one (h.symm.trans h')
  case map =>
    rcases h.map_is with ⟨rfl, e⟩ | ⟨s, k, x, l, r, rfl, e⟩ <;> rcases h'.map_is with ⟨rfl, e'⟩ | ⟨s', k', x', l', r', rfl, e'⟩
    · rfl
    · have := e.symm.trans e'; simp [leafV, nodeV] at this
    · have := e.symm.trans e'; simp [leafV, nodeV] at this
    · have := e.symm.trans e'
      simp only [nodeV, V.o.injEq, List.cons.injEq, Prod.mk.injEq, V.some.injEq, true_and, and_true] at this
      obtain ⟨h1, h2, h3, h4, h5⟩ := this
      rw [el_one h1, el_one h2, el_one h3, el_one h4, el_one h5]
  case node =>
    obtain ⟨s, k, x, l, r, rfl, e⟩ := h.node_is; obtain ⟨s', k', x', l', r', rfl, e'⟩ := h'.node_is
    have := e.symm.trans e'
    simp only [nodeOf, V.o.injEq, List.cons.injEq, Prod.mk.injEq, true_and, and_true] at this
    obtain ⟨h1, h2, h3, h4, h5⟩ := this
    rw [el_one h1, el_one h2, el_one h3, el_one h4, el_one h5]
  all_goals cases a <;> first | exact h.elim | skip
  all_goals cases b <;> first | exact h'.elim | skip
  case nat => obtain ⟨x, _, rfl, e⟩ := h; obtain ⟨y, _, rfl, e'⟩ := h'; rw [natV_one (e.symm.trans e')]
  case int => obtain ⟨x, _, rfl, e⟩ := h; obtain ⟨y, _, rfl, e'⟩ := h'; rw [intV_one (e.symm.trans e')]
  case lit64 => obtain ⟨x, _, rfl, e⟩ := h; obtain ⟨y, _, rfl, e'⟩ := h'; rw [e] at e'; injection e' with _ e; rw [e]
  case liti64 => obtain ⟨_, e⟩ := h; obtain ⟨_, e'⟩ := h'; rw [e] at e'; injection e' with _ e; rw [e]
  case litsize => obtain ⟨x, _, rfl, e⟩ := h; obtain ⟨y, _, rfl, e'⟩ := h'; rw [e] at e'; injection e' with e; rw [e]
  case u => obtain ⟨rfl, _, e⟩ := h; obtain ⟨rfl, _, e'⟩ := h'; rw [e] at e'; injection e' with _ e; rw [Int.natCast_inj.1 e]
  case str => have := V.s.inj (h.symm.trans h'); rw [String.toList_inj.1 this]
  case chr => obtain ⟨v, e⟩ := h; obtain ⟨v', e'⟩ := h'; have := congrArg Char.toNat (V.c.inj (e.symm.trans e')); rw [of_valid v, of_valid v'] at this; rw [this]
  case bool => rw [V.b.inj (h.symm.trans h')]
  case list => obtain ⟨x, _, e1, e⟩ := h; obtain ⟨y, _, e1', e'⟩ := h'; have := listV_one (e.symm.trans e'); subst this; rw [els_one (e1.symm.trans e1')]
  case arr => have := h.symm.trans h'; simp [arrV] at this; rw [els_one this]
  case vec => rw [els_one (V.vec.inj (h.symm.trans h'))]

/-! ## Calls -/

/-- A way to call the files' code. -/
abbrev Run := Nat → Mod → List V → Option V
def named (f : String) : Run := fun n M us => call n M f us
def oper (o : String) : Run := fun n M us => match us with | [a, b] => op n M o a b | _ => Option.none
def meths (m : String) : Run := fun n M us => match us with | u :: us => meth n M u m "" us | _ => Option.none
/-- `x.to_string()`, which is what `fmt` writes. -/
def written (t : String) : Run := fun n M us => call n M s!"Display for {t}::fmt" (us ++ [.unit])
def const (x : String) : Run := fun n M us => match us with | [] => value (ev n M [] (.path x)) | _ => Option.none
def Yields (gs : List Run) (ts : List T) (t : T) (vs : List Val) (v : Val) : Prop :=
  ∀ g ∈ gs, ∀ al us, Reps ts vs us → Soon fun n => ∃ u, g n (rtMod al) us = .some u ∧ Rep t v u
theorem Yields.one {gs ts t vs a b} (h0 : gs ≠ []) (hh : ∃ us, Reps ts vs us) (x : Yields gs ts t vs a) (y : Yields gs ts t vs b) : a = b := by
  obtain ⟨us, r⟩ := hh
  obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil _ h0
  obtain ⟨k, h⟩ := (x g hg (fun _ _ => true) us r).and (y g hg (fun _ _ => true) us r)
  obtain ⟨⟨u, e, p⟩, ⟨w, e', p'⟩⟩ := h k (Nat.le_refl _)
  rw [e] at e'; cases e'; exact p.one p'

section
variable {g : Run} {t a b c d e r : T} {v w x y z q : Val}
theorem ret0 (h : ∀ al, Soon fun n => ∃ u, g n (rtMod al) [] = .some u ∧ Rep r q u) : Yields [g] [] r [] q := by
  intro g' hg al us hr; cases List.mem_singleton.1 hg; cases hr; exact h al
theorem ret1 (h : ∀ al u, Rep a v u → Soon fun n => ∃ s, g n (rtMod al) [u] = .some s ∧ Rep r q s) : Yields [g] [a] r [v] q := by
  intro g' hg al us hr; cases List.mem_singleton.1 hg; cases hr with | cons h1 hr => cases hr; exact h al _ h1
theorem ret2 (h : ∀ al u u', Rep a v u → Rep b w u' → Soon fun n => ∃ s, g n (rtMod al) [u, u'] = .some s ∧ Rep r q s) : Yields [g] [a, b] r [v, w] q := by
  intro g' hg al us hr; cases List.mem_singleton.1 hg
  cases hr with | cons h1 hr => cases hr with | cons h2 hr => cases hr; exact h al _ _ h1 h2
theorem ret3 (h : ∀ al u u' u'', Rep a v u → Rep b w u' → Rep c x u'' → Soon fun n => ∃ s, g n (rtMod al) [u, u', u''] = .some s ∧ Rep r q s) :
    Yields [g] [a, b, c] r [v, w, x] q := by
  intro g' hg al us hr; cases List.mem_singleton.1 hg
  cases hr with | cons h1 hr => cases hr with | cons h2 hr => cases hr with | cons h3 hr => cases hr; exact h al _ _ _ h1 h2 h3
end
/-- What takes `c` steps at the most. -/
theorem soon {p : Nat → Option V} {q : V → Prop} (c : Nat) {u} (h : ∀ n, p (n + c) = .some u) (hq : q u) : Soon fun n => ∃ u, p n = .some u ∧ q u :=
  .of c fun n => ⟨u, h n, hq⟩
end Leanto.Backend.Rust.Rt
