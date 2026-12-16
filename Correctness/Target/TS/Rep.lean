import Correctness.Target.TS.Mono
import Leanto.IR.Eval
import Leanto.Backend.TSLower
import Leanto.Backend.TSCheck

/-!
# IR values and their TypeScript representations (proofs-0.8, link 3)

`Rep ty v t`: the TypeScript value `t` is how the generated code represents the
IR value `v` (`docs/design.md` §3.3), at the types `ty` of the program:

* `Nat`, `Int` and the fixed widths are `bigint`; `Char` and `String` strings;
  `Unit` is `undefined`; a pair is a two-element array;
* a list is a chain of cons cells (`chainOf`, runtime.ts `List`) and an array a JavaScript
  array; nothing else represents either (TypeScript's lowering keeps the conversions between
  them, `seqKinds`, so an IR value's kind is its type's);
* `Except` is `{ ok: a }` or `{ error: e }`;
* a structure is an object of its fields (its constructor is named `mk`, as the lowering writes
  it, and the translator refuses a `match` with an arm named `mk`: so no arm of a `match` of an
  enum or a union is taken by a structure value); an enum value is the string of its
  constructor; a union value is an object with the constructor's JSON `tag`.

An `Option` is the Core IR's tagged value at every type: `{ tag: "none" }` or
`{ tag: "some", val }` (runtime.ts, "Lists and options"). An enum or union
value is represented only when its constructor is one of the declaration's and
the declaration's tags are all different, which is what makes a `switch` on the
tag choose the arm a `match` on the constructor chooses.
-/

namespace Correctness.Target.TS

open Leanto.IR
open Leanto.Backend.TS.Lower
open Lean (Name)
open Leanto.IR.Eval (Val)

/-- The declarations of the program's types. -/
abbrev Types := Std.HashMap Name TypeDecl

/-- Whether a declaration is an enum (its values are strings) and not a union (objects with a tag). -/
def isEnumB : TypeDecl → Bool
  | .enum .. => true
  | _ => false

/-- Every constructor of an enum or a union of the program, with the string the generated code
gives it (`ctorStr`) and whether it is an enum's. -/
def ctorLabels (ty : Types) : List (String × String × Bool) :=
  ty.toList.flatMap fun (_, d) => (ctorNames d).map fun c => (c, ctorStr d c, isEnumB d)

theorem mem_ctorLabels {ty : Types} {n : Name} {d : TypeDecl} (h : ty.get? n = some d) {c : String}
    (hc : c ∈ ctorNames d) : (c, ctorStr d c, isEnumB d) ∈ ctorLabels ty := by
  unfold ctorLabels
  have : (n, d) ∈ ty.toList := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (by simpa using h)
  simp only [List.mem_flatMap, List.mem_map]
  exact ⟨(n, d), this, c, hc, rfl⟩

namespace K
open Leanto.Backend.TS.Check (Kind)

/-- The fact a kind states of a host value. -/
def KOk : Kind → TVal → Prop
  | .any, _ => True
  | .solid, t => t ≠ .null ∧ t ≠ .undef
  | .ubig b, t => ∃ i : Int, t = .big i ∧ 0 ≤ i ∧ i < 2 ^ b
  | .sbig b, t => ∃ i : Int, t = .big i ∧ -(2 ^ (b - 1)) ≤ i ∧ i < 2 ^ (b - 1)
  | .lst, t => ∃ xs, t = chainOf xs
  | .jarr, t => ∃ xs, t = .arr xs
  | .opt, t => t = .obj (some "none") [] ∨ ∃ x, t = .obj (some "some") [("val", x)]
  | .unbound, _ => False
  | .estr, t => ∃ s, t = .str s

/-- What a kind states of the IR value: `lst`, a list. (A chain of cons cells represents
only a list, but a union value whose tags are `nil` and `cons` has the same host form: the
kind of a variable a `match` reads as a list says the IR value is one.) -/
def KV : Kind → Val → Prop
  | .lst, v => ∃ xs, v = .list xs
  | .opt, v => ∃ o, v = .opt o
  | _, _ => True

end K

mutual
inductive Rep (ty : Types) : Val → TVal → Prop
  | nat (n : Nat) : Rep ty (.nat n) (.big n)
  | int (i : Int) : Rep ty (.int i) (.big i)
  | uint (b n : Nat) : Rep ty (.uint b n) (.big n)
  | sint (b : Nat) (i : Int) : Rep ty (.sint b i) (.big i)
  | bool (b : Bool) : Rep ty (.bool b) (.bool b)
  | str (s : String) : Rep ty (.str s) (.str s)
  | char (c : Char) : Rep ty (.char c) (.str (String.singleton c))
  | unit : Rep ty .unit .undef
  | undef : Rep ty .undef .undef
  /-- `none` is `{ tag: "none" }`; `some v` is `{ tag: "some", val }` (`rt.none`, `rt.some`). -/
  | optNone : Rep ty (.opt none) (.obj (some "none") [])
  | optSome {v : Val} {t : TVal} : Rep ty v t → Rep ty (.opt (some v)) (.obj (some "some") [("val", t)])
  /-- A list is a chain of cons cells. -/
  | list {xs : List Val} {txs : List TVal} : RepL ty xs txs → Rep ty (.list xs) (chainOf txs)
  /-- An array is a JavaScript array. -/
  | array {xs : Array Val} {txs : List TVal} : RepL ty xs.toList txs → Rep ty (.array xs) (.arr txs)
  | prod {a b : Val} {ta tb : TVal} : Rep ty a ta → Rep ty b tb → Rep ty (.prod a b) (.arr [ta, tb])
  | exOk {a : Val} {ta : TVal} : Rep ty a ta → Rep ty (.exc (.ok a)) (.obj none [("ok", ta)])
  | exErr {a : Val} {ta : TVal} : Rep ty a ta → Rep ty (.exc (.error a)) (.obj none [("error", ta)])
  | struct {n : Name} {c : String} {fs : List (String × Val)} {tfs : List (String × TVal)}
      {nm : Name} {ps : List String} {fl : List Field}
      (h : ty.get? n = some (.struct nm ps fl))
      (hc : c = "mk") :
      RepF ty fs tfs → Rep ty (.rec_ n c fs) (.obj none tfs)
  | enum {n : Name} {c : String} {nm : Name} {cs ts : List String}
      (h : ty.get? n = some (.enum nm cs ts)) (hc : c ∈ cs)
      (ht : tagsDistinct (.enum nm cs ts) = true) :
      Rep ty (.rec_ n c []) (.str (ctorStr (.enum nm cs ts) c))
  | union {n : Name} {c : String} {fs : List (String × Val)} {tfs : List (String × TVal)}
      {nm : Name} {ps : List String} {cts : List Ctor}
      (h : ty.get? n = some (.union nm ps cts)) (hc : c ∈ cts.map (·.name))
      (ht : tagsDistinct (.union nm ps cts) = true) :
      RepF ty fs tfs → Rep ty (.rec_ n c fs) (.obj (some (ctorStr (.union nm ps cts) c)) tfs)

inductive RepL (ty : Types) : List Val → List TVal → Prop
  | nil : RepL ty [] []
  | cons {v : Val} {t : TVal} {vs : List Val} {ts : List TVal} :
      Rep ty v t → RepL ty vs ts → RepL ty (v :: vs) (t :: ts)

inductive RepF (ty : Types) : List (String × Val) → List (String × TVal) → Prop
  | nil : RepF ty [] []
  /-- Each field holds a value of the kind of its name (`fieldKind`: a construction checks it). -/
  | cons {n : String} {v : Val} {t : TVal} {vs : List (String × Val)} {ts : List (String × TVal)}
      (hn : n ≠ "tag_") :
      Rep ty v t → K.KOk (Leanto.Backend.TS.Check.fieldKind ty n) t →
      K.KV (Leanto.Backend.TS.Check.fieldKind ty n) v →
      RepF ty vs ts → RepF ty ((n, v) :: vs) ((Leanto.Backend.Common.fieldId n, t) :: ts)
end

/-- The IR's bindings and the host's: the same names in the same order, each value
represented by the other. -/
inductive REnv (ty : Types) : Eval.Env → Env → Prop
  | nil : REnv ty [] []
  | cons {n : String} {v : Val} {t : TVal} {e : Eval.Env} {te : Env} :
      Rep ty v t → REnv ty e te → REnv ty ((n, v) :: e) ((n, t) :: te)

/-- How a statement ended, in the IR and in the host. -/
inductive RFlow (ty : Types) : Eval.Flow → Flow → Prop
  | next {e : Eval.Env} {te : Env} : REnv ty e te → RFlow ty (.next e) (.next te)
  | ret {v : Val} {t : TVal} : Rep ty v t → RFlow ty (.ret v) (.ret t)
  | cont {e : Eval.Env} {te : Env} : REnv ty e te → RFlow ty (.cont e) (.cont te)

theorem REnv.length_eq {ty : Types} {e : Eval.Env} {te : Env} (h : REnv ty e te) :
    e.length = te.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem REnv.drop {ty : Types} {e : Eval.Env} {te : Env} (h : REnv ty e te) (k : Nat) :
    REnv ty (e.drop k) (te.drop k) := by
  induction h generalizing k with
  | nil => simpa using REnv.nil
  | cons hv _ ih =>
    cases k with
    | zero => exact REnv.cons hv ‹_›
    | succ k => exact ih k

theorem REnv.append {ty : Types} {e1 e2 : Eval.Env} {te1 te2 : Env} (h1 : REnv ty e1 te1)
    (h2 : REnv ty e2 te2) : REnv ty (e1 ++ e2) (te1 ++ te2) := by
  induction h1 with
  | nil => simpa using h2
  | cons hv _ ih => exact REnv.cons hv ih

theorem lookup_cons_ne {α : Type} {n m : String} (h : ¬ m = n) (w : α) (e : List (String × α)) :
    ((m, w) :: e).lookup n = e.lookup n := by
  have : (n == m) = false := by
    rw [beq_eq_false_iff_ne]; exact fun e => h e.symm
  simp only [List.lookup, this]

theorem lookup_cons_eq {α : Type} (n : String) (w : α) (e : List (String × α)) :
    ((n, w) :: e).lookup n = some w := by
  simp [List.lookup]

/-- A variable the IR reads is read by the host, with the representing value. -/
theorem REnv.lookup {ty : Types} {e : Eval.Env} {te : Env} (h : REnv ty e te) {n : String}
    {v : Val} (hv : e.lookup n = some v) : ∃ t, te.lookup n = some t ∧ Rep ty v t := by
  induction h with
  | nil => simp [List.lookup] at hv
  | @cons m w t e te hw _ ih =>
    by_cases hnm : m = n
    · subst hnm
      rw [lookup_cons_eq] at hv
      cases hv
      exact ⟨t, lookup_cons_eq _ _ _, hw⟩
    · rw [lookup_cons_ne hnm] at hv
      rw [lookup_cons_ne hnm]
      exact ih hv

theorem unchain_chainOf : ∀ ts, unchain (chainOf ts) = some ts
  | [] => by simp [chainOf, unchain]
  | h :: t => by simp [chainOf, unchain, unchain_chainOf t]

theorem chainOf_ne_arr (xs ys : List TVal) : chainOf xs ≠ .arr ys := by
  cases xs <;> simp [chainOf]

theorem Rep.inv_list {ty : Types} {xs : List Val} {t : TVal} (h : Rep ty (.list xs) t) :
    ∃ ts, t = chainOf ts := by
  cases h; exact ⟨_, rfl⟩

theorem Rep.inv_array {ty : Types} {xs : Array Val} {t : TVal} (h : Rep ty (.array xs) t) :
    ∃ ts, t = .arr ts := by
  cases h; exact ⟨_, rfl⟩

theorem seqT_chainOf (ts : List TVal) : seqT (chainOf ts) = some (ts, false) := by
  cases ts <;> simp [seqT, chainOf, unchain, unchain_chainOf]

/-- A represented list is a chain and a represented array a JavaScript array (`seqT`, whose
flag says which), of elements representing the IR's. -/
theorem Rep.seq {ty : Types} {v : Val} {l : List Val} {t : TVal} {arr : Bool}
    (hv : v = Leanto.IR.Eval.seqVal arr l) (h : Rep ty v t) :
    ∃ ts, seqT t = some (ts, arr) ∧ RepL ty l ts := by
  cases arr <;> simp only [Leanto.IR.Eval.seqVal, Bool.false_eq_true, ite_false, ite_true] at hv <;> subst hv
  · cases h with
    | list hl => exact ⟨_, seqT_chainOf _, hl⟩
  · cases h with
    | array hl => exact ⟨_, rfl, by simpa using hl⟩

/-- A sequence of either kind is represented by the host form of its kind. -/
theorem Rep.seqVal {ty : Types} {l : List Val} {ts : List TVal} (hl : RepL ty l ts) (a : Bool) :
    Rep ty (Leanto.IR.Eval.seqVal a l) (seqValT a ts) := by
  cases a <;> simp only [Leanto.IR.Eval.seqVal, seqValT, Bool.false_eq_true, ite_false, ite_true]
  · exact Rep.list hl
  · exact Rep.array (by simpa using hl)

theorem RepL.length_eq {ty : Types} {vs : List Val} {ts : List TVal} (h : RepL ty vs ts) :
    vs.length = ts.length := by
  induction vs generalizing ts with
  | nil => cases h; rfl
  | cons v vs ih => cases h with | cons _ h' => simp [ih h']

theorem lookup_mem {α : Type} {f : String} {w : α} :
    ∀ {e : List (String × α)}, e.lookup f = some w → ∃ w', (f, w') ∈ e
  | [], h => by simp [List.lookup] at h
  | (m, v) :: e, h => by
    by_cases hm : m = f
    · subst hm; exact ⟨v, by simp⟩
    · rw [lookup_cons_ne hm] at h
      obtain ⟨w', hw'⟩ := lookup_mem h
      exact ⟨w', List.mem_cons_of_mem _ hw'⟩

theorem fieldId_inj {a b : String} (ha : a ≠ "tag_") (hb : b ≠ "tag_")
    (h : Leanto.Backend.Common.fieldId a = Leanto.Backend.Common.fieldId b) : a = b := by
  unfold Leanto.Backend.Common.fieldId at h
  by_cases h1 : (a == "tag") = true <;> by_cases h2 : (b == "tag") = true <;> simp only [h1, h2, ite_true, ite_false, Bool.false_eq_true] at h
  · simp at h1 h2; rw [h1, h2]
  · simp at h1; subst h1; exact absurd h.symm hb
  · simp at h2; subst h2; exact absurd h ha
  · exact h

/-- A field of a represented structure or union value, found under the name the
host gives it (`fieldId`: the field `tag` is written `tag_`; no represented value
has a field named `tag_`, and the translator refuses to read one). -/
theorem RepF.lookup {ty : Types} {fs : List (String × Val)} {tfs : List (String × TVal)}
    (h : RepF ty fs tfs) {f : String} (hf : f ≠ "tag_") {w : Val} (hw : fs.lookup f = some w) :
    ∃ tw, tfs.lookup (Leanto.Backend.Common.fieldId f) = some tw ∧ Rep ty w tw := by
  induction fs generalizing tfs with
  | nil => simp [List.lookup] at hw
  | cons p fs ih =>
    obtain ⟨m, v⟩ := p
    cases h with
    | @cons _ _ t _ ts hm hv _ _ h' =>
      by_cases hnm : m = f
      · subst hnm
        rw [lookup_cons_eq] at hw
        cases hw
        exact ⟨t, lookup_cons_eq _ _ _, hv⟩
      · rw [lookup_cons_ne hnm] at hw
        have hne : ¬ Leanto.Backend.Common.fieldId m = Leanto.Backend.Common.fieldId f :=
          fun heq => hnm (fieldId_inj hm hf heq)
        rw [lookup_cons_ne hne]
        exact ih h' hw

/-- `RepF.lookup`, with the kind of the field's name (`fieldKind`). -/
theorem RepF.lookupK {ty : Types} {fs : List (String × Val)} {tfs : List (String × TVal)}
    (h : RepF ty fs tfs) {f : String} (hf : f ≠ "tag_") {w : Val} (hw : fs.lookup f = some w) :
    ∃ tw, tfs.lookup (Leanto.Backend.Common.fieldId f) = some tw ∧ Rep ty w tw ∧
      K.KOk (Leanto.Backend.TS.Check.fieldKind ty f) tw ∧ K.KV (Leanto.Backend.TS.Check.fieldKind ty f) w := by
  induction fs generalizing tfs with
  | nil => simp [List.lookup] at hw
  | cons p fs ih =>
    obtain ⟨m, v⟩ := p
    cases h with
    | @cons _ _ t _ ts hm hv hk hkv h' =>
      by_cases hnm : m = f
      · subst hnm
        rw [lookup_cons_eq] at hw
        cases hw
        exact ⟨t, lookup_cons_eq _ _ _, hv, hk, hkv⟩
      · rw [lookup_cons_ne hnm] at hw
        have hne : ¬ Leanto.Backend.Common.fieldId m = Leanto.Backend.Common.fieldId f :=
          fun heq => hnm (fieldId_inj hm hf heq)
        rw [lookup_cons_ne hne]
        exact ih h' hw

/-- The names the host forms of lists and options use hold values of kind `any`. -/
theorem fieldKind_head (ty : Types) : Leanto.Backend.TS.Check.fieldKind ty "head" = .any := by
  unfold Leanto.Backend.TS.Check.fieldKind; simp

theorem fieldKind_tail (ty : Types) : Leanto.Backend.TS.Check.fieldKind ty "tail" = .any := by
  unfold Leanto.Backend.TS.Check.fieldKind; simp

theorem fieldKind_val (ty : Types) : Leanto.Backend.TS.Check.fieldKind ty "val" = .any := by
  unfold Leanto.Backend.TS.Check.fieldKind; simp

/-- The binding of a value at a type: the IR converts a list to an array and back
at a binding of the other kind, and widens a numeral at a fixed width. Neither happens at
the types `Ty.safe` takes (a binding at the others needs its value's kind, `KSim.lean`). -/
theorem Rep.coerce {ty : Types} {t : Ty} (ht : Ty.safe t = true) {v : Val} {tv : TVal}
    (h : Rep ty v tv) : Rep ty (Eval.coerce t v) tv := by
  unfold Eval.coerce
  split
  · simp [Ty.safe] at ht
  · simp [Ty.safe] at ht
  · simp [Ty.safe] at ht
  · simp [Ty.safe] at ht
  · simp [Ty.safe] at ht
  · exact h

end Correctness.Target.TS
