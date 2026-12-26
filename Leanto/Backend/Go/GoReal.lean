import Leanto.Backend.Go.GoRtRep
import Leanto.Backend.Go.GoFuel
import Leanto.Backend.Go.GoHost
/-!
# Generated Go, with the files in rt/ as they are

`real`: Go as GoModel.lean has it, but a call of a function of the runtime gives what the function that was read from rt/*.go returns
(GoRt.lean), and nothing if it wasn't read. `real_ok`: what the theorem of a file says of its functions, it says of them so.

A string, a slice or a list of 2 ^ 60 bytes or elements isn't made, and an index is Go's `int` (`Fits`). A call that is given more, would
make more, or is given what no memory holds as the function's types do, is as GoModel.lean has it.
-/
namespace Leanto.Backend.Go.Real
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Tree Leanto.Backend.Go.Model
open Check.Read (Fun X S)
open Rt (T Rep Reps Yields)
open Classical
attribute [local instance] goLang

/-- What the runtime's functions take and return. -/
def table : List (String × List T × T) :=
  [("Nat.Add", [.nat, .nat], .nat), ("Nat.Sub", [.nat, .nat], .nat), ("Nat.Mul", [.nat, .nat], .nat), ("Nat.Div", [.nat, .nat], .nat), ("Nat.Mod", [.nat, .nat], .nat),
   ("Nat.Lt", [.nat, .nat], .bool), ("Nat.Le", [.nat, .nat], .bool), ("Nat.ToInt", [.nat], .int), ("Nat.String", [.nat], .str), ("Nat.Low64", [.nat], .u64), ("Nat.Int", [.nat], .index),
   ("Int.Add", [.int, .int], .int), ("Int.Sub", [.int, .int], .int), ("Int.Mul", [.int, .int], .int), ("Int.Div", [.int, .int], .int), ("Int.Mod", [.int, .int], .int),
   ("Int.Lt", [.int, .int], .bool), ("Int.Le", [.int, .int], .bool), ("Int.ToNat", [.int], .nat),
   ("Chars.IsEmpty", [.chars], .bool), ("Chars.Head", [.chars], .rune), ("Chars.Tail", [.chars], .chars),
   ("IntOf", [.int64], .int), ("NatFromString", [.str], .nat), ("IntFromString", [.str], .int), ("CharOfNat", [.nat], .rune),
   ("StrChars", [.str], .chars), ("HostStr", [.str], .str), ("HostChar", [.rune], .rune), ("IsStr", [.str], .bool), ("IsChar", [.rune], .bool), ("StrLt", [.str, .str], .bool),
   ("StrOfChars", [.chars], .str), ("ReverseChars", [.chars], .chars), ("ReverseCharsOnto", [.chars, .chars], .chars), ("SliceOfChars", [.chars], .runes),
   ("CharsOf", [.runes], .chars), ("ConsChar", [.rune, .chars], .chars),
   ("Len", [.slice], .nat), ("ToList", [.slice], .list), ("OfList", [.list], .slice), ("Reverse", [.list], .list), ("ReverseOnto", [.list, .list], .list),
   ("Append", [.slice, .slice], .slice), ("Push", [.slice, .any], .slice), ("SetAt", [.slice, .nat, .any], .slice), ("Slice", [.slice, .nat, .nat], .slice),
   ("Cons", [.any, .list], .list), ("PairOf", [.any, .any], .pair), ("Some", [.any], .ptr), ("Same", [.any], .any)]
def sig (f : String) (vs : List Val) : Option (List T × T) :=
  if f = "NatOf" then some (match vs with | [.lit _] => ([.num64], .nat) | _ => ([.u64], .nat)) else table.lookup f

/-- Go has room for `v`. -/
def Fits : Val → Prop
  | .str s => s.toList.length < 1152921504606846976
  | .chars cs => 4 * cs.length < 1152921504606846976
  | .arr xs => xs.length < 1152921504606846976
  | .index n => n < 2 ^ 63
  | v => ∀ xs, items v = some xs → xs.length < 1152921504606846976
/-- Some memory holds `vs` as the types `ts` do, and Go has room for them and for the result, `m`. -/
def Room (ts : List T) (vs : List Val) (m : Option Val) : Prop := (∃ (H : Rt.Heap) (us : List Rt.V), Reps H ts vs us) ∧ (∀ u ∈ vs, Fits u) ∧ ∀ v, m = some v → Fits v
/-- The value that has the property, if one has. -/
noncomputable def the (p : Val → Prop) : Option Val := if h : ∃ v, p v then some h.choose else none
theorem the_eq {p : Val → Prop} {v} (h : p v) (one : ∀ a b, p a → p b → a = b) : the p = some v := by
  have h' : ∃ v, p v := ⟨v, h⟩
  unfold the; rw [dite_eq_left h']; exact congrArg some (one _ _ h'.choose_spec h)
/-- A call of the runtime's `f`: what it returns, whatever memory there is and however that holds `vs`. `m` is what the model says. -/
noncomputable def fn (f : String) (vs : List Val) (m : Option Val) : Option Val := match sig f vs with
  | some (ts, t) => if Room ts vs m then the (Yields f ts t vs) else m
  | none => none
/-- Go, with the files in rt/. -/
@[reducible] noncomputable def real : RtGo where
  method v m vs := match v with
    | .nat _ => fn ("Nat." ++ m) (v :: vs) (method v m vs)
    | .int _ => fn ("Int." ++ m) (v :: vs) (method v m vs)
    | .chars _ => fn ("Chars." ++ m) (v :: vs) (method v m vs)
    | _ => none
  rt f vs := fn f vs (Model.rt f vs)
  charsOf vs := fn "CharsOf" [.arr vs] ((runes vs).map .chars)

/-- One memory that holds the arguments is enough to tell what is returned. -/
theorem Yields.one {f ts t vs a b} (hh : ∃ (H : Rt.Heap) (us : List Rt.V), Reps H ts vs us) (x : Yields f ts t vs a) (y : Yields f ts t vs b) : a = b := by
  obtain ⟨H, us, r⟩ := hh
  obtain ⟨H1, w1, _, r1, k1, c1⟩ := x H us (fun _ _ => none) (fun _ => 0) r
  obtain ⟨H2, w2, _, r2, k2, c2⟩ := y H us (fun _ _ => none) (fun _ => 0) r
  have e := (c1 (k1 + k2) (by omega)).symm.trans (c2 (k1 + k2) (by omega))
  cases e; exact r1.one r2
theorem fn_is {f vs ts t v m} (hs : sig f vs = some (ts, t)) (e : m = some v) (r : (∀ u ∈ vs, Fits u) → Fits v → Yields f ts t vs v) : fn f vs m = some v := by
  unfold fn; rw [hs]; dsimp only
  split
  · rename_i q; exact the_eq (r q.2.1 (q.2.2 v e)) fun _ _ => Yields.one q.1
  · exact e

theorem method_le (v : Val) (m : String) (vs : List Val) : Le (method v m vs) (real.method v m vs) := fun w e => by
  have e0 := e
  unfold method at e
  split at e
  · repeat' split at e
    all_goals first | (cases e; done) | (subst_vars; cases e)
    · exact fn_is rfl e0 fun _ _ => Rt.nat2 Rt.natAdd_is RuntimeGo.natAdd_correct
    · exact fn_is rfl e0 fun _ _ => Rt.nat2 Rt.natSub_is RuntimeGo.natSub_correct
    · exact fn_is rfl e0 fun _ _ => Rt.nat2 (fun _ _ => Rt.natMul_is _ _) RuntimeGo.natMul_correct
    · exact fn_is rfl e0 fun _ _ => Rt.nat2 Rt.natDiv_is RuntimeGo.natDiv_correct
    · exact fn_is rfl e0 fun _ _ => Rt.nat2 Rt.natMod_is RuntimeGo.natMod_correct
    · exact fn_is rfl e0 fun _ _ => Rt.natLt_ret
    · exact fn_is rfl e0 fun _ _ => Rt.natLe_ret
  · repeat' split at e
    all_goals first | (cases e; done) | (subst_vars; cases e)
    · exact fn_is rfl e0 fun _ _ => Rt.int2 Rt.intAdd_is RuntimeGo.intAdd_correct
    · exact fn_is rfl e0 fun _ _ => Rt.int2 Rt.intSub_is RuntimeGo.intSub_correct
    · exact fn_is rfl e0 fun _ _ => Rt.int2 Rt.intMul_is RuntimeGo.intMul_correct
    · exact fn_is rfl e0 fun _ _ => Rt.int2 Rt.intDiv_is RuntimeGo.intDiv_correct
    · exact fn_is rfl e0 fun _ _ => Rt.int2 Rt.intMod_is RuntimeGo.intMod_correct
    · exact fn_is rfl e0 fun _ _ => Rt.intLt_ret
    · exact fn_is rfl e0 fun _ _ => Rt.intLe_ret
  · repeat' split at e
    all_goals first | (cases e; done) | (subst_vars; cases e)
    · exact fn_is rfl e0 fun _ _ => Rt.natToInt_ret
    · exact fn_is rfl e0 fun _ _ => Rt.natString_ret
    · exact fn_is rfl e0 fun _ _ => Rt.natLow64_ret
    · exact fn_is rfl e0 fun _ q => Rt.natInt_ret q
  · split at e <;> first | (cases e; done) | (subst_vars; cases e)
    exact fn_is rfl e0 fun _ _ => Rt.intToNat_ret
  · repeat' split at e
    all_goals first | (cases e; done) | (subst_vars; cases e)
    · exact fn_is rfl e0 fun _ _ => Rt.isEmpty_ret
    · exact fn_is rfl e0 fun q _ => Rt.head_ret
    · exact fn_is rfl e0 fun q _ => Rt.tail_ret
  · cases e

theorem one_le {f : String} {v w : Val} (e : Model.rt.one f v = some w) : f = "Some" ∧ w = .ptr v ∨ f = "Same" ∧ w = v := by
  unfold Model.rt.one at e
  repeat' split at e
  · cases e; exact .inl ⟨by assumption, rfl⟩
  · cases e; exact .inr ⟨by assumption, rfl⟩
  · cases e
theorem rt_one {f v w} {m : Option Val} (e0 : m = some w) (e : Model.rt.one f v = some w) : fn f [v] m = some w := by
  rcases one_le e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact fn_is rfl e0 fun _ _ => Rt.some_ret
  · exact fn_is rfl e0 fun _ _ => Rt.same_ret
/-- A list of the model's is as long as `Fits` says. -/
theorem fits_items {v : Val} {xs : List Val} (q : Fits v) (e : items v = some xs) : xs.length < 1152921504606846976 := by
  cases v <;> first | exact q _ e | (simp [items] at e)
theorem rt_le (f : String) (vs : List Val) : Le (Model.rt f vs) (real.rt f vs) := fun w e => by
  have e0 := e
  show fn f vs (Model.rt f vs) = some w
  unfold Model.rt at e
  split at e
  · repeat' split at e
    all_goals first | (cases e; done) | (subst_vars; cases e)
    · exact fn_is rfl e0 fun _ _ => Rt.natOf_ret' (by assumption)
    · exact fn_is rfl e0 fun _ _ => Rt.intOf_ret
  · split at e
    · subst_vars; obtain ⟨_, h, rfl⟩ := Option.map_eq_some_iff.1 e; exact fn_is rfl e0 fun q _ => Rt.natFromString_ret h
    split at e
    · subst_vars; obtain ⟨_, h, rfl⟩ := Option.map_eq_some_iff.1 e; exact fn_is rfl e0 fun q _ => Rt.intFromString_ret h
    split at e
    · subst_vars; cases e; exact fn_is rfl e0 fun _ _ => Rt.strChars_ret
    split at e
    · subst_vars; cases e; exact fn_is rfl e0 fun _ _ => Rt.hostStr_ret
    split at e
    · subst_vars; cases e; exact fn_is rfl e0 fun _ _ => Rt.isStr_ret
    · exact rt_one e0 e
  · split at e
    · subst_vars; cases e; exact fn_is rfl e0 fun _ _ => Rt.charOfNat_ret
    · exact rt_one e0 e
  · split at e
    · split at e
      · subst_vars; cases e; exact fn_is rfl e0 fun _ _ => Rt.natOf_ret
      · cases e
    · exact rt_one e0 e
  · split at e
    · split at e
      · subst_vars; cases e; exact fn_is rfl e0 fun _ _ => Rt.hostChar_ret
      · cases e
    split at e
    · rename_i h; obtain ⟨rfl, _⟩ := h; cases e; exact fn_is rfl e0 fun _ _ => Rt.isChar_ret
    · exact rt_one e0 e
  · split at e
    · subst_vars; exact fn_is rfl e0 fun q _ => Rt.strOfChars_ret e (q _ (.head _))
    split at e
    · subst_vars; cases e; exact fn_is rfl e0 fun q _ => Rt.reverseChars_ret (q _ (.head _))
    split at e
    · subst_vars; cases e; exact fn_is rfl e0 fun q _ => Rt.sliceOfChars_ret (q _ (.head _))
    · exact rt_one e0 e
  · split at e
    · subst_vars; cases e; exact fn_is rfl e0 fun _ _ => Rt.len_ret
    split at e
    · subst_vars; cases e; exact fn_is rfl e0 fun _ _ => Rt.toList_ret
    · exact rt_one e0 e
  · split at e
    · subst_vars; obtain ⟨_, h, rfl⟩ := Option.map_eq_some_iff.1 e; exact fn_is rfl e0 fun q _ => Rt.ofList_ret h (fits_items (q _ (.head _)) h)
    split at e
    · subst_vars; obtain ⟨_, h, rfl⟩ := Option.map_eq_some_iff.1 e; exact fn_is rfl e0 fun q _ => Rt.reverse_ret h (fits_items (q _ (.head _)) h)
    · exact rt_one e0 e
  · split at e
    · subst_vars; cases e; exact fn_is rfl e0 fun _ _ => Rt.cons_ret
    split at e
    · subst_vars; cases e; exact fn_is rfl e0 fun _ _ => Rt.pairOf_ret
    split at e
    · subst_vars; obtain ⟨_, h, rfl⟩ := Option.map_eq_some_iff.1 e; exact fn_is rfl e0 fun q _ => Rt.reverseOnto_ret h (fits_items (q _ (.head _)) h)
    split at e
    · split at e
      · subst_vars; cases e; exact fn_is rfl e0 fun _ _ => Rt.strLt_ret
      · cases e
    · split at e
      · subst_vars; cases e; exact fn_is rfl e0 fun q _ => Rt.consChar_ret
      · cases e
    · split at e
      · subst_vars; cases e; exact fn_is rfl e0 fun q _ => Rt.reverseCharsOnto_ret (q _ (.head _))
      · cases e
    · repeat' split at e
      all_goals first | (cases e; done) | (subst_vars; cases e)
      · exact fn_is rfl e0 fun _ q => Rt.append_ret q
      · exact fn_is rfl e0 fun _ q => Rt.push_ret q
    · split at e
      · subst_vars; cases e; exact fn_is rfl e0 fun _ q => Rt.push_ret q
      · cases e
    · cases e
  · split at e
    · split at e
      · subst_vars; cases e; exact fn_is rfl e0 fun _ _ => Rt.slice_ret
      · cases e
    split at e
    · rename_i h; obtain ⟨rfl, h⟩ := h; cases e; exact fn_is rfl e0 fun _ _ => Rt.setAt_ret h
    · cases e
  · cases e
theorem charsOf_le (vs : List Val) : Le ((runes vs).map .chars) (real.charsOf vs) := fun w e => by
  have e0 := e
  obtain ⟨_, h, rfl⟩ := Option.map_eq_some_iff.1 e
  exact fn_is rfl e0 fun _ _ => Rt.charsOf_ret h

/-! ## What a run gives with the model's functions, it gives with these -/

structure Over (M : Module) (n : Nat) : Prop where
  ev : ∀ σ x, Le (@eval model n M σ x) (@eval real n M σ x)
  evs : ∀ σ xs, Le (@evals model n M σ xs) (@evals real n M σ xs)
  sts : ∀ σ ss, Le (@stmts model n M σ ss) (@stmts real n M σ ss)
  st : ∀ σ s, Le (@stmt model n M σ s) (@stmt real n M σ s)
  lp : ∀ σ b, Le (@loop model n M σ b) (@loop real n M σ b)
  cl : ∀ f vs, Le (@call model n M f vs) (@call real n M f vs)
theorem over {M : Module} : ∀ n, Over M n
  | 0 => ⟨fun _ _ => by simp only [eval]; exact .none, fun _ _ => by simp only [evals]; exact .none, fun _ _ => by simp only [stmts]; exact .none,
      fun _ _ => by simp only [stmt]; exact .none, fun _ _ => by simp only [loop]; exact .none, fun _ _ => by simp only [call]; exact .none⟩
  | n + 1 => by
    have ih := over (M := M) n
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro σ x
      rw [@eval.eq_def model, @eval.eq_def real]; dsimp only
      split
      · exact .refl _
      · exact .refl _
      · exact .refl _
      · exact .refl _
      · split
        · split; exact (ih.ev _ _).map; exact .refl _
        · exact (ih.ev _ _).bind fun _ => .refl _
      · refine (ih.ev _ _).bind fun v => ?_
        split
        · split; exact ih.ev _ _; exact .refl _; exact .refl _
        · split
          · split; exact ih.ev _ _; exact .refl _; exact .refl _
          · exact (ih.ev _ _).bind fun _ => .refl _
      · exact (ih.ev _ _).bind fun _ => .refl _
      · exact (ih.ev _ _).bind fun _ => (ih.ev _ _).bind fun _ => .refl _
      · exact (ih.evs _ _).bind fun _ => .refl _
      · exact (ih.ev _ _).bind fun _ => .refl _
      · exact (ih.ev _ _).bind fun _ => .refl _
      · split
        · refine (ih.ev _ _).bind fun _ => ?_
          split
          · split; exact .refl _; exact (Le.refl _).bind fun _ => (ih.cl _ _).bind fun _ => .refl _
          · exact .refl _
        · exact (ih.ev _ _).bind fun _ => (ih.evs _ _).bind fun _ => method_le _ _ _
      · split
        · refine (ih.ev _ _).bind fun v => ?_
          split
          · split; exact charsOf_le _; exact .refl _
          · exact .refl _
        · refine (ih.evs _ _).bind fun vs => ?_
          split
          · exact .refl _
          · exact .refl _
          · split
            · exact (Le.refl _).bind fun _ => ih.cl _ _
            · split
              · exact charsOf_le _
              · split; exact rt_le _ _; exact .refl _
      · exact .refl _
    · intro σ xs
      rw [@evals.eq_def model, @evals.eq_def real]; dsimp only
      split
      · exact .refl _
      · exact (ih.ev _ _).bind fun _ => (ih.evs _ _).map
    · intro σ ss
      rw [@stmts.eq_def model, @stmts.eq_def real]; dsimp only
      split
      · exact .refl _
      · rename_i s ss
        intro r e
        cases h : @stmt model n M σ s with
        | none => rw [h] at e; cases e
        | some a =>
          rw [h] at e; rw [ih.st _ _ _ h]
          cases a with
          | next => exact ih.sts _ _ _ e
          | ret => exact e
          | cont => exact e
    · intro σ s
      rw [@stmt.eq_def model, @stmt.eq_def real]; dsimp only
      split
      · split; exact .refl _; exact ((ih.ev _ _).bind fun _ => .refl _).map
      · exact .refl _
      · exact ((ih.ev _ _).bind fun _ => .refl _).bind fun _ => .refl _
      · exact ((ih.ev _ _).bind fun _ => .refl _).bind fun _ => .refl _
      · exact ((ih.ev _ _).bind fun _ => .refl _).map
      · exact .refl _
      · exact (ih.sts _ _).map
      · refine (ih.ev _ _).bind fun _ => (Le.refl _).bind fun is => ?_
        split; exact (ih.sts _ _).map; exact (ih.sts _ _).map
      · refine (ih.ev _ _).bind fun _ => ?_
        split; exact (ih.sts _ _).map; exact (ih.sts _ _).map; exact .refl _
      · exact (ih.ev _ _).bind fun _ => (Le.refl _).bind fun _ => (ih.sts _ _).map
      · exact (ih.lp _ _).map
      · exact .refl _
    · intro σ b
      rw [@loop.eq_def model, @loop.eq_def real]; dsimp only
      intro r e
      cases h : @stmts model n M σ b with
      | none => rw [h] at e; cases e
      | some a =>
        rw [h] at e; rw [ih.sts _ _ _ h]
        cases a with
        | ret => exact e
        | next => exact ih.lp _ _ _ e
        | cont => exact ih.lp _ _ _ e
    · intro f vs
      rw [@call.eq_def model, @call.eq_def real]; dsimp only
      split
      · exact .refl _
      · split
        · exact .refl _
        · rename_i g _ _
          intro r e
          cases h : @stmts model n M ((g.params.map (·.1)).zip vs).reverse g.body with
          | none => rw [h] at e; cases e
          | some a => rw [h] at e; rw [ih.sts _ _ _ h]; exact e

/-- What a file's theorem says of a function, it says of it with the files in rt/ as they are. -/
theorem real_ok [J0 : JHost] {D : Types} {W : Tree.W} {fns : List Fun} {h : Nat → List Val → Option Val} {ts r vs v f}
    (H : ∀ us, AreHeld D (Tree.holds W) ts vs us → ∃ u, IsHeld D (Tree.holds W) r v u ∧ Tree.Gives (@Model.call model · ⟨fns, h⟩ f us) u) :
    ∀ us, AreHeld D (Tree.holds W) ts vs us → ∃ u, IsHeld D (Tree.holds W) r v u ∧ Tree.Gives (@Model.call real · ⟨fns, h⟩ f us) u := fun us hu =>
  let ⟨u, a, k, c⟩ := H us hu; ⟨u, a, k, fun n hn => (over n).cl f us u (c n hn)⟩
end Leanto.Backend.Go.Real
