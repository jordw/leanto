import Leanto.Backend.Go.GoTree
/-!
# Trees that differ in types alone

A file says types that Go's compiler wants: a variable's, and a slice's elements'. `agrees` checks that a tree is another one
with them, and a tree that agrees does the same.
-/
namespace Leanto.Backend.Go.Model
open Check.Code

mutual
def agrees (x y : X) : Bool :=
  match y with
  | .id b => match x with | .id a => decide (a = b) | _ => false
  | .int m t => match x with | .int n s => decide (n = m) && decide (s = t) | _ => false
  | .chr m => match x with | .chr n => decide (n = m) | _ => false
  | .str t => match x with | .str s => decide (s = t) | _ => false
  | .un p b => match x with | .un o a => decide (o = p) && agrees a b | _ => false
  | .bin p b b' => match x with | .bin o a a' => decide (o = p) && agrees a b && agrees a' b' | _ => false
  | .call f es => match x with | .call g ds => agrees g f && agreesL ds es | _ => false
  | .mem b g => match x with | .mem a f => decide (f = g) && agrees a b | _ => false
  | .idx b j => match x with | .idx a i => agrees a b && agrees i j | _ => false
  | .dots b => match x with | .dots a => agrees a b | _ => false
  | .obj u gs => match x with
    | .obj t fs => (decide (t = u) || decide (t = "[]") && ['[', ']'].isPrefixOf u.toList) && agreesF fs gs
    | _ => false
  | .isA b us w => match x with | .isA a ts v => decide (v = w) && decide (ts = us) && agrees a b | _ => false
  | .cast u b => match x with | .cast t a => decide (t = u) && agrees a b | _ => false
  | _ => false
termination_by structural y
def agreesL (xs ys : List X) : Bool :=
  match ys with
  | [] => xs.isEmpty
  | y :: ys => match xs with | x :: xs => agrees x y && agreesL xs ys | [] => false
termination_by structural ys
def agreesF (xs ys : List (String × X)) : Bool :=
  match ys with
  | [] => xs.isEmpty
  | (g, y) :: ys => match xs with | (f, x) :: xs => decide (f = g) && agrees x y && agreesF xs ys | [] => false
termination_by structural ys
def agreesO (x y : Option X) : Bool :=
  match y with
  | none => x.isNone
  | some y => match x with | some x => agrees x y | none => false
end
mutual
def agrees1 (x y : S) : Bool :=
  match y with
  | .decl b _ f => match x with | .decl a _ e => decide (a = b) && agreesO e f | _ => false
  | .set b f => match x with | .set a e => decide (a = b) && agrees e f | _ => false
  | .setF b g f => match x with | .setF a h e => decide (a = b) && decide (h = g) && agrees e f | _ => false
  | .ret f => match x with | .ret e => agrees e f | _ => false
  | .cont => match x with | .cont => true | _ => false
  | .block b => match x with | .block a => agreesS a b | _ => false
  | .loop b => match x with | .loop a => agreesS a b | _ => false
  | .ifS q b b' => match x with | .ifS p a a' => agrees p q && agreesS a b && agreesS a' b' | _ => false
  | .switch f cs d => match x with | .switch e bs c => agrees e f && agreesC bs cs && agreesD c d | _ => false
  | _ => false
termination_by structural y
def agreesS (xs ys : List S) : Bool :=
  match ys with
  | [] => xs.isEmpty
  | y :: ys => match xs with | x :: xs => agrees1 x y && agreesS xs ys | [] => false
termination_by structural ys
def agreesC (xs ys : List (List X × Option String × List S)) : Bool :=
  match ys with
  | [] => xs.isEmpty
  | (ls, w, b) :: ys => match xs with | (ks, v, a) :: xs => agreesL ks ls && decide (v = w) && agreesS a b && agreesC xs ys | [] => false
termination_by structural ys
def agreesD (x y : Option (List S)) : Bool :=
  match y with
  | none => x.isNone
  | some y => match x with | some x => agreesS x y | none => false
termination_by structural y
end

theorem agreesL_map : ∀ {xs ys}, agreesF xs ys = true → xs.map (·.1) = ys.map (·.1) ∧ agreesL (xs.map (·.2)) (ys.map (·.2)) = true
  | [], [], _ => ⟨rfl, by simp [agreesL]⟩
  | (f, e) :: es, (g, e') :: fs, h => by
    simp only [agreesF, Bool.and_eq_true, decide_eq_true_eq] at h
    have := agreesL_map h.2
    simp only [List.map_cons, agreesL, h.1.1, h.1.2, this.1, this.2, Bool.and_self, and_self]
  | [], _ :: _, h | _ :: _, [], h => absurd h (by rw [agreesF.eq_def]; simp)
theorem make_slice {u fs} (h : ['[', ']'].isPrefixOf u.toList = true) : make "[]" fs = make u fs := by
  have hc : u ≠ "rt.Chars" := by rintro rfl; revert h; decide
  have h : ['[', ']'] <+: u.toList := List.isPrefixOf_iff_prefix.mp h
  simp [make, hc, h]
theorem label_agrees {x y} (h : agrees x y = true) : labelOf x = labelOf y := by
  cases y with
  | id =>
    cases x <;> simp only [agrees, Bool.false_eq_true, decide_eq_true_eq] at h
    rw [h]
  | _ => cases x <;> first | rfl | simp only [agrees, Bool.false_eq_true] at h
theorem labels_agree : ∀ {xs ys}, agreesL xs ys = true → xs.filterMap labelOf = ys.filterMap labelOf
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [agreesL, Bool.and_eq_true] at h
    simp only [List.filterMap_cons, label_agrees h.1, labels_agree h.2]
  | [], _ :: _, h | _ :: _, [], h => absurd h (by rw [agreesL.eq_def]; simp)

theorem cases_agree {v c d} (hd : agreesD c d = true) : ∀ {xs ys}, agreesC xs ys = true → agreesD (caseOf v xs c) (caseOf v ys d) = true
  | [], [], _ => hd
  | (ks, _, a) :: xs, (ls, _, b) :: ys, h => by
    simp only [agreesC, Bool.and_eq_true] at h
    simp only [caseOf, labels_agree h.1.1.1]
    cases isOf v (ls.filterMap labelOf) with
    | none => simp [agreesD]
    | some is => cases is with
      | true => simpa [agreesD] using h.1.2
      | false => exact cases_agree hd h.2
  | [], _ :: _, h | _ :: _, [], h => absurd h (by rw [agreesC.eq_def]; simp)

theorem askedBy_agrees : ∀ {xs ys}, agreesL xs ys = true → askedBy xs = askedBy ys
  | [], [], _ => rfl
  | [x], [y], h => by
    simp only [agreesL, List.isEmpty_nil, Bool.and_true] at h
    cases y <;> cases x <;> first | rfl | (simp only [agrees, Bool.false_eq_true, decide_eq_true_eq] at h; try rw [h])
  | _ :: _ :: _, _ :: _ :: _, _ => by simp [askedBy]
  | [], _ :: _, h | _ :: _, [], h => absurd h (by rw [agreesL.eq_def]; simp)
  | [_], _ :: _ :: _, h | _ :: _ :: _, [_], h => absurd h (by simp [agreesL])

/-- With the same fuel they do the same. -/
theorem mentions_agree {x y : X} (h : agrees x y = true) {ρ z} : mentions ρ z x = mentions ρ z y := by
  cases y <;> cases x <;> simp only [agrees, Bool.false_eq_true, decide_eq_true_eq] at h <;> first | rfl | (subst h; rfl)
structure Agree (M : Module) (n : Nat) : Prop where
  eval : ∀ {x y}, agrees x y = true → ∀ ρ, eval n M ρ x = eval n M ρ y
  evals : ∀ {x y}, agreesL x y = true → ∀ ρ, evals n M ρ x = evals n M ρ y
  stmts : ∀ {x y}, agreesS x y = true → ∀ ρ, stmts n M ρ x = stmts n M ρ y
  stmt : ∀ {x y}, agrees1 x y = true → ∀ ρ, stmt n M ρ x = stmt n M ρ y
  loop : ∀ {x y}, agreesS x y = true → ∀ ρ, loop n M ρ x = loop n M ρ y

theorem agree (M : Module) (n : Nat) : Agree M n := by
  induction n with
  | zero => constructor <;> intros <;> simp [Model.eval, Model.evals, Model.stmts, Model.stmt, Model.loop]
  | succ n ih =>
    constructor
    · intro x y h ρ
      cases y with
      | un p b =>
        cases x <;> simp only [agrees, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        rename_i a
        obtain ⟨rfl, h⟩ := h
        have e := ih.eval h ρ
        have h' := h
        cases b <;> cases a <;> simp only [agrees, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h' <;>
          simp only [Model.eval, e]
      | call f es =>
        cases x <;> simp only [agrees, Bool.false_eq_true, Bool.and_eq_true] at h
        rename_i g ds
        obtain ⟨h, hs⟩ := h
        have e := ih.evals hs ρ
        cases f <;> cases g <;> simp only [agrees, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        case id.id =>
          subst h
          match ds, es with
          | [], [] => rfl
          | [], _ :: _ | _ :: _, [] => simp [agreesL] at hs
          | [x], _ :: _ :: _ | _ :: _ :: _, [y] => simp [agreesL] at hs
          | _ :: _ :: _, _ :: _ :: _ => simp only [Model.eval, e]
          | [x], [y] =>
            simp only [agreesL, List.isEmpty_nil, Bool.and_true] at hs
            have hs' := hs
            cases y <;> cases x <;> simp only [agrees, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs'
            case dots.dots => simp only [Model.eval, ih.eval hs' ρ]
            all_goals simp only [Model.eval, e]
        case mem.mem => rw [Model.eval, Model.eval, ih.eval h.2 ρ, e, h.1, askedBy_agrees hs]
        all_goals simp [Model.eval]
      | obj u gs =>
        cases x <;> simp only [agrees, Bool.false_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
        obtain ⟨ht, h⟩ := h
        obtain ⟨hn, h⟩ := agreesL_map h
        rw [Model.eval, Model.eval, ih.evals h ρ, hn]
        rcases ht with rfl | ⟨rfl, ht⟩
        · rfl
        · simp only [make_slice ht]
      | isA b us w =>
        cases x <;> simp only [agrees, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨rfl, rfl⟩, h⟩ := h
        rename_i v
        cases v <;> simp only [Model.eval, ih.eval h ρ]
      | _ =>
        cases x <;> simp only [agrees, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        all_goals first
          | (obtain ⟨⟨rfl, h⟩, h'⟩ := h; simp only [Model.eval, ih.eval h ρ, ih.eval h' ρ])
          | (obtain ⟨rfl, rfl⟩ := h; rfl)
          | (obtain ⟨rfl, h⟩ := h; simp only [Model.eval, ih.eval h ρ])
          | (obtain ⟨h, h'⟩ := h; simp only [Model.eval, ih.eval h ρ, ih.eval h' ρ])
          | (subst h; rfl)
          | simp [Model.eval]
    · intro x y h ρ
      cases x <;> cases y <;> simp only [agreesL, List.isEmpty_cons, Bool.false_eq_true, Bool.and_eq_true] at h
      · rfl
      · rw [Model.evals, Model.evals, ih.eval h.1 ρ, ih.evals h.2 ρ]
    · intro x y h ρ
      cases x <;> cases y <;> simp only [agreesS, List.isEmpty_cons, Bool.false_eq_true, Bool.and_eq_true] at h
      · rfl
      · rw [Model.stmts, Model.stmts, ih.stmt h.1 ρ]
        split
        · exact ih.stmts h.2 _
        · rfl
    · intro x y h ρ
      cases y with
      | decl b _ f =>
        cases x <;> simp only [agrees1, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        rename_i a _ e
        obtain ⟨rfl, h⟩ := h
        cases f <;> cases e <;> simp only [agreesO, Option.isNone_some, Bool.false_eq_true] at h
        · rw [Model.stmt, Model.stmt]
        · rw [Model.stmt, Model.stmt, ih.eval h ρ, mentions_agree h]
      | ifS q b b' =>
        cases x <;> simp only [agrees1, Bool.false_eq_true, Bool.and_eq_true] at h
        rename_i p a a'
        obtain ⟨⟨hq, ha⟩, hb⟩ := h
        have hq' := hq
        cases q <;> cases p <;> simp only [agrees, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hq'
        case isA.isA v _ _ w =>
          obtain ⟨⟨rfl, rfl⟩, hq'⟩ := hq'
          cases w with
          | none => simp only [Model.stmt, ih.eval hq ρ, ih.stmts ha, ih.stmts hb]
          | some => simp only [Model.stmt, ih.eval hq' ρ, ih.stmts ha, ih.stmts hb]
        all_goals simp only [Model.stmt, ih.eval hq ρ, ih.stmts ha, ih.stmts hb]
      | switch f cs d =>
        cases x <;> simp only [agrees1, Bool.false_eq_true, Bool.and_eq_true] at h
        rename_i e bs c
        rw [Model.stmt, Model.stmt, ih.eval h.1.1 ρ]
        refine congrArg _ (funext fun v => ?_)
        have := cases_agree (v := v) h.2 h.1.2
        revert this
        generalize caseOf v bs _ = p; generalize caseOf v cs _ = q
        cases p <;> cases q <;> intro this <;> simp only [agreesD, Option.isNone_some, Bool.false_eq_true] at this
        · rfl
        · simp only [Option.bind_some, ih.stmts this]
      | _ =>
        cases x <;> simp only [agrees1, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        all_goals first
          | (obtain ⟨⟨rfl, rfl⟩, h⟩ := h; simp only [Model.stmt, ih.eval h ρ])
          | (obtain ⟨rfl, h⟩ := h; simp only [Model.stmt, ih.eval h ρ])
          | rfl
          | simp only [Model.stmt, ih.eval h ρ]
          | (simp only [Model.stmt, ih.stmts h ρ]; done)
          | simp only [Model.stmt, ih.loop h ρ]
    · intro x y h ρ
      rw [Model.loop, Model.loop, ih.stmts h ρ]
      split <;> first | rfl | exact ih.loop h _
end Leanto.Backend.Go.Model
