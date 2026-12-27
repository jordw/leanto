import Leanto.Backend.TypeScript.ModelStep
import Leanto.Backend.TypeScript.TSTree
/-!
# Trees that differ in what doesn't matter

The text of a file is read back as a tree (TSSyntax.lean). It is the one that the proofs are about, but for `as T`, which
TypeScript drops, and for `a > b`, which is written `!(a <= b)` where TypeScript could take `<` and `>` for types. `agrees`
checks this, and code that agrees gives the same.
-/
namespace Leanto.Backend.TypeScript
open Correctness.Runtime
open Check.Read (X S sameL sameL_eq sameL_refl)
attribute [local instance high] Leanto.Core.Names.dec

def X.isId : X → Bool | .id _ => true | _ => false
/-- That `rt.asked` is given the same function. -/
def asksSame (f : X) (es fs : List X) : Bool :=
  match f with
  | .mem (.id r) m => !(decide (m = "asked") && decide (r = "rt")) || decide ((asksOf es).map (·.2.2) = (asksOf fs).map (·.2.2))
  | _ => true
theorem asksSame_refl (f es) : asksSame f es es = true := by unfold asksSame; split <;> simp
/-- A form that TypeScript hasn't: it has no meaning. -/
def X.foreign : X → Bool | .slice .. | .tup _ | .kw .. | .new .. | .isA .. | .isNull _ | .cls _ => true | _ => false
mutual
/-- `y` is `x`, with types. -/
def X.agrees (x y : X) : Bool :=
  match y with
  | .cast _ y => match x with | .cast _ x => X.agrees x y | _ => X.agrees x y
  | .id b => match x with | .id a => decide (a = b) | _ => false
  | .int b t => match x with | .int a s => decide (a = b) && decide (s = t) | .chr a => decide (a = b) && decide (t = "") | _ => false
  | .chr b => match x with | .int a s => decide (a = b) && decide (s = "") | .chr a => decide (a = b) | _ => false
  | .str b => match x with | .str a => decide (a = b) | _ => false
  | .sym b => match x with | .sym a => decide (a = b) | _ => false
  | .obj _ fs => match x with | .obj _ es => X.agreesF es fs | _ => false
  | .arr fs => match x with | .arr es => X.agreesL es fs | _ => false
  | .dots b => match x with | .dots a => X.agrees a b | _ => false
  | .un o b => match x with
    | .un o' a => decide (o' = o) && X.agrees a b
    | .bin o₁ a a' => match b with
      | .bin o₂ b b' => decide (o = "!") && decide (o₁ = ">") && decide (o₂ = "<=") && X.agrees a b && X.agrees a' b'
      | _ => false
    | _ => false
  | .mem b g => match x with | .mem a f => decide (f = g) && X.agrees a b | _ => false
  -- (`xs[i]!` is read without its `!`)
  | .idx b j => match x with | .idx a i | .cast _ (.idx a i) => X.agrees a b && X.agrees i j | _ => false
  | .bin o' b b' => match x with | .bin o a a' => decide (o = o') && X.agrees a b && X.agrees a' b' | _ => false
  | .cond c' b b' => match x with | .cond c a a' => X.agrees c c' && X.agrees a b && X.agrees a' b' | _ => false
  | .call g fs => match x with
    | .call f es => (match g with
      | .id b => match f with | .id a => decide (a = b) | _ => false
      -- (`rt.f` is no method of a value `rt`, so a name stays one)
      | .mem b g => match f with | .mem a f => decide (f = g) && X.isId a == X.isId b && X.agrees a b | _ => false
      | g => match f with | .id _ | .mem .. => false | f => X.agrees f g) && asksSame f es fs && X.agreesL es fs
    | _ => false
  | _ => X.foreign x
def X.agreesL (xs ys : List X) : Bool :=
  match ys with
  | [] => xs.isEmpty
  | y :: ys => match xs with | x :: xs => X.isDots x == X.isDots y && X.agrees x y && X.agreesL xs ys | [] => false
def X.agreesF (xs ys : List (String × X)) : Bool :=
  match ys with
  | [] => xs.isEmpty
  | (g, y) :: ys => match xs with | (f, x) :: xs => decide (f = g) && X.isDots x == X.isDots y && X.agrees x y && X.agreesF xs ys | [] => false
end
/-- `x`, without the type that is written of the whole of it. -/
def X.bare : X → X | .cast _ x => x | x => x
/-- What is given a name can have a type in the one that it hasn't in the other. -/
def X.agreesV (x y : X) : Bool := X.agrees x y || X.agrees (X.bare x) y
/-- What isn't TypeScript's, or a `switch` that doesn't say what else there is: they have no meaning. -/
def S.foreign : S → Bool | .setF .. | .switch _ _ none => true | _ => false
mutual
def S.agrees (s t : S) : Bool :=
  match t with
  | .decl y u none => match s with | .decl x t none => decide (x = y) && decide (t = u) | _ => false
  | .decl y u (some e') => match s with | .decl x t (some e) => decide (x = y) && decide (t = u) && X.agreesV e e' | _ => false
  | .set y e' => match s with | .set x e => decide (x = y) && X.agreesV e e' | _ => false
  | .run e' => match s with
    | .run e => match pushed e' with
      | some (y, e') => (match pushed e with | some (x, e) => decide (x = y) && X.agrees e e' | none => false)
      | none => (pushed e).isNone
    | _ => false
  | .setAt y j e' => match s with | .setAt x i e => decide (x = y) && X.agrees i j && X.agrees e e' | _ => false
  | .ret e' => match s with | .ret e => X.agrees e e' | _ => false
  | .cont => match s with | .cont => true | _ => false
  | .brk => match s with | .brk => true | _ => false
  | .block b' => match s with | .block b => S.agreesL b b' | _ => false
  | .loop b' => match s with | .loop b => S.agreesL b b' | _ => false
  | .whileS c' b' => match s with | .whileS c b => X.agrees c c' && S.agreesL b b' | _ => false
  | .ifS c' a' b' => match s with | .ifS c a b => X.agrees c c' && S.agreesL a a' && S.agreesL b b' | _ => false
  | .switch k' cs' (some d') => match s with | .switch k cs (some d) => X.agrees k k' && S.agreesC cs cs' && S.agreesL d d' | _ => false
  | .setF .. | .switch _ _ none => S.foreign s
def S.agreesL (ss ts : List S) : Bool :=
  match ts with
  | [] => ss.isEmpty
  | t :: ts => match ss with | s :: ss => S.agrees s t && S.agreesL ss ts | [] => false
def S.agreesC (cs ds : List (List X × Option String × List S)) : Bool :=
  match ds with
  | [] => cs.isEmpty
  | (ms, _, b') :: ds => match cs with | (ns, _, b) :: cs => sameL ns ms && S.agreesL b b' && S.agreesC cs ds | [] => false
end
def Func.agrees (f g : Func) : Bool := decide (f.name = g.name) && decide (f.params = g.params) && S.agreesL f.body g.body

/-! ## Itself -/

mutual
theorem X.agrees_refl (x : X) : X.agrees x x = true := by
  cases x with
  | call f es =>
    have := X.agrees_refl f
    cases f <;> first
      | simp only [X.agrees, X.agreesL_refl, asksSame_refl, decide_true, Bool.and_true]; done
      | (rename_i a g; simp only [X.agrees, X.agreesL_refl, asksSame_refl, X.agrees_refl a, decide_true, Bool.and_true, beq_self_eq_true]; done)
      | (simp only [X.agreesL_refl, asksSame_refl, Bool.and_true, X.agrees] at this ⊢; exact this)
  | _ => first
    | simp only [X.agrees, X.foreign, decide_true, Bool.and_true, X.agreesF_refl, X.agreesL_refl]; done
    | (simp only [X.agrees, decide_true, Bool.true_and, Bool.and_eq_true]; first
      | exact X.agrees_refl _ | exact ⟨X.agrees_refl _, X.agrees_refl _⟩ | exact ⟨⟨X.agrees_refl _, X.agrees_refl _⟩, X.agrees_refl _⟩)
theorem X.agreesL_refl (xs : List X) : X.agreesL xs xs = true := by
  cases xs with | nil => rfl | cons x xs => simp only [X.agreesL, X.agrees_refl x, X.agreesL_refl xs, Bool.and_true, beq_self_eq_true]
theorem X.agreesF_refl (xs : List (String × X)) : X.agreesF xs xs = true := by
  match xs with | [] => rfl | (f, x) :: xs => simp only [X.agreesF, X.agrees_refl x, X.agreesF_refl xs, Bool.and_true, decide_true, beq_self_eq_true]
end
mutual
theorem S.agrees_refl (s : S) : S.agrees s s = true := by
  match s with
  | .ifS c a b => simp only [S.agrees, X.agrees_refl, S.agreesL_refl a, S.agreesL_refl b, Bool.and_true]
  | .switch k cs (some d) => simp only [S.agrees, X.agrees_refl, S.agreesC_refl cs, S.agreesL_refl d, Bool.and_true]
  | .block b | .loop b | .whileS _ b => simp only [S.agrees, X.agrees_refl, S.agreesL_refl b, Bool.and_true]
  | .run e => simp only [S.agrees]; split <;> simp_all [X.agrees_refl]
  | .setF .. | .switch _ _ none => rfl
  | .decl _ _ (some _) | .set .. | .setAt .. | .decl _ _ none | .ret _ | .cont | .brk => simp only [S.agrees, X.agreesV, X.agrees_refl, decide_true, Bool.and_true, Bool.true_or]
theorem S.agreesL_refl (ss : List S) : S.agreesL ss ss = true := by
  match ss with | [] => rfl | s :: ss => simp only [S.agreesL, S.agrees_refl s, S.agreesL_refl ss, Bool.and_true]
theorem S.agreesC_refl (cs : List (List X × Option String × List S)) : S.agreesC cs cs = true := by
  match cs with | [] => rfl | (_, _, b) :: cs => simp only [S.agreesC, S.agreesL_refl b, S.agreesC_refl cs, sameL_refl, Bool.and_true]
end

/-! ## Results -/

/-- One step after another, where the second may be given more fuel. -/
theorem soon_bind {α β} {p : Nat → Res α} {a : Res α} {f : α → Res β} {g : Nat → α → Res β} {r : Res β} (h : a.bind f = r) (hr : r ≠ .none)
    (ha : a ≠ .none → Soon fun m => p m = a) (hf : ∀ v, f v = r → Soon fun m => g m v = r) : Soon fun m => (p m).bind (g m) = r := by
  cases a with
  | none => exact absurd h.symm hr
  | long => exact (ha nofun).mono fun m e => by rw [e]; exact h
  | ok v => exact ((ha nofun).and (hf v h)).mono fun m e => by rw [e.1]; exact e.2
theorem soon_same {α} {a r : Res α} (h : a = r) : Soon fun _ => a = r := .all fun _ => h

theorem pickCase_agrees {u cs ds d d'} (h : S.agreesC cs ds = true) (hd : S.agreesL d d' = true) :
    S.agreesL (pickCase u cs d).1 (pickCase u ds d').1 = true ∧ (pickCase u cs d).2 = (pickCase u ds d').2 := by
  induction ds generalizing cs with
  | nil => cases cs with | nil => exact ⟨hd, rfl⟩ | cons => cases h
  | cons c ds ih =>
    obtain ⟨ms, _, b'⟩ := c
    cases cs with
    | nil => cases h
    | cons c cs =>
      obtain ⟨ns, _, b⟩ := c
      simp only [S.agreesC, Bool.and_eq_true] at h
      obtain ⟨⟨hn, hb⟩, h⟩ := h
      obtain rfl := sameL_eq hn
      simp only [pickCase]; split
      · exact ⟨hb, rfl⟩
      · exact ih h

/-- What code gives with some fuel, code that agrees with it gives with enough. -/
structure More (n : Nat) : Prop where
  bare : ∀ {M ρ x y r}, X.agrees (X.bare x) y = true → eval n M ρ x = r → r ≠ .none → Soon fun m => eval m M ρ y = r
  eval : ∀ {M ρ x y r}, X.agrees x y = true → eval n M ρ x = r → r ≠ .none → Soon fun m => eval m M ρ y = r
  evals : ∀ {M ρ xs ys r}, X.agreesL xs ys = true → evals n M ρ xs = r → r ≠ .none → Soon fun m => evals m M ρ ys = r
  evalF : ∀ {M ρ acc xs ys r}, X.agreesF xs ys = true → evalF n M ρ acc xs = r → r ≠ .none → Soon fun m => evalF m M ρ acc ys = r
  call : ∀ {M f vs r}, call n M f vs = r → r ≠ .none → Soon fun m => call m M f vs = r
  run : ∀ {M ρ ss ts r}, S.agreesL ss ts = true → run n M ρ ss = r → r ≠ .none → Soon fun m => run m M ρ ts = r
  andThen : ∀ {M e ss ts r}, S.agreesL ss ts = true → andThen n M e ss = r → r ≠ .none → Soon fun m => andThen m M e ts = r
  again : ∀ {M e s t ss ts r}, S.agrees s t = true → S.agreesL ss ts = true → again n M e s ss = r → r ≠ .none → Soon fun m => again m M e t ts = r

/-- `a > b` is `!(a <= b)`. -/
theorem gt_not_le {v w r} (h : binop ">" v w = r) (hr : r ≠ .none) :
    (binop "<=" v w).bind (unop "!") = r := by
  subst h
  cases v <;> cases w <;> first | exact absurd rfl hr | skip
  all_goals
    rename_i a b
    show Res.ok (Val.bool (!decide (a ≤ b))) = .ok (.bool (decide (b < a)))
    rw [← decide_not]; exact congrArg (fun b => Res.ok (Val.bool b)) (decide_eq_decide.2 (by omega))

theorem more_evals {n} (H : More n) {M ρ xs ys r} (h : X.agreesL xs ys = true) (e : evals (n + 1) M ρ xs = r) (hr : r ≠ .none) : Soon fun m => evals m M ρ ys = r := by
  refine .succ ?_
  match ys, xs with
  | [], [] => exact .all fun _ => by simpa only [evals] using e
  | [], _ :: _ | _ :: _, [] => cases h
  | y :: ys, x :: xs =>
    simp only [X.agreesL, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hd, h1⟩, h2⟩ := h
    by_cases hy : ∃ b, y = .dots b
    · obtain ⟨b, rfl⟩ := hy
      cases x <;> simp only [X.isDots, Bool.false_eq_true] at hd
      simp only [X.agrees] at h1
      simp only [evals] at e ⊢
      refine soon_bind e hr (fun hr => H.eval h1 rfl hr) fun v e => ?_
      refine soon_bind (p := fun _ => v.arr?) e hr (fun _ => soon_same rfl) fun v e => ?_
      exact soon_bind e hr (fun hr => H.evals h2 rfl hr) fun v e => soon_same e
    · have hy' : ∀ m, evals (m + 1) M ρ (y :: ys) = (eval m M ρ y).bind fun v => (evals m M ρ ys).bind fun vs => .ok (v :: vs) := fun m => by
        cases y <;> first | rfl | exact absurd ⟨_, rfl⟩ hy
      have hx' : evals (n + 1) M ρ (x :: xs) = (eval n M ρ x).bind fun v => (evals n M ρ xs).bind fun vs => .ok (v :: vs) := by
        cases x <;> first | rfl | (cases y <;> first | (cases hd; done) | exact absurd ⟨_, rfl⟩ hy)
      rw [hx'] at e; simp only [hy']
      exact soon_bind e hr (fun hr => H.eval h1 rfl hr) fun v e => soon_bind e hr (fun hr => H.evals h2 rfl hr) fun v e => soon_same e
theorem more_evalF {n} (H : More n) {M ρ acc xs ys r} (h : X.agreesF xs ys = true) (e : evalF (n + 1) M ρ acc xs = r) (hr : r ≠ .none) : Soon fun m => evalF m M ρ acc ys = r := by
  refine .succ ?_
  match ys, xs with
  | [], [] => exact .all fun _ => by simpa only [evalF] using e
  | [], _ :: _ | _ :: _, [] => cases h
  | (g, y) :: ys, (f, x) :: xs =>
    simp only [X.agreesF, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, hd⟩, h1⟩, h2⟩ := h
    by_cases hy : ∃ b, y = .dots b
    · obtain ⟨b, rfl⟩ := hy
      cases x <;> simp only [X.isDots, Bool.false_eq_true] at hd
      simp only [X.agrees] at h1
      simp only [evalF] at e ⊢
      refine soon_bind e hr (fun hr => H.eval h1 rfl hr) fun v e => ?_
      exact soon_bind (p := fun _ => v.obj?) e hr (fun _ => soon_same rfl) fun v e => H.evalF h2 e hr
    · have hy' : ∀ m, evalF (m + 1) M ρ acc ((f, y) :: ys) = (eval m M ρ y).bind fun v => evalF m M ρ (put acc f v) ys := fun m => by
        cases y <;> first | rfl | exact absurd ⟨_, rfl⟩ hy
      have hx' : evalF (n + 1) M ρ acc ((f, x) :: xs) = (eval n M ρ x).bind fun v => evalF n M ρ (put acc f v) xs := by
        cases x <;> first | rfl | (cases y <;> first | (cases hd; done) | exact absurd ⟨_, rfl⟩ hy)
      rw [hx'] at e; simp only [hy']
      exact soon_bind e hr (fun hr => H.eval h1 rfl hr) fun v e => H.evalF h2 e hr
theorem more_call {n} (H : More n) {M f vs r} (e : call (n + 1) M f vs = r) (hr : r ≠ .none) : Soon fun m => call m M f vs = r := by
  refine .succ ?_
  simp only [call] at e ⊢
  cases hf : find M.own f with
  | none => rw [hf] at e; exact absurd e.symm hr
  | some g =>
    rw [hf] at e; dsimp only at e ⊢
    split at e
    · rename_i hc; simp only [ite_eq_left hc]
      exact soon_bind e hr (fun hr => H.run (S.agreesL_refl _) rfl hr) fun v e => .all fun _ => e
    · exact absurd e.symm hr
theorem more_andThen {n} (H : More n) {M e' ss ts r} (h : S.agreesL ss ts = true) (e : andThen (n + 1) M e' ss = r) (hr : r ≠ .none) : Soon fun m => andThen m M e' ts = r := by
  refine .succ ?_
  cases e' <;> simp only [andThen] at e ⊢ <;> first | exact H.run h e hr | exact soon_same e
theorem more_again {n} (H : More n) {M e' s t ss ts r} (h' : S.agrees s t = true) (h : S.agreesL ss ts = true) (e : again (n + 1) M e' s ss = r) (hr : r ≠ .none) :
    Soon fun m => again m M e' t ts = r := by
  refine .succ ?_
  cases e' <;> simp only [again] at e ⊢ <;> first
    | exact H.run h e hr | exact soon_same e | exact H.run (by simp only [S.agreesL, h', h, Bool.and_true]) e hr
theorem callee_agrees {M ρ f g} (h : (match (generalizing := false) g with
      | .id b => match f with | .id a => decide (a = b) | _ => false
      | .mem b g => match f with | .mem a f => decide (f = g) && X.isId a == X.isId b && X.agrees a b | _ => false
      | g => match f with | .id _ | .mem .. => false | f => X.agrees f g) = true) :
    callee M ρ f = callee M ρ g ∨ (∃ a b m, callee M ρ f = .method a m ∧ callee M ρ g = .method b m ∧ X.agrees a b = true) := by
  cases g <;> cases f <;> simp only [Bool.false_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h <;> first
    | exact .inl rfl
    | (rw [h]; exact .inl rfl)
    | skip
  rename_i b g a f
  obtain ⟨⟨rfl, hi⟩, h⟩ := h
  by_cases ha : ∃ x, a = .id x
  · obtain ⟨x, rfl⟩ := ha
    cases b <;> simp only [X.isId, Bool.true_eq_false] at hi
    simp only [X.agrees, decide_eq_true_eq] at h; subst h; exact .inl rfl
  · have hb : ¬ ∃ x, b = .id x := fun ⟨x, hx⟩ => by subst hx; cases a <;> first | exact ha ⟨_, rfl⟩ | cases hi
    refine .inr ⟨a, b, f, ?_, ?_, h⟩
    · cases a <;> first | rfl | exact absurd ⟨_, rfl⟩ ha
    · cases b <;> first | rfl | exact absurd ⟨_, rfl⟩ hb

theorem callee_is_rt {M ρ f n} (h : callee M ρ f = .rt n) : f = .mem (.id "rt") n := by
  unfold callee at h
  split at h
  · split at h
    · cases h
    · cases h
    · split at h <;> cases h
  · split at h
    · cases h
    · split at h
      · rename_i e; cases h; rw [e]
      · split at h
        · cases h
        · split at h <;> cases h
  · cases h
  · cases h
theorem asksOf_some {es g} (h : (asksOf es).map (·.2.2) = some g) : ∃ k e, es = [k, e, .id g] := by
  unfold asksOf at h
  split at h
  · cases h; exact ⟨_, _, rfl⟩
  · cases h

theorem more_eval {n} (H : More n) {M ρ r} (x y : X) (h : X.agrees x y = true) (e : eval (n + 1) M ρ x = r) (hr : r ≠ .none) : Soon fun m => eval m M ρ y = r := by
  refine .succ ?_
  match y with
  | .cast t y =>
    simp only [eval]
    by_cases hx : ∃ t' x', x = .cast t' x'
    · obtain ⟨t', x', rfl⟩ := hx
      simp only [X.agrees] at h; simp only [eval] at e; exact H.eval h e hr
    · exact more_eval H x y (by cases x <;> first | exact h | exact absurd ⟨_, _, rfl⟩ hx) e hr
  | .id _ | .str _ | .sym _ =>
    cases x <;> simp only [X.agrees, Bool.false_eq_true, decide_eq_true_eq] at h
    subst h; simp only [eval] at e ⊢; exact soon_same e
  | .int .. | .chr _ =>
    cases x <;> simp only [X.agrees, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    all_goals first | obtain ⟨rfl, rfl⟩ := h | subst h
    all_goals simp only [eval, String.reduceEq, ite_true, ite_false] at e ⊢; exact soon_same e
  | .dots _ =>
    cases x <;> simp only [X.agrees, Bool.false_eq_true] at h
    simp only [eval] at e; exact absurd e.symm hr
  | .slice .. | .tup _ | .kw .. | .new .. | .isA .. | .isNull _ | .cls _ =>
    cases x <;> simp only [X.agrees, X.foreign, Bool.false_eq_true] at h
    all_goals simp only [eval] at e; exact absurd e.symm hr
  | .obj _ fs =>
    cases x <;> simp only [X.agrees, Bool.false_eq_true] at h
    simp only [eval] at e ⊢; exact soon_bind e hr (fun hr => H.evalF h rfl hr) fun v e => soon_same e
  | .arr fs =>
    cases x <;> simp only [X.agrees, Bool.false_eq_true] at h
    simp only [eval] at e ⊢; exact soon_bind e hr (fun hr => H.evals h rfl hr) fun v e => soon_same e
  | .un o y =>
    unfold X.agrees at h
    cases x <;> dsimp only at h <;> first | (cases h; done) | skip
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, h⟩ := h
      simp only [eval] at e ⊢; exact soon_bind e hr (fun hr => H.eval h rfl hr) fun v e => soon_same e
    · rename_i o a a'
      cases y <;> simp only [Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rename_i o' b b'
      obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, h1⟩, h2⟩ := h
      simp only [eval, String.reduceEq, ite_false] at e
      have : (eval n M ρ a).bind (fun v => (eval n M ρ a').bind fun w => (binop "<=" v w).bind (unop "!")) = r := by
        revert e
        cases eval n M ρ a <;> try exact id
        cases eval n M ρ a' <;> try exact id
        exact fun e => gt_not_le e hr
      have : Soon fun m => (eval m M ρ b).bind (fun v => (eval m M ρ b').bind fun w => (binop "<=" v w).bind (unop "!")) = r :=
        soon_bind this hr (fun hr => H.eval h1 rfl hr) fun v e => soon_bind e hr (fun hr => H.eval h2 rfl hr) fun v e => .all fun _ => e
      refine .succ (this.mono fun m e => ?_)
      simp only [eval, String.reduceEq, ite_false]
      rw [← e]
      cases eval m M ρ b <;> try rfl
      simp only [Res.bind]; cases eval m M ρ b' <;> rfl
  | .mem y g =>
    cases x <;> simp only [X.agrees, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [eval] at e ⊢; exact soon_bind e hr (fun hr => H.eval h rfl hr) fun v e => soon_same e
  | .idx y j =>
    by_cases hx : ∃ t x', x = .cast t x'
    · obtain ⟨t, x', rfl⟩ := hx
      cases x' <;> simp only [X.agrees, Bool.false_eq_true] at h
      rename_i a i
      obtain ⟨k, hk⟩ := H.eval (x := .idx a i) (y := .idx y j) (by simp only [X.agrees]; exact h) (by simpa only [eval] using e) hr
      exact ⟨k, fun m => by have := hk (m + 1); rwa [Nat.add_right_comm] at this⟩
    cases x <;> first | exact absurd ⟨_, _, rfl⟩ hx | skip
    all_goals simp only [X.agrees, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [eval] at e ⊢
    exact soon_bind e hr (fun hr => H.eval h.1 rfl hr) fun v e => soon_bind e hr (fun hr => H.eval h.2 rfl hr) fun v e => soon_same e
  | .bin o y y' =>
    cases x <;> simp only [X.agrees, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, h1⟩, h2⟩ := h
    simp only [eval] at e ⊢
    refine soon_bind e hr (fun hr => H.eval h1 rfl hr) fun v e => ?_
    split at e
    · rename_i ho; simp only [ite_eq_left ho]
      refine soon_bind (p := fun _ => v.bool?) e hr (fun _ => soon_same rfl) fun t e => ?_
      cases t
      · exact .all fun _ => e
      · exact H.eval h2 e hr
    · rename_i ho; simp only [ite_eq_right ho]
      split at e
      · rename_i ho; simp only [ite_eq_left ho]
        refine soon_bind (p := fun _ => v.bool?) e hr (fun _ => soon_same rfl) fun t e => ?_
        cases t
        · exact H.eval h2 e hr
        · exact .all fun _ => e
      · rename_i ho; simp only [ite_eq_right ho]
        exact soon_bind e hr (fun hr => H.eval h2 rfl hr) fun v e => soon_same e
  | .cond c y y' =>
    cases x <;> simp only [X.agrees, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [eval] at e ⊢
    refine soon_bind e hr (fun hr => H.eval h.1.1 rfl hr) fun v e => ?_
    refine soon_bind (p := fun _ => v.bool?) e hr (fun _ => soon_same rfl) fun t e => ?_
    cases t
    · exact H.eval h.2 e hr
    · exact H.eval h.1.2 e hr
  | .call g fs =>
    unfold X.agrees at h
    cases x <;> dsimp only at h <;> first | (cases h; done) | skip
    rename_i f es
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨hc, ha⟩, h⟩ := h
    simp only [eval] at e ⊢
    rcases callee_agrees (M := M) (ρ := ρ) hc with hc | ⟨a, b, m, h1, h2, hc⟩
    · rw [hc] at e
      cases hg : callee M ρ g <;> rw [hg] at e <;> dsimp only at e ⊢
      case bad => exact absurd e.symm hr
      case method a f => exact soon_bind e hr (fun hr => H.eval (X.agrees_refl a) rfl hr) fun v e => soon_bind e hr (fun hr => H.evals h rfl hr) fun v e => soon_same e
      case rt f' =>
        split at e
        · rename_i hf; simp only [hf, ite_true]; exact soon_bind e hr (fun hr => H.evals h rfl hr) fun v e => H.call e hr
        rename_i hf; simp only [hf, Bool.false_eq_true, ite_false]
        split at e
        · rename_i hf; simp only [ite_eq_left hf]; exact soon_bind e hr (fun hr => H.evals h rfl hr) fun v e => soon_same e
        rename_i hm; simp only [ite_eq_right hm]
        split at e
        · rename_i ha'; subst ha'; simp only [ite_true]
          obtain rfl := callee_is_rt (hc.trans hg)
          simp only [asksSame, decide_true, Bool.and_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at ha
          cases ho : asksOf es with
          | none => rw [ho] at e; exact absurd e.symm hr
          | some p =>
            obtain ⟨k, x, i⟩ := p
            rw [ho] at e ha
            obtain ⟨k0, x0, rfl⟩ := asksOf_some (congrArg (Option.map (·.2.2)) ho)
            cases ho
            obtain ⟨k', x', rfl⟩ := asksOf_some ha.symm
            simp only [X.agreesL, Bool.and_eq_true] at h
            simp only [asksOf]
            dsimp only at e
            split at e
            · exact absurd e.symm hr
            · rename_i hi; simp only [hi, Bool.false_eq_true, ite_false]
              exact soon_bind e hr (fun hr => H.eval h.1.2 rfl hr) fun v e => soon_bind e hr (fun hr => H.eval h.2.1.2 rfl hr) fun v e =>
              soon_bind e hr (fun hr => H.call rfl hr) fun v e => soon_same e
        · exact absurd e.symm hr
      case own f => exact soon_bind e hr (fun hr => H.evals h rfl hr) fun v e => H.call e hr
      case other F f =>
        refine soon_bind e hr (fun hr => H.evals h rfl hr) fun v e => ?_
        by_cases he : F.exports.contains f = true
        · simp only [ite_eq_left he] at e ⊢; exact H.call e hr
        · simp only [ite_eq_right he] at e; exact absurd e.symm hr
      all_goals exact soon_bind e hr (fun hr => H.evals h rfl hr) fun v e => soon_same e
    · rw [h1] at e; rw [h2]; dsimp only at e ⊢
      exact soon_bind e hr (fun hr => H.eval hc rfl hr) fun v e => soon_bind e hr (fun hr => H.evals h rfl hr) fun v e => soon_same e

theorem more_bare {n} (H : More n) {M ρ x y r} (h : X.agrees (X.bare x) y = true) (e : eval (n + 1) M ρ x = r) (hr : r ≠ .none) : Soon fun m => eval m M ρ y = r := by
  by_cases hx : ∃ t x', x = .cast t x'
  · obtain ⟨t, x', rfl⟩ := hx
    exact H.eval (x := x') h (by simpa only [eval] using e) hr
  · exact more_eval H x y (by cases x <;> first | exact h | exact absurd ⟨_, _, rfl⟩ hx) e hr
theorem more_value {n} (H : More n) {M ρ x y r} (h : X.agreesV x y = true) (e : eval n M ρ x = r) (hr : r ≠ .none) : Soon fun m => eval m M ρ y = r := by
  rcases (Bool.or_eq_true _ _).mp h with h | h
  · exact H.eval h e hr
  · exact H.bare h e hr

theorem more_run {n} (H : More n) {M ρ ss ts r} (h : S.agreesL ss ts = true) (e : run (n + 1) M ρ ss = r) (hr : r ≠ .none) : Soon fun m => run m M ρ ts = r := by
  refine .succ ?_
  match ts, ss with
  | [], [] => exact .all fun _ => by simpa only [run] using e
  | [], _ :: _ | _ :: _, [] => cases h
  | t :: ts, s :: ss =>
    simp only [S.agreesL, Bool.and_eq_true] at h
    obtain ⟨h', h⟩ := h
    match t with
    | .decl _ _ (some _) =>
      match s with
      | .decl _ _ (some _) =>
        simp only [S.agrees, Bool.and_eq_true, decide_eq_true_eq] at h'
        obtain ⟨⟨rfl, _⟩, h'⟩ := h'
        simp only [run] at e ⊢; exact soon_bind e hr (fun hr => more_value H h' rfl hr) fun v e => H.run h e hr
    | .decl _ _ none =>
      match s with
      | .decl _ _ none =>
        simp only [S.agrees, Bool.and_eq_true, decide_eq_true_eq] at h'
        obtain ⟨rfl, _⟩ := h'; simp only [run] at e ⊢; exact H.run h e hr
    | .set _ _ =>
      cases s <;> simp only [S.agrees, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h'
      obtain ⟨rfl, h'⟩ := h'
      simp only [run] at e ⊢; exact soon_bind e hr (fun hr => more_value H h' rfl hr) fun v e => H.run h e hr
    | .run y =>
      cases s <;> simp only [S.agrees, Bool.false_eq_true] at h'
      rename_i x
      simp only [run] at e ⊢
      cases hx : pushed x with
      | none => rw [hx] at e; exact absurd e.symm hr
      | some p =>
        cases hy : pushed y with
        | none => rw [hx, hy] at h'; cases h'
        | some q =>
          simp only [hx, hy, Bool.and_eq_true, decide_eq_true_eq] at e h' ⊢
          obtain ⟨h1, h'⟩ := h'
          rw [h1] at e
          exact soon_bind (p := fun _ => _) e hr (fun _ => soon_same rfl) fun v e => soon_bind (p := fun _ => _) e hr (fun _ => soon_same rfl) fun v e =>
            soon_bind e hr (fun hr => H.eval h' rfl hr) fun v e => H.run h e hr
    | .setAt _ _ _ =>
      cases s <;> simp only [S.agrees, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h'
      obtain ⟨⟨rfl, h1⟩, h2⟩ := h'
      simp only [run] at e ⊢
      refine soon_bind (p := fun _ => _) e hr (fun _ => soon_same rfl) fun v e => soon_bind (p := fun _ => _) e hr (fun _ => soon_same rfl) fun v e =>
        soon_bind e hr (fun hr => H.eval h1 rfl hr) fun j e => soon_bind e hr (fun hr => H.eval h2 rfl hr) fun w e =>
        soon_bind (p := fun _ => _) e hr (fun _ => soon_same rfl) fun _ e => ?_
      cases j <;> dsimp only at e ⊢ <;> first | exact absurd e.symm hr | exact H.run h e hr
    | .ret _ =>
      cases s <;> simp only [S.agrees, Bool.false_eq_true] at h'
      simp only [run] at e ⊢; exact soon_bind e hr (fun hr => H.eval h' rfl hr) fun v e => soon_same e
    | .cont | .brk =>
      cases s <;> simp only [S.agrees, Bool.false_eq_true] at h'
      simp only [run] at e ⊢; exact soon_same e
    | .block _ =>
      cases s <;> simp only [S.agrees, Bool.false_eq_true] at h'
      simp only [run] at e ⊢; exact soon_bind e hr (fun hr => H.run h' rfl hr) fun v e => H.andThen h e hr
    | .loop b' =>
      cases s <;> simp only [S.agrees, Bool.false_eq_true] at h'
      simp only [run] at e ⊢; exact soon_bind e hr (fun hr => H.run h' rfl hr) fun v e => H.again (by simpa only [S.agrees] using h') h e hr
    | .whileS _ _ =>
      cases s <;> simp only [S.agrees, Bool.false_eq_true, Bool.and_eq_true] at h'
      simp only [run] at e ⊢
      refine soon_bind e hr (fun hr => H.eval h'.1 rfl hr) fun v e => soon_bind (p := fun _ => _) e hr (fun _ => soon_same rfl) fun t e => ?_
      cases t
      · exact H.run h e hr
      · exact soon_bind e hr (fun hr => H.run h'.2 rfl hr) fun v e => H.again (by simp only [S.agrees, h'.1, h'.2, Bool.and_true]) h e hr
    | .ifS _ _ _ =>
      cases s <;> simp only [S.agrees, Bool.false_eq_true, Bool.and_eq_true] at h'
      simp only [run] at e ⊢
      refine soon_bind e hr (fun hr => H.eval h'.1.1 rfl hr) fun v e => soon_bind (p := fun _ => _) e hr (fun _ => soon_same rfl) fun t e => ?_
      exact soon_bind e hr (fun hr => H.run (by cases t with | false => exact h'.2 | true => exact h'.1.2) rfl hr) fun v e => H.andThen h e hr
    | .setF .. | .switch _ _ none =>
      have : S.foreign s = true := by simpa only [S.agrees] using h'
      unfold S.foreign at this
      split at this
      · simp only [run] at e; exact absurd e.symm hr
      · simp only [run] at e; exact absurd e.symm hr
      · cases this
    | .switch k' cs' (some d') =>
      match s with
      | .switch k cs (some d) =>
      simp only [S.agrees, Bool.and_eq_true] at h'
      simp only [run] at e ⊢
      refine soon_bind e hr (fun hr => H.eval h'.1.1 rfl hr) fun v e => soon_bind (p := fun _ => _) e hr (fun _ => soon_same rfl) fun u e => ?_
      obtain ⟨hb, hl⟩ := pickCase_agrees (u := u) h'.1.2 h'.2
      rw [hl] at e
      refine soon_bind e hr (fun hr => H.run hb rfl hr) fun v e => ?_
      cases hv : v.pop ρ <;> rw [hv] at e <;> dsimp only at e ⊢ <;> first
        | exact H.run h e hr | exact soon_same e | skip
      split at e
      · rename_i hl; simp only [ite_eq_left hl]; exact H.run h e hr
      · exact absurd e.symm hr

theorem more (n : Nat) : More n := by
  induction n with
  | zero => constructor <;> intros <;> rename_i e hr <;> first | exact absurd (by simpa only [eval, evals, evalF, call, run, andThen, again] using e.symm) hr
  | succ n H =>
    exact ⟨more_bare H, more_eval H _ _, more_evals H, more_evalF H, more_call H, more_run H, more_andThen H, more_again H⟩

/-- Statements that agree with some give what they give. -/
theorem Runs.agrees {M ρ ss ts r} (h : Runs M ρ ss r) (ha : S.agreesL ss ts = true) : Runs M ρ ts r := by
  obtain ⟨n, h⟩ := h
  have h := h 0
  have hr : run (0 + n) M ρ ss ≠ .none := by rcases h with h | h <;> rw [h] <;> nofun
  exact ((more _).run ha rfl hr).mono fun m e => by rw [e]; exact h

end Leanto.Backend.TypeScript
