import Leanto.Backend.Rust.RustFuel
/-!
# Trees that differ in what doesn't matter

A file has `&`, `*`, `clone`, `as_ref`, `to_owned` and `std::sync::Arc::new` where rustc wants them. Values never change, so these give the value
that they are written of. `agrees` checks that a tree is another one with them, and a tree that agrees gives the same. (An arm that is
long has braces, too.)
-/
namespace Leanto.Backend.Rust.Model
open Read

def kept (m : String) : Bool := decide (m = "clone" ∨ m = "as_ref" ∨ m = "to_owned")
/-- (`..` says nothing about a value: rustc wants it where a field isn't named.) -/
def patAgrees : Pat → Pat → Bool
  | .wild, .wild => true
  | .path p, .path q => decide (p = q)
  | .struct p fs _, .struct q gs _ => decide (p = q) && decide (fs = gs)
  | .tuple p x, .tuple q y => decide (p = q) && decide (x = y)
  | _, _ => false
def patsAgree : List Pat → List Pat → Bool
  | [], [] => true
  | p :: ps, q :: qs => patAgrees p q && patsAgree ps qs
  | _, _ => false

/-- What `let` says of a type matters for a literal alone. -/
def tyAgrees (t u : List String) : Bool := decide (t = u) ||
  t.isEmpty && !["u8", "u16", "u32", "u64", "Nat", "Int"].any fun n => decide (u = [n])

mutual
/-- `y` is `x`, with references and copies. -/
def agrees (x y : RE) : Bool :=
  match y with
  | .un o b => if o = "&" ∨ o = "*" ∨ o = arcNew then agrees x b else match x with | .un p a => decide (p = o) && agrees a b | _ => false
  | .method b m fs => if kept m && fs.isEmpty then agrees x b else
    match x with | .method a k es => decide (k = m) && agrees a b && agreesL es fs | _ => false
  | .path q => match x with | .path p => decide (p = q) | _ => false
  | .int n w => match x with | .int k v => decide (k = n) && decide (v = w) | _ => false
  | .chr n => match x with | .chr k => decide (k = n) | _ => false
  | .str s => match x with | .str t => decide (t = s) | _ => false
  | .bin o b b' => match x with | .bin p a a' => decide (p = o) && agrees a b && agrees a' b' | _ => false
  | .cast b t => match x with | .cast a s => decide (s = t) && agrees a b | _ => false
  | .call (.path q) fs => match x with | .call (.path p) es => decide (p = q) && agreesL es fs | _ => false
  | .call .. => false
  | .field b g => match x with | .field a f => decide (f = g) && agrees a b | _ => false
  | .index b j => match x with | .index a i => agrees a b && agrees i j | _ => false
  | .tuple fs => match x with | .tuple es => agreesL es fs | _ => false
  | .struct q fs b => match x with | .struct p es a => decide (p = q) && agreesF es fs && agreesO a b | _ => false
  | .isMatch b qs => match x with | .isMatch a ps => agrees a b && patsAgree ps qs | _ => false
  | .unreachable => match x with | .unreachable => true | _ => false
  | .ifE q b c => match x with | .ifE p a d => agrees p q && agreesB a b && agreesE d c | _ => false
  | .ifLet q e b c => match x with | .ifLet p f a d => patAgrees p q && agrees f e && agreesB a b && agreesE d c | _ => false
  | .matchE b bs => match x with | .matchE a as => agrees a b && agreesA as bs | _ => false
  | .block b => match x with
    | .block a => agreesB a b
    -- (`{ e }` is `e`, and `{ return e; }` is `return e`)
    | .ret a => match b with | .mk [] (some e) => agrees (.ret a) e | .mk [.run (.ret e)] none => agrees a e | _ => false
    | x => match b with | .mk [] (some e) => agrees x e | _ => false
  | .ret b => match x with | .ret a => agrees a b | _ => false
  | .cont => match x with | .cont => true | _ => false
termination_by structural y
def agreesL (xs ys : List RE) : Bool :=
  match ys with
  | [] => xs.isEmpty
  | y :: ys => match xs with | x :: xs => agrees x y && agreesL xs ys | [] => false
termination_by structural ys
def agreesF (xs ys : List (String × RE)) : Bool :=
  match ys with
  | [] => xs.isEmpty
  | (g, y) :: ys => match xs with | (f, x) :: xs => decide (f = g) && agrees x y && agreesF xs ys | [] => false
termination_by structural ys
def agreesO (x y : Option RE) : Bool :=
  match y with
  | none => x.isNone
  | some y => match x with | some x => agrees x y | none => false
termination_by structural y
def agreesE (x y : Option B) : Bool :=
  match y with
  | none => x.isNone
  | some y => match x with | some x => agreesB x y | none => false
termination_by structural y
def agreesA (xs ys : List (List Pat × RE)) : Bool :=
  match ys with
  | [] => xs.isEmpty
  | (qs, y) :: ys => match xs with | (ps, x) :: xs => patsAgree ps qs && agrees x y && agreesA xs ys | [] => false
termination_by structural ys
def agreesB (x y : B) : Bool :=
  match y with | .mk ts f => match x with | .mk ss e => agreesS ss ts && agreesO e f
termination_by structural y
def agreesS (xs ys : List St) : Bool :=
  match ys with
  | [] => xs.isEmpty
  | y :: ys => match xs with | x :: xs => agrees1 x y && agreesS xs ys | [] => false
termination_by structural ys
def agrees1 (x y : St) : Bool :=
  match y with
  | .letS y u f => match x with | .letS x t e => decide (x = y) && (f.isNone || tyAgrees t u) && agreesO e f | _ => false
  | .letElse q f c => match x with | .letElse p e b => patAgrees p q && agrees e f && agreesB b c | _ => false
  | .assign y f => match x with | .assign x e => decide (x = y) && agrees e f | _ => false
  | .run f => match x with | .run e => agrees e f | _ => false
termination_by structural y
end

theorem ty_agrees {t u v} (h : tyAgrees t u = true) : typed t v = typed u v := by
  simp only [tyAgrees, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, List.isEmpty_iff] at h
  rcases h with rfl | ⟨rfl, h⟩
  · rfl
  · match u with
    | [] | _ :: _ :: _ => cases v <;> rfl
    | [u] => cases v <;> simp_all [typed, width]

/-! ## Patterns -/

theorem pat_agrees {v p q} (h : patAgrees p q = true) : Pat.run v p = Pat.run v q := by
  cases p <;> cases q <;> simp only [patAgrees, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
  · rfl
  · rw [h]
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · obtain ⟨rfl, rfl⟩ := h; rfl
theorem pats_agree {v} : ∀ {ps qs}, patsAgree ps qs = true → anyPat v ps = anyPat v qs
  | [], [], _ => rfl
  | p :: ps, q :: qs, h => by
    simp only [patsAgree, Bool.and_eq_true] at h
    simp only [anyPat, pat_agrees h.1, pats_agree h.2]
theorem arms_agree {v} : ∀ {as bs}, agreesA as bs = true →
    (armOf v as = none ∧ armOf v bs = none) ∨ ∃ new e f, armOf v as = some (new, e) ∧ armOf v bs = some (new, f) ∧ agrees e f = true
  | [], [], _ => .inl ⟨rfl, rfl⟩
  | (ps, e) :: as, (qs, f) :: bs, h => by
    simp only [agreesA, Bool.and_eq_true] at h
    simp only [armOf, pats_agree h.1.1]
    cases anyPat v qs with
    | none => exact .inl ⟨rfl, rfl⟩
    | some r => cases r with
      | none => exact arms_agree h.2
      | some new => exact .inr ⟨new, e, f, rfl, rfl, h.1.2⟩
  | [], _ :: _, h | _ :: _, [], h => absurd h (by rw [agreesA.eq_def]; simp)

/-! ## Results -/

/-- `f` gives `r`, with enough fuel. -/
def Gives {α} (f : Nat → Option α) (r : α) : Prop := ∃ n, ∀ m, n ≤ m → f m = some r
theorem Gives.of {α} {f : Nat → Option α} {r} (hf : ∀ n, Le (f n) (f (n + 1))) (h : ∃ n, f n = some r) : Gives f r :=
  h.imp fun _ h _ hm => more hf hm r h
theorem Gives.succ {α} {f g : Nat → Option α} {r} (h : Gives f r) (e : ∀ n, g (n + 1) = f n) : Gives g r := by
  obtain ⟨n, h⟩ := h
  refine ⟨n + 1, fun m hm => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [e]; exact h m (by omega)
theorem Gives.const {α} {a : Option α} {r} (h : a = some r) : Gives (fun _ => a) r := ⟨0, fun _ _ => h⟩
theorem Gives.next {a : Option Ctl} {k : Val → Env → Option Ctl} {b : Nat → Option Ctl} {k' : Nat → Val → Env → Option Ctl} {r}
    (h : next a k = some r) (ha : ∀ {c}, a = some c → Gives b c) (hk : ∀ {v ρ}, k v ρ = some r → Gives (k' · v ρ) r) :
    Gives (fun n => next (b n) (k' n)) r := by
  cases a with
  | none => cases h
  | some c =>
    obtain ⟨n, hn⟩ := ha rfl
    cases c with
    | val v ρ =>
      obtain ⟨m, hm⟩ := hk h
      exact ⟨max n m, fun i hi => by dsimp only; rw [hn i (by omega)]; exact hm i (by omega)⟩
    | ret | cont => exact ⟨n, fun i hi => by dsimp only; rw [hn i hi]; exact h⟩
theorem Gives.bind {α β} {a : Option α} {k : α → Option β} {b : Nat → Option α} {k' : Nat → α → Option β} {r}
    (h : a.bind k = some r) (ha : ∀ {c}, a = some c → Gives b c) (hk : ∀ {v}, k v = some r → Gives (k' · v) r) :
    Gives (fun n => (b n).bind (k' n)) r := by
  cases a with
  | none => cases h
  | some c =>
    obtain ⟨n, hn⟩ := ha rfl; obtain ⟨m, hm⟩ := hk h
    exact ⟨max n m, fun i hi => by dsimp only; rw [hn i (by omega)]; exact hm i (by omega)⟩
theorem Gives.map {α β} {a : Option α} {k : α → β} {b : Nat → Option α} {r}
    (h : a.map k = some r) (ha : ∀ {c}, a = some c → Gives b c) : Gives (fun n => (b n).map k) r := by
  cases a with
  | none => cases h
  | some c => obtain ⟨n, hn⟩ := ha rfl; exact ⟨n, fun i hi => by dsimp only; rw [hn i hi]; exact h⟩

/-! ## Runs -/

variable {M : Module}
theorem kept_gives {m} {v} (h : kept m = true) : method v m [] = some v := by
  simp only [kept, decide_eq_true_eq] at h; simp [method, h]
theorem fields_agree : ∀ {es fs : List (String × RE)}, agreesF es fs = true → es.map (·.1) = fs.map (·.1) ∧ agreesL (es.map (·.2)) (fs.map (·.2)) = true
  | [], [], _ => ⟨rfl, by simp [agreesL]⟩
  | (f, e) :: es, (g, e') :: fs, h => by
    simp only [agreesF, Bool.and_eq_true, decide_eq_true_eq] at h
    have := fields_agree h.2
    simp only [List.map_cons, agreesL, h.1.1, h.1.2, this.1, this.2, Bool.and_self, and_self]
  | [], _ :: _, h | _ :: _, [], h => absurd h (by rw [agreesF.eq_def]; simp)

mutual
theorem eval_agrees (n : Nat) (x y : RE) (h : agrees x y = true) {ρ r} (hr : eval n M ρ x = some r) : Gives (eval · M ρ y) r := by
  match n, y with
  | 0, _ => simp [eval] at hr
  | n + 1, .un o b =>
    rw [agrees.eq_def] at h; dsimp only at h
    split at h
    · rename_i ho
      obtain ⟨k, hk⟩ := eval_agrees (n + 1) x b h hr
      refine Gives.succ (f := fun m => next (eval m M ρ b) fun v ρ => (unop o v).map (Ctl.val · ρ)) ⟨k, fun m hm => ?_⟩ fun _ => by rw [eval]
      have hk := hk m hm; dsimp only at hk ⊢; rw [hk]
      cases r <;> simp [next, unop, ho]
    · cases x <;> simp only [Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, h⟩ := h
      rw [eval] at hr
      exact (Gives.next hr (eval_agrees n _ b h) .const).succ fun _ => by rw [eval]
  | n + 1, .method b m fs =>
    rw [agrees.eq_def] at h; dsimp only at h
    split at h
    · rename_i ho
      simp only [Bool.and_eq_true, List.isEmpty_iff] at ho
      obtain ⟨ho, rfl⟩ := ho
      obtain ⟨k, hk⟩ := eval_agrees (n + 1) x b h hr
      refine Gives.succ (f := fun i => next (eval i M ρ b) fun v ρ => (evals i M ρ []).bind fun (vs, ρ) => (method v m vs).map (Ctl.val · ρ))
        ⟨k + 1, fun i hi => ?_⟩ fun _ => by rw [eval]; rfl
      obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have hk := hk (i + 1) (by omega); dsimp only at hk ⊢; rw [hk]
      cases r <;> simp [next, evals, kept_gives ho]
    · cases x <;> simp only [Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, h⟩, h'⟩ := h
      rw [eval] at hr
      exact (Gives.next hr (eval_agrees n _ b h) fun hr => Gives.bind hr (evals_agrees n _ fs h') .const).succ fun _ => by rw [eval]
  | n + 1, .path _ | n + 1, .int .. | n + 1, .chr _ | n + 1, .str _ | n + 1, .unreachable | n + 1, .cont =>
    cases x <;> simp only [agrees, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    all_goals first | (obtain ⟨rfl, rfl⟩ := h) | subst h | skip
    all_goals exact .of (fun k => (step k).eval _ _ _) ⟨_, hr⟩
  | n + 1, .bin o b b' =>
    cases x <;> simp only [agrees, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, h⟩, h'⟩ := h
    rw [eval] at hr
    refine (Gives.next hr (eval_agrees n _ b h) fun {v ρ} hr => ?_).succ fun _ => by rw [eval]
    dsimp only at hr ⊢
    split at hr
    · rename_i ho; simp only [ho, ite_true]
      split at hr
      · exact eval_agrees n _ b' h' hr
      · exact .const hr
      · cases hr
    · rename_i ho; simp only [ho, ite_false]
      split at hr
      · rename_i ho; simp only [ho, ite_true]
        split at hr
        · exact eval_agrees n _ b' h' hr
        · exact .const hr
        · cases hr
      · rename_i ho; simp only [ho, ite_false]
        exact Gives.next hr (eval_agrees n _ b' h') .const
  | n + 1, .cast b _ | n + 1, .field b _ =>
    cases x <;> simp only [agrees, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    rw [eval] at hr
    exact (Gives.next hr (eval_agrees n _ b h) .const).succ fun _ => by rw [eval]
  | n + 1, .index b j =>
    cases x <;> simp only [agrees, Bool.false_eq_true, Bool.and_eq_true] at h
    rw [eval] at hr
    exact (Gives.next hr (eval_agrees n _ b h.1) fun hr => Gives.next hr (eval_agrees n _ j h.2) .const).succ fun _ => by rw [eval]
  | n + 1, .tuple fs =>
    cases x <;> simp only [agrees, Bool.false_eq_true] at h
    rw [eval] at hr
    exact (Gives.bind hr (evals_agrees n _ fs h) .const).succ fun _ => by rw [eval]
  | n + 1, .struct q fs b =>
    cases x <;> simp only [agrees, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, h⟩, h'⟩ := h
    have hf := fields_agree h
    rename_i base
    match b, base with
    | none, some _ | some _, none => simp [agreesO] at h'
    | none, none =>
      rw [eval, hf.1] at hr
      exact (Gives.bind hr (evals_agrees n _ (fs.map (·.2)) hf.2) .const).succ fun _ => by rw [eval]
    | some b, some a =>
      simp only [agreesO] at h'
      rw [eval, hf.1] at hr
      exact (Gives.bind hr (evals_agrees n _ (fs.map (·.2)) hf.2) fun hr => Gives.next hr (eval_agrees n a b h') .const).succ fun _ => by rw [eval]
  | n + 1, .isMatch b qs =>
    cases x <;> simp only [agrees, Bool.false_eq_true, Bool.and_eq_true] at h
    rw [eval] at hr; simp only [pats_agree h.2] at hr
    exact (Gives.next hr (eval_agrees n _ b h.1) .const).succ fun _ => by rw [eval]
  | n + 1, .call f fs =>
    rw [agrees.eq_def] at h
    cases f <;> dsimp only at h <;> try cases h
    split at h
    case h_2 => cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    rw [eval] at hr
    refine (Gives.bind hr (evals_agrees n _ fs h) fun {v} hr => ?_).succ fun _ => by rw [eval]
    dsimp only at hr ⊢
    split at hr
    · split at hr
      · exact .const hr
      · cases hr
      · split at hr
        · rename_i hf; simp only [hf, ite_true]
          exact Gives.map hr fun h => .of (fun k => (step k).call _ _ _) ⟨_, h⟩
        · rename_i hf; simp only [hf]; exact .const hr
    · exact .const hr
    · cases hr
  | n + 1, .ifE q b c =>
    cases x <;> simp only [agrees, Bool.false_eq_true, Bool.and_eq_true] at h
    rename_i d
    rw [eval] at hr
    refine (Gives.next hr (eval_agrees n _ q h.1.1) fun {v ρ} hr => ?_).succ fun _ => by rw [eval]
    try dsimp only at hr ⊢
    split at hr
    · exact block_agrees n _ b h.1.2 hr
    · cases c with
      | none => cases d <;> simp [agreesE] at h; exact .const hr
      | some c => cases d <;> simp only [agreesE, Bool.false_eq_true, and_false] at h; exact block_agrees n _ c h.2 hr
    · cases hr
  | n + 1, .ifLet q e b c =>
    cases x <;> simp only [agrees, Bool.false_eq_true, Bool.and_eq_true] at h
    rename_i d
    rw [eval] at hr; simp only [pat_agrees h.1.1.1] at hr
    refine (Gives.next hr (eval_agrees n _ e h.1.1.2) fun {v ρ} hr => Gives.bind hr .const fun {o} hr => ?_).succ fun _ => by rw [eval]
    cases o with
    | some new => exact Gives.map hr (block_agrees n _ b h.1.2)
    | none => cases c with
      | none => cases d <;> simp [agreesE] at h; exact .const hr
      | some c => cases d <;> simp only [agreesE, Bool.false_eq_true, and_false] at h; exact block_agrees n _ c h.2 hr
  | n + 1, .matchE b bs =>
    cases x <;> simp only [agrees, Bool.false_eq_true, Bool.and_eq_true] at h
    rw [eval] at hr
    refine (Gives.next hr (eval_agrees n _ b h.1) fun {v ρ} hr => ?_).succ fun _ => by rw [eval]
    try dsimp only at hr ⊢
    rcases arms_agree (v := v) h.2 with ⟨h1, _⟩ | ⟨new, e, f, h1, h2, ha⟩
    · rw [h1] at hr; cases hr
    · rw [h1] at hr; rw [h2]; exact Gives.map hr (eval_agrees n e f ha)
  | n + 1, .block b =>
    -- `{ e }`, whatever `x` is
    have one : ∀ (x e : RE), (∀ {r}, eval (n + 1) M ρ x = some r → Gives (eval · M ρ e) r) → eval (n + 1) M ρ x = some r →
        Gives (eval · M ρ (.block (.mk [] (some e)))) r := fun x e ih hr => by
      obtain ⟨k, hk⟩ := ih hr
      refine ⟨k + 3, fun i hi => ?_⟩
      obtain ⟨i, rfl⟩ : ∃ j, i = j + 3 := ⟨i - 3, by omega⟩
      have hk := hk i (by omega); dsimp only at hk ⊢
      have := (frame i).eval M ρ e
      rw [hk] at this
      rw [eval, block, stmts, hk, Option.map_some, leave_same this]
    rw [agrees.eq_def] at h; dsimp only at h
    split at h
    · rw [eval] at hr
      exact (block_agrees n _ b h hr).succ fun _ => by rw [eval]
    · rename_i a
      split at h
      · rename_i e; exact one _ e (fun hr => eval_agrees (n + 1) _ e h hr) hr
      · rename_i e
        obtain ⟨k, hk⟩ := eval_agrees (n + 1) (.ret a) (.ret e) (by rw [agrees.eq_def]; exact h) hr
        refine ⟨k + 3, fun i hi => ?_⟩
        obtain ⟨i, rfl⟩ : ∃ j, i = j + 3 := ⟨i - 3, by omega⟩
        have hk := hk i (by omega); dsimp only at hk ⊢
        have := (frame i).eval M ρ (.ret e)
        rw [hk] at this
        have never : ∀ v ρ', r ≠ .val v ρ' := fun v ρ' he => by
          subst he; rw [eval] at hr
          cases h : eval n M ρ a with
          | none => rw [h] at hr; cases hr
          | some c => rw [h] at hr; cases c <;> cases hr
        rw [eval, block, stmts, hk]
        cases r with
        | val v ρ' => exact absurd rfl (never v ρ')
        | _ => simp only [next, Option.map_some, leave_same this]
      · cases h
    · split at h
      · rename_i e; exact one _ e (fun hr => eval_agrees (n + 1) _ e h hr) hr
      · cases h
  | n + 1, .ret b =>
    cases x <;> simp only [agrees, Bool.false_eq_true] at h
    rw [eval] at hr
    exact (Gives.next hr (eval_agrees n _ b h) .const).succ fun _ => by rw [eval]
termination_by (n, sizeOf y)
theorem evals_agrees (n : Nat) (xs ys : List RE) (h : agreesL xs ys = true) {ρ r} (hr : evals n M ρ xs = some r) : Gives (evals · M ρ ys) r := by
  match n, xs, ys with
  | 0, _, _ => simp [evals] at hr
  | n + 1, [], [] => exact .of (fun k => (step k).evals _ _ _) ⟨_, hr⟩
  | n + 1, [], _ :: _ | n + 1, _ :: _, [] => exact absurd h (by rw [agreesL.eq_def]; simp)
  | n + 1, x :: xs, y :: ys =>
    simp only [agreesL, Bool.and_eq_true] at h
    rw [evals] at hr
    cases hx : eval n M ρ x with
    | none => rw [hx] at hr; cases hr
    | some c =>
      rw [hx] at hr
      cases c with
      | val v ρ' =>
        obtain ⟨k, hk⟩ := eval_agrees n x y h.1 hx
        obtain ⟨m, hm⟩ := Gives.map hr (evals_agrees n xs ys h.2)
        refine Gives.succ (f := fun m => match eval m M ρ y with | some (.val v ρ) => (evals m M ρ ys).map fun (vs, ρ) => (v :: vs, ρ) | _ => none)
          ⟨max k m, fun i hi => ?_⟩ fun _ => by rw [evals]; rfl
        have hk := hk i (by omega); dsimp only at hk ⊢; rw [hk]; exact hm i (by omega)
      | _ => cases hr
termination_by (n, sizeOf ys)
theorem block_agrees (n : Nat) (x y : B) (h : agreesB x y = true) {ρ r} (hr : block n M ρ x = some r) : Gives (block · M ρ y) r := by
  match n, x, y with
  | 0, _, _ => simp [block] at hr
  | n + 1, .mk ss e, .mk ts f =>
    simp only [agreesB, Bool.and_eq_true] at h
    rw [block] at hr
    exact (Gives.map hr (stmts_agree n ss ts e f h.1 h.2)).succ fun _ => by rw [block]
termination_by (n, sizeOf y)
theorem stmts_agree (n : Nat) (xs ys : List St) (e f : Option RE) (h : agreesS xs ys = true) (h' : agreesO e f = true) {ρ r}
    (hr : stmts n M ρ xs e = some r) : Gives (stmts · M ρ ys f) r := by
  match n, xs, ys with
  | 0, _, _ => simp [stmts] at hr
  | n + 1, [], _ :: _ | n + 1, _ :: _, [] => exact absurd h (by rw [agreesS.eq_def]; simp)
  | n + 1, [], [] =>
    match e, f with
    | none, some _ | some _, none => simp [agreesO] at h'
    | none, none => rw [stmts] at hr; exact (Gives.const hr).succ fun _ => by rw [stmts]
    | some e, some f => simp only [agreesO] at h'; rw [stmts] at hr; exact (eval_agrees n e f h' hr).succ fun _ => by rw [stmts]
  | n + 1, x :: xs, .letS y u g :: ys =>
    simp only [agreesS, Bool.and_eq_true] at h
    obtain ⟨h, hs⟩ := h
    cases x <;> simp only [agrees1, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, ht⟩, h⟩ := h
    rename_i d
    cases g with
    | none =>
      cases d <;> simp [agreesO] at h
      rw [stmts] at hr
      exact (stmts_agree n xs ys e f hs h' hr).succ fun _ => by rw [stmts]
    | some g =>
      cases d <;> simp only [agreesO, Bool.false_eq_true] at h
      simp only [Option.isNone_some, Bool.false_or] at ht
      rw [stmts] at hr; simp only [ty_agrees ht] at hr
      exact (Gives.next hr (eval_agrees n _ g h) fun hr => Gives.bind hr .const (stmts_agree n xs ys e f hs h')).succ fun _ => by rw [stmts]
  | n + 1, x :: xs, .letElse q g c :: ys =>
    simp only [agreesS, Bool.and_eq_true] at h
    obtain ⟨h, hs⟩ := h
    cases x <;> simp only [agrees1, Bool.false_eq_true, Bool.and_eq_true] at h
    rename_i b
    rw [stmts] at hr; simp only [pat_agrees h.1.1] at hr
    refine (Gives.next hr (eval_agrees n _ g h.1.2) fun {v ρ} hr => Gives.bind hr .const fun {o} hr => ?_).succ fun _ => by rw [stmts]
    cases o with
    | some new => exact stmts_agree n xs ys e f hs h' hr
    | none =>
      dsimp only at hr ⊢
      cases hb : block n M ρ b with
      | none => rw [hb] at hr; cases hr
      | some r' =>
        rw [hb] at hr
        obtain ⟨k, hk⟩ := block_agrees n b c h.2 hb
        exact ⟨k, fun i hi => by have hk := hk i hi; dsimp only at hk ⊢; rw [hk]; exact hr⟩
  | n + 1, x :: xs, .assign y g :: ys =>
    simp only [agreesS, Bool.and_eq_true] at h
    obtain ⟨h, hs⟩ := h
    cases x <;> simp only [agrees1, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    rw [stmts] at hr
    refine (Gives.next hr (eval_agrees n _ g h) fun {v ρ} hr => ?_).succ fun _ => by rw [stmts]
    try dsimp only at hr ⊢
    split at hr
    · rename_i hx; simp only [hx, ite_true]; exact stmts_agree n xs ys e f hs h' hr
    · cases hr
  | n + 1, x :: xs, .run g :: ys =>
    simp only [agreesS, Bool.and_eq_true] at h
    obtain ⟨h, hs⟩ := h
    cases x <;> simp only [agrees1, Bool.false_eq_true] at h
    rw [stmts] at hr
    exact (Gives.next hr (eval_agrees n _ g h) (stmts_agree n xs ys e f hs h')).succ fun _ => by rw [stmts]
termination_by (n, sizeOf ys)
end

theorem loop_agrees {x y : B} (h : agreesB x y = true) {r} : ∀ (n : Nat) {ρ}, loop n M ρ x = some r → Gives (loop · M ρ y) r
  | 0, _, hr => by simp [loop] at hr
  | n + 1, ρ, hr => by
    rw [loop] at hr
    cases hb : block n M ρ x with
    | none => rw [hb] at hr; cases hr
    | some c =>
      rw [hb] at hr
      obtain ⟨k, hk⟩ := block_agrees n x y h hb
      have go : ∀ {ρ'}, (∀ m, loop (m + 1) M ρ y = match block m M ρ y with
          | some (.ret v) => some v | some (.val _ ρ) | some (.cont ρ) => loop m M ρ y | none => none) →
          c = .cont ρ' ∨ (∃ v, c = .val v ρ') → loop n M ρ' x = some r → Gives (loop · M ρ y) r := by
        intro ρ' e hc hr
        obtain ⟨m, hm⟩ := loop_agrees h n hr
        refine ⟨max k m + 1, fun i hi => ?_⟩
        obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have hk := hk i (by omega); have hm := hm i (by omega)
        dsimp only at hk hm ⊢
        rw [e, hk]; rcases hc with rfl | ⟨v, rfl⟩ <;> exact hm
      cases c with
      | ret v =>
        refine ⟨k + 1, fun i hi => ?_⟩
        obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have hk := hk i (by omega); dsimp only at hk ⊢
        rw [loop, hk]; exact hr
      | val v ρ' => exact go (fun m => by rw [loop]; cases block m M ρ y with | none => rfl | some c => cases c <;> rfl) (.inr ⟨v, rfl⟩) hr
      | cont ρ' => exact go (fun m => by rw [loop]; cases block m M ρ y with | none => rfl | some c => cases c <;> rfl) (.inl rfl) hr

end Leanto.Backend.Rust.Model
