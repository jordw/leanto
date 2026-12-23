import Leanto.Backend.Dyn.Model
/-!
# More fuel changes nothing, and what each form gives

What the model gives with some fuel, it gives with more; and what a form of a tree gives, from what the expressions in it give.
-/
namespace Leanto.Backend.Dyn
open Check.Read

/-- `b` gives all that `a` does. -/
def Le {α} (a b : Option α) : Prop := ∀ v, a = some v → b = some v
theorem Le.refl {α} (a : Option α) : Le a a := fun _ h => h
theorem Le.none {α} {a : Option α} : Le Option.none a := nofun
theorem Le.bind {α β} {a b : Option α} {f g : α → Option β} (h : Le a b) (h' : ∀ v, Le (f v) (g v)) : Le (a.bind f) (b.bind g) := by
  intro r e; obtain ⟨v, h1, h2⟩ := Option.bind_eq_some_iff.1 e
  rw [h v h1]; exact h' v r h2
theorem Le.map {α β} {a b : Option α} {f : α → β} (h : Le a b) : Le (a.map f) (b.map f) := by
  intro r e; obtain ⟨v, h1, h2⟩ := Option.map_eq_some_iff.1 e
  rw [h v h1]; exact congrArg some h2
/-- What is done with how code ends. -/
theorem Le.ctl {β} {a b : Option Ctl} {f g : Option Ctl → Option β} (h : Le a b) (h0 : f Option.none = Option.none) (h' : ∀ r, Le (f (some r)) (g (some r))) : Le (f a) (g b) := by
  intro v e
  cases a with
  | none => rw [h0] at e; cases e
  | some r => rw [h r rfl]; exact h' r v e

variable [Dy] {M : Module}
/-- One more is enough for all that `n` was. -/
structure Up (M : Module) (n : Nat) : Prop where
  ev : ∀ σ x, Le (eval n M σ x) (eval (n + 1) M σ x)
  evs : ∀ σ xs, Le (evals n M σ xs) (evals (n + 1) M σ xs)
  mps : ∀ σ y q vs, Le (maps n M σ y q vs) (maps (n + 1) M σ y q vs)
  new : ∀ t vs, Le (make n M t vs) (make (n + 1) M t vs)
  sts : ∀ σ ss, Le (stmts n M σ ss) (stmts (n + 1) M σ ss)
  st : ∀ σ s, Le (stmt n M σ s) (stmt (n + 1) M σ s)
  lp : ∀ σ b, Le (loop n M σ b) (loop (n + 1) M σ b)
  cl : ∀ f vs, Le (call n M f vs) (call (n + 1) M f vs)
theorem up : ∀ n, Up M n
  | 0 => ⟨fun _ _ => by rw [eval]; exact .none, fun _ _ => by rw [evals]; exact .none, fun _ _ _ _ => by rw [maps]; exact .none, fun _ _ => by rw [make]; exact .none,
      fun _ _ => by rw [stmts]; exact .none, fun _ _ => by rw [stmt]; exact .none, fun _ _ => by rw [loop]; exact .none, fun _ _ => by rw [call]; exact .none⟩
  | n + 1 => by
    have ih := up n
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro σ x
      rw [eval.eq_def, eval.eq_def (n + 1 + 1)]; dsimp only
      split
      · exact .refl _
      · exact .refl _
      · exact .refl _
      · exact .refl _
      · exact (ih.ev _ _).bind fun _ => .refl _
      · refine (ih.ev _ _).bind fun v => ?_
        split
        · split; exact (ih.ev _ _).bind fun _ => .refl _; exact .refl _; exact .refl _
        · split
          · split; exact (ih.ev _ _).bind fun _ => .refl _; exact .refl _; exact .refl _
          · exact (ih.ev _ _).bind fun _ => .refl _
      · refine (ih.ev _ _).bind fun v => ?_
        split; exact ih.ev _ _; exact ih.ev _ _; exact .refl _
      · exact (ih.ev _ _).bind fun _ => .refl _
      · exact (ih.ev _ _).bind fun _ => (ih.ev _ _).bind fun _ => .refl _
      · exact (ih.ev _ _).bind fun _ => (ih.ev _ _).bind fun _ => (ih.ev _ _).bind fun _ => .refl _
      · exact (ih.evs _ _).map
      · exact (ih.evs _ _).map
      · exact (ih.ev _ _).map
      · exact (ih.ev _ _).map
      · exact (ih.ev _ _).bind fun _ => .refl _
      · exact (ih.evs _ _).bind fun _ => ih.new _ _
      · exact .refl _
      · refine (ih.ev _ _).bind fun v => (Le.refl _).bind fun ks => (ih.evs _ _).bind fun us => ?_
        split
        · refine (Le.refl _).bind fun c => ?_
          split
          · exact (Le.refl _).bind fun _ => ih.new _ _
          · exact .refl _
        · exact .refl _
      · exact (ih.ev _ _).bind fun _ => (ih.evs _ _).bind fun _ => .refl _
      · split
        · exact (ih.ev _ _).bind fun _ => (Le.refl _).bind fun _ => (ih.mps _ _ _ _).bind fun _ => .refl _
        · refine (ih.evs _ _).bind fun vs => ?_
          split
          · exact .refl _
          · exact .refl _
          · split
            · exact ih.cl _ _
            · split
              · exact ih.new _ _
              · exact .refl _
      · exact .refl _
    · intro σ xs
      rw [evals.eq_def, evals.eq_def (n + 1 + 1)]; dsimp only
      split
      · exact .refl _
      · refine (ih.ev _ _).bind fun v => ?_
        split; exact (ih.evs _ _).map; exact .refl _
      · exact (ih.ev _ _).bind fun _ => (ih.evs _ _).map
    · intro σ y q vs
      rw [maps.eq_def, maps.eq_def (n + 1 + 1)]; dsimp only
      split
      · exact .refl _
      · exact (ih.ev _ _).bind fun _ => (ih.mps _ _ _ _).map
    · intro t vs
      rw [make.eq_def, make.eq_def (n + 1 + 1)]; dsimp only
      refine (Le.refl _).bind fun c => ?_
      split
      · exact .refl _
      · exact (ih.evs _ _).bind fun us => Le.ctl (f := fun r => match r with | some (.next _) => some _ | _ => none)
          (g := fun r => match r with | some (.next _) => some _ | _ => none) (ih.sts _ _) rfl fun _ => .refl _
    · intro σ ss
      rw [stmts.eq_def, stmts.eq_def (n + 1 + 1)]; dsimp only
      split
      · exact .refl _
      · rename_i s ss
        refine Le.ctl (f := fun r => match r with | some (.next ρ) => stmts n M ρ ss | r => r)
          (g := fun r => match r with | some (.next ρ) => stmts (n + 1) M ρ ss | r => r) (ih.st _ _) rfl fun r => ?_
        cases r with
        | next => exact ih.sts _ _
        | ret => exact .refl _
        | cont => exact .refl _
    · intro σ s
      rw [stmt.eq_def, stmt.eq_def (n + 1 + 1)]; dsimp only
      split
      · exact (ih.ev _ _).map
      · exact (ih.ev _ _).map
      · exact .refl _
      · exact (ih.ev _ _).map
      · exact .refl _
      · exact ih.sts _ _
      · refine (ih.ev _ _).bind fun v => ?_
        split; exact ih.sts _ _; exact ih.sts _ _
      · refine (ih.ev _ _).bind fun v => ?_
        split; exact ih.sts _ _; exact ih.sts _ _; exact .refl _
      · exact (ih.ev _ _).bind fun _ => (Le.refl _).bind fun _ => ih.sts _ _
      · exact (ih.lp _ _).map
      · exact (ih.ev _ _).map
      · exact .refl _
    · intro σ b
      rw [loop.eq_def, loop.eq_def (n + 1 + 1)]; dsimp only
      refine Le.ctl (f := fun r => match r with | some (.ret v) => some v | some (.next ρ) | some (.cont ρ) => loop n M ρ b | none => none)
        (g := fun r => match r with | some (.ret v) => some v | some (.next ρ) | some (.cont ρ) => loop (n + 1) M ρ b | none => none) (ih.sts _ _) rfl fun r => ?_
      cases r with
      | ret => exact .refl _
      | next => exact ih.lp _ _
      | cont => exact ih.lp _ _
    · intro f vs
      rw [call.eq_def, call.eq_def (n + 1 + 1)]; dsimp only
      split
      · exact .refl _
      · split
        · exact .refl _
        · exact Le.ctl (f := fun r => match r with | some (.ret v) => some v | _ => none) (g := fun r => match r with | some (.ret v) => some v | _ => none)
            (ih.sts _ _) rfl fun _ => .refl _

omit [Dy] in
theorem more_fuel {α} {f : Nat → Option α} (h : ∀ n, Le (f n) (f (n + 1))) {n m} (hn : n ≤ m) : Le (f n) (f m) := by
  induction hn with
  | refl => exact .refl _
  | step _ ih => exact fun v e => h _ v (ih v e)

/-! ## With enough fuel -/

/-- `f` gives `r`, with enough fuel. -/
def Gives {α} (f : Nat → Option α) (r : α) : Prop := ∃ n, ∀ m, n ≤ m → f m = some r
omit [Dy] in
theorem Gives.succ {α} {f g : Nat → Option α} {r} (h : Gives f r) (e : ∀ n, g (n + 1) = f n) : Gives g r := by
  obtain ⟨n, h⟩ := h
  refine ⟨n + 1, fun m hm => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [e]; exact h m (by omega)
omit [Dy] in
theorem Gives.const {α} {a : Option α} {r} (h : a = some r) : Gives (fun _ => a) r := ⟨0, fun _ _ => h⟩
omit [Dy] in
theorem Gives.bind {α β} {f : Nat → Option α} {k : Nat → α → Option β} {v r} (h : Gives f v) (hk : Gives (k · v) r) :
    Gives (fun n => (f n).bind (k n)) r := by
  obtain ⟨n, h⟩ := h; obtain ⟨m, hk⟩ := hk
  exact ⟨max n m, fun i hi => by have h := h i (by omega); dsimp only; rw [h]; exact hk i (by omega)⟩
omit [Dy] in
theorem Gives.map {α β} {f : Nat → Option α} {k : α → β} {v} (h : Gives f v) : Gives (fun n => (f n).map k) (k v) :=
  h.imp fun _ h m hm => by have h := h m hm; dsimp only; rw [h]; rfl
omit [Dy] in
/-- What is done with how code ends. -/
theorem Gives.then {α β} {f : Nat → Option α} {k : Nat → Option α → Option β} {v r} (h : Gives f v) (hk : Gives (k · (some v)) r) :
    Gives (fun n => k n (f n)) r := by
  obtain ⟨n, h⟩ := h; obtain ⟨m, hk⟩ := hk
  exact ⟨max n m, fun i hi => by have h := h i (by omega); dsimp only; rw [h]; exact hk i (by omega)⟩
omit [Dy] in
/-- Once is enough. -/
theorem once_gives {α} {f : Nat → Option α} (h : ∀ n, Le (f n) (f (n + 1))) {n r} (e : f n = some r) : Gives f r :=
  ⟨n, fun _ hm => more_fuel h hm r e⟩

/-! ## Expressions -/

/-- `x` gives `v`. -/
def Evals (M : Module) (σ : Env) (x : X) (v : Val) : Prop := Gives (eval · M σ x) v
def EvalsL (M : Module) (σ : Env) (xs : List X) (vs : List Val) : Prop := Gives (evals · M σ xs) vs

section
variable {σ : Env}
theorem ev_eq {x y v} (e : x = y) (h : Evals M σ y v) : Evals M σ x v := e ▸ h
theorem evl_nil : EvalsL M σ [] [] := (Gives.const rfl).succ fun _ => by rw [evals]
theorem evl_cons {x xs v vs} (h : Evals M σ x v) (hd : ∀ e, x ≠ .dots e) (hs : EvalsL M σ xs vs) : EvalsL M σ (x :: xs) (v :: vs) :=
  (h.bind (k := fun n v => (evals n M σ xs).map (v :: ·)) (Gives.map hs)).succ fun _ => by rw [evals]; exact hd
theorem evl_dots {x xs us vs} (h : Evals M σ x (.tup us)) (hs : EvalsL M σ xs vs) : EvalsL M σ (.dots x :: xs) (us ++ vs) :=
  (h.bind (k := fun n v => match v with | .tup us => (evals n M σ xs).map (us ++ ·) | _ => none) (Gives.map hs)).succ fun _ => by rw [evals]; rfl
theorem ev_var {y v} (h : σ.lookup y = some v) (hv : held v = some v) : Evals M σ (.id y) v := (Gives.const hv).succ fun _ => by rw [eval, h]
theorem ev_name {y v} (h : σ.lookup y = none) (hv : Dy.global y = some v) : Evals M σ (.id y) v := (Gives.const hv).succ fun _ => by rw [eval, h]
theorem ev_int {k s v} (h : Dy.int k s = some v) : Evals M σ (.int k s) v := (Gives.const h).succ fun _ => by rw [eval]
theorem ev_str {s} : Evals M σ (.str s) (.str s) := (Gives.const rfl).succ fun _ => by rw [eval]
theorem ev_sym {s} : Evals M σ (.sym s) (.sym s) := (Gives.const rfl).succ fun _ => by rw [eval]
theorem ev_un {o x v w} (h : Evals M σ x v) (hv : Dy.unop o v = some w) : Evals M σ (.un o x) w :=
  (h.bind (k := fun _ => Dy.unop o) (.const hv)).succ fun _ => by rw [eval]
theorem ev_bin {o a b v w u} (ho : o ≠ "&&" ∧ o ≠ "||") (ha : Evals M σ a v) (hb : Evals M σ b w) (h : Dy.binop o v w = some u) : Evals M σ (.bin o a b) u :=
  (ha.bind (k := fun n v => (eval n M σ b).bind (Dy.binop o v)) (hb.bind (k := fun _ => Dy.binop o v) (.const h))).succ fun _ => by
    rw [eval]; simp only [ho.1, ho.2, ite_false]
theorem ev_and {a b t u} (ha : Evals M σ a (.bool t)) (hb : t = true → Evals M σ b (.bool u)) (hv : t = false → u = false) : Evals M σ (.bin "&&" a b) (.bool u) := by
  refine (ha.bind (k := fun n v => match v with | .bool true => (eval n M σ b).bind truth | .bool false => some v | _ => none) ?_).succ
    fun _ => by rw [eval]; simp only [ite_true]; rfl
  cases t with
  | true => exact (hb rfl).bind (k := fun _ => truth) (.const rfl)
  | false => rw [hv rfl]; exact .const rfl
theorem ev_or {a b t u} (ha : Evals M σ a (.bool t)) (hb : t = false → Evals M σ b (.bool u)) (hv : t = true → u = true) : Evals M σ (.bin "||" a b) (.bool u) := by
  refine (ha.bind (k := fun n v => match v with | .bool false => (eval n M σ b).bind truth | .bool true => some v | _ => none) ?_).succ
    fun _ => by rw [eval]; simp only [ite_true, show ("||" = "&&") = False by simp, ite_false]; rfl
  cases t with
  | false => exact (hb rfl).bind (k := fun _ => truth) (.const rfl)
  | true => rw [hv rfl]; exact .const rfl
theorem ev_cond {q a b t v} (hq : Evals M σ q (.bool t)) (h : Evals M σ (if t then a else b) v) : Evals M σ (.cond q a b) v := by
  refine (hq.bind (k := fun n v => match v with | .bool true => eval n M σ a | .bool false => eval n M σ b | _ => none) ?_).succ fun _ => by rw [eval]; rfl
  cases t; exact h; exact h
theorem ev_field {f x v w} (h : Evals M σ x v) (hv : Dy.field v f = some w) : Evals M σ (.mem x f) w :=
  (h.bind (k := fun _ v => Dy.field v f) (.const hv)).succ fun _ => by rw [eval]
theorem ev_index {x i v k w} (h : Evals M σ x v) (hi : Evals M σ i k) (hw : Dy.index v k = some w) : Evals M σ (.idx x i) w :=
  (h.bind (k := fun n v => (eval n M σ i).bind (Dy.index v)) (hi.bind (k := fun _ => Dy.index v) (.const hw))).succ fun _ => by rw [eval]
theorem ev_slice {x i j v a b w} (h : Evals M σ x v) (hi : Evals M σ i a) (hj : Evals M σ j b) (hw : Dy.slice v a b = some w) : Evals M σ (.slice x i j) w :=
  (h.bind (k := fun n v => (eval n M σ i).bind fun i => (eval n M σ j).bind (Dy.slice v i))
    (hi.bind (k := fun n i => (eval n M σ j).bind (Dy.slice v i)) (hj.bind (k := fun _ => Dy.slice v a) (.const hw)))).succ fun _ => by rw [eval]
theorem ev_tup {xs vs} (h : EvalsL M σ xs vs) : Evals M σ (.tup xs) (.tup vs) := (Gives.map (k := Val.tup) h).succ fun _ => by rw [eval]
theorem ev_arr {xs vs} (h : EvalsL M σ xs vs) : Evals M σ (.arr xs) (.tup vs) := (Gives.map (k := Val.tup) h).succ fun _ => by rw [eval]
theorem ev_null {x v} (h : Evals M σ x v) : Evals M σ (.isNull x) (.bool (isNil v)) :=
  (Gives.map (f := fun n => eval n M σ x) (k := fun v => Val.bool (isNil v)) h).succ fun _ => by rw [eval]
theorem ev_is {x ts v} (h : Evals M σ x v) : Evals M σ (.isA x ts none) (.bool (ts.any (isOf M v))) :=
  (Gives.map (k := fun v => Val.bool (ts.any (isOf M v))) h).succ fun _ => by rw [eval]
theorem ev_cast {x t v w} (h : Evals M σ x v) (hw : Dy.cast t v = some w) : Evals M σ (.cast t x) w :=
  (h.bind (k := fun _ => Dy.cast t) (.const hw)).succ fun _ => by rw [eval]
theorem ev_new {t xs vs v} (h : EvalsL M σ xs vs) (hv : Gives (make · M t vs) v) : Evals M σ (.new t xs) v :=
  (Gives.bind h (k := fun n => make n M t) hv).succ fun _ => by rw [eval]
theorem ev_cls {c} : Evals M σ (.cls c) (clsVal c) := (Gives.const rfl).succ fun _ => by rw [eval]
/-- What a method gives: one that calls the function that it is of, or one of the language's. -/
def callOn (M : Module) (v : Val) (m : String) (vs : List Val) : Option Val := match v with
  | .fn k => if Dy.applies m then M.host k vs else none
  | v => Dy.method v m vs
theorem ev_method {m x xs v vs w} (hm : m ≠ "with") (h : Evals M σ x v) (hs : EvalsL M σ xs vs) (hv : callOn M v m vs = some w) : Evals M σ (.call (.mem x m) xs) w :=
  (h.bind (k := fun n v => (evals n M σ xs).bind (callOn M v m)) (Gives.bind hs (k := fun _ => callOn M v m) (.const hv))).succ fun _ => by
    rw [eval]
    · rfl
    · intros; exact hm ‹_›
/-- `e.with(f: …)`, of an object of a class that has it. -/
theorem ev_copy {x t fs fs0 xs us vs c w} (h : Evals M σ x (.data t fs)) (hc : M.cls t = some c) (hw : c.copies = true) (hn : fs0 ≠ []) (hl : fs0.length = xs.length)
    (hf : ∀ f ∈ fs0, f ∈ c.params) (hs : EvalsL M σ xs us) (hr : renewed c.params fs (fs0.zip us) = some vs) (hv : Gives (make · M t vs) w) :
    Evals M σ (.call (.mem x "with") ((fs0.zip xs).map fun p => .kw p.1 p.2)) w := by
  have key : ∀ {l : List (String × X)}, kwargs (l.map fun p => .kw p.1 p.2) = some l := fun {l} => by
    induction l with
    | nil => rfl
    | cons p l ih => rw [List.map_cons, kwargs, ih]; rfl
  obtain ⟨f, fs0, rfl⟩ := List.exists_cons_of_ne_nil hn
  cases xs with
  | nil => cases hl
  | cons x1 xs =>
    have hk := key (l := (f :: fs0).zip (x1 :: xs))
    have e1 : ((f :: fs0).zip (x1 :: xs)).map (·.1) = f :: fs0 := List.map_fst_zip (by simp at hl; simp [hl])
    have e2 : ((f :: fs0).zip (x1 :: xs)).map (·.2) = x1 :: xs := List.map_snd_zip (by simp at hl; simp [hl])
    have ha : (c.copies && (f :: fs0).all c.params.contains) = true := by simpa [hw] using hf
    refine (h.bind (k := fun n v => (kwargs (((f :: fs0).zip (x1 :: xs)).map fun p => X.kw p.1 p.2)).bind fun ks => (evals n M σ (ks.map (·.2))).bind fun us => match v with
      | .data t fs => (M.cls t).bind fun c => if c.copies && (ks.map (·.1)).all c.params.contains then (renewed c.params fs ((ks.map (·.1)).zip us)).bind (make n M t) else none
      | _ => none) ?_).succ fun _ => by rw [List.zip_cons_cons, List.map_cons, eval]; rfl
    refine (Gives.const hk).bind (k := fun n ks => (evals n M σ (ks.map (·.2))).bind fun us => (M.cls t).bind fun c => if c.copies && (ks.map (·.1)).all c.params.contains then (renewed c.params fs ((ks.map (·.1)).zip us)).bind (make n M t) else none) ?_
    rw [e1, e2]
    refine Gives.bind hs (k := fun n us => (M.cls t).bind fun c => if c.copies && (f :: fs0).all c.params.contains then (renewed c.params fs ((f :: fs0).zip us)).bind (make n M t) else none) ?_
    simp only [hc, Option.bind_some, ha, ite_true, hr]; exact hv
/-- What calls the name `f` with values. -/
def callId (n : Nat) (M : Module) (σ : Env) (f : String) (vs : List Val) : Option Val := match σ.lookup f with
  | some (.fn k) => M.host k vs
  | some _ => none
  | none =>
    if (M.fns.find? (·.name == f)).isSome then call n M f vs
    else if (M.cls f).isSome then make n M f vs
    else Dy.fn (isOf M) f vs
theorem ev_call {f es vs v} (hd : withFn es = none) (h : EvalsL M σ es vs) (hv : Gives (callId · M σ f vs) v) : Evals M σ (.call (.id f) es) v :=
  (Gives.bind h (k := fun n => callId n M σ f) hv).succ fun _ => by rw [eval, hd]; rfl
omit [Dy] in
theorem once {α} {f : Nat → Option α} {a : Option α} {r} (h : a = some r) (e : ∀ n, f n = a) : Gives f r := ⟨0, fun n _ => (e n).trans h⟩
/-- A function of the language, or of its runtime library. -/
theorem ev_fn {f es vs v} (hd : withFn es = none) (h : EvalsL M σ es vs) (h1 : σ.lookup f = none) (h2 : M.fns.find? (·.name == f) = none) (h3 : M.cls f = none)
    (hv : Dy.fn (isOf M) f vs = some v) : Evals M σ (.call (.id f) es) v := ev_call hd h (once (a := Dy.fn (isOf M) f vs) hv fun n => by unfold callId; rw [h1]; dsimp only; rw [h2, h3]; rfl)
theorem maps_all {y q} {f : Val → Val} : ∀ {us : List Val}, (∀ u ∈ us, Evals M ((y, u) :: σ) q (f u)) → Gives (maps · M σ y q us) (us.map f)
  | [], _ => (Gives.const rfl).succ fun _ => by rw [maps]; rfl
  | u :: us, h => ((h u (.head _)).bind (k := fun n v => (maps n M σ y q us).map (v :: ·)) (Gives.map (maps_all fun u hu => h u (.tail _ hu)))).succ fun _ => by
    rw [maps]
/-- A function that is given another, written out. -/
theorem ev_with {f x y q es v us rs w} (h : Evals M σ x v) (hp : Dy.parts f v = some us) (hq : Gives (maps · M σ y q us) rs) (hw : Dy.whole f v rs = some w) :
    Evals M σ (.call (.id f) (x :: .obj "lambda" [(y, q)] :: es)) w :=
  (h.bind (k := fun n v => (Dy.parts f v).bind fun us => (maps n M σ y q us).bind (Dy.whole f v))
    ((Gives.const hp).bind (k := fun n us => (maps n M σ y q us).bind (Dy.whole f v)) (hq.bind (k := fun _ => Dy.whole f v) (.const hw)))).succ fun _ => by
      rw [eval]; rfl
end

/-! ## Statements -/

section
variable {σ σ₁ : Env} {s : S} {ss a b : List S} {r : Ctl}
theorem ss_nil : Gives (stmts · M σ []) (.next σ) := (Gives.const rfl).succ fun _ => by rw [stmts]
theorem ss_cons (h : Gives (stmt · M σ s) (.next σ₁)) (h' : Gives (stmts · M σ₁ ss) r) : Gives (stmts · M σ (s :: ss)) r :=
  (h.then (k := fun n r => match (r : Option Ctl) with | some (Ctl.next ρ) => stmts n M ρ ss | r => r) h').succ fun _ => by rw [stmts]; rfl
/-- Code that doesn't get to its end. -/
theorem ss_leave (h : Gives (stmt · M σ s) r) (hr : ∀ σ', r ≠ .next σ') : Gives (stmts · M σ (s :: ss)) r := by
  refine (h.then (k := fun n r => match (r : Option Ctl) with | some (Ctl.next ρ) => stmts n M ρ ss | r => r) (once (a := some r) rfl fun n => ?_)).succ fun _ => by rw [stmts]; rfl
  cases r with
  | next => exact absurd rfl (hr _)
  | ret => rfl
  | cont => rfl
theorem ss_append (h : Gives (stmts · M σ a) (.next σ₁)) (h' : Gives (stmts · M σ₁ b) r) : Gives (stmts · M σ (a ++ b)) r := by
  induction a generalizing σ with
  | nil =>
    obtain ⟨n, h⟩ := h; have h := h (n + 1) (by omega); dsimp only at h; rw [stmts] at h; cases h; exact h'
  | cons s a ih =>
    obtain ⟨n, h⟩ := h; have h := h (n + 1) (by omega); dsimp only at h; rw [stmts] at h
    split at h
    · rename_i σ₂ h2
      exact ss_cons (once_gives (fun n => (up n).st _ _) h2) (ih (once_gives (fun n => (up n).sts _ _) h))
    · rename_i h2; exact absurd h (h2 _)
theorem ss_append_leave (h : Gives (stmts · M σ a) r) (hr : ∀ σ', r ≠ .next σ') : Gives (stmts · M σ (a ++ b)) r := by
  induction a generalizing σ with
  | nil =>
    obtain ⟨n, h⟩ := h; have h := h (n + 1) (by omega); dsimp only at h; rw [stmts] at h; cases h; exact absurd rfl (hr _)
  | cons s a ih =>
    obtain ⟨n, h⟩ := h; have h := h (n + 1) (by omega); dsimp only at h; rw [stmts] at h
    split at h
    · rename_i σ₂ h2
      exact ss_cons (once_gives (fun n => (up n).st _ _) h2) (ih (once_gives (fun n => (up n).sts _ _) h))
    · exact ss_leave (once_gives (fun n => (up n).st _ _) h) hr
theorem st_decl {x ty e v} (h : Evals M σ e v) : Gives (stmt · M σ (.decl x ty (some e))) (.next ((x, v) :: σ)) :=
  (Gives.map (k := fun v => Ctl.next ((x, v) :: σ)) h).succ fun _ => by rw [stmt]
theorem st_none {x ty} : Gives (stmt · M σ (.decl x ty none)) (.next ((x, .unset) :: σ)) := (Gives.const rfl).succ fun _ => by rw [stmt]
theorem st_set {x e v} (h : Evals M σ e v) : Gives (stmt · M σ (.set x e)) (.next ((x, v) :: σ)) :=
  (Gives.map (k := fun v => Ctl.next ((x, v) :: σ)) h).succ fun _ => by rw [stmt]
theorem st_ret {e v} (h : Evals M σ e v) : Gives (stmt · M σ (.ret e)) (.ret v) := (Gives.map (k := Ctl.ret) h).succ fun _ => by rw [stmt]
theorem st_run {e v} (h : Evals M σ e v) : Gives (stmt · M σ (.run e)) (.next σ) := (Gives.map (k := fun _ => Ctl.next σ) h).succ fun _ => by rw [stmt]
theorem st_cont : Gives (stmt · M σ .cont) (.cont σ) := (Gives.const rfl).succ fun _ => by rw [stmt]
theorem st_block (h : Gives (stmts · M σ a) r) : Gives (stmt · M σ (.block a)) r := h.succ fun _ => by rw [stmt]
theorem st_if {q t} (hq : Evals M σ q (.bool t)) (hn : ∀ e ts y, q ≠ .isA e ts (some y)) (h : Gives (stmts · M σ (if t then a else b)) r) : Gives (stmt · M σ (.ifS q a b)) r := by
  refine (hq.bind (k := fun n v => match v with | .bool true => stmts n M σ a | .bool false => stmts n M σ b | _ => none) ?_).succ fun _ => by
    rw [stmt]
    · rfl
    · exact fun e ts y h => hn e ts y h
  cases t; exact h; exact h
theorem st_is {e ts y v} (h : Evals M σ e v) (h' : Gives (stmts · M (if ts.any (isOf M v) then (y, v) :: σ else σ) (if ts.any (isOf M v) then a else b)) r) :
    Gives (stmt · M σ (.ifS (.isA e ts (some y)) a b)) r := by
  refine (h.bind (k := fun n v => if ts.any (isOf M v) then stmts n M ((y, v) :: σ) a else stmts n M σ b) ?_).succ fun _ => by rw [stmt]
  split at h' <;> rename_i e <;> simp only [e, ite_true, Bool.false_eq_true, ite_false] <;> exact h'
theorem st_switch {e cs d v y} (h : Evals M σ e v) (hc : caseOf M v cs d = some (y, b)) (h' : Gives (stmts · M (named y v σ) b) r) : Gives (stmt · M σ (.switch e cs d)) r :=
  (h.bind (k := fun n v => (caseOf M v cs d).bind fun (y, b) => stmts n M (named y v σ) b)
    ((Gives.const hc).bind (k := fun n p => stmts n M (named p.1 v σ) p.2) h')).succ fun _ => by rw [stmt]
end

end Leanto.Backend.Dyn
