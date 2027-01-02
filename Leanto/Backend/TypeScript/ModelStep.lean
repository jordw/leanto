import Leanto.Backend.TypeScript.Model
/-!
# Stepping through the model

What a form gives, from what its parts give, without the fuel.
-/
namespace Leanto.Backend.TypeScript
open Correctness.Runtime
open Check.Code (X S Fun)

theorem Soon.and {p q : Nat → Prop} : Soon p → Soon q → Soon fun n => p n ∧ q n := fun ⟨n, h⟩ ⟨n', h'⟩ =>
  ⟨n + n', fun m => ⟨by have := h (m + n'); rwa [show m + n' + n = m + (n + n') by omega] at this,
    by have := h' (m + n); rwa [show m + n + n' = m + (n + n') by omega] at this⟩⟩
theorem Soon.mono {p q : Nat → Prop} (h : Soon p) (f : ∀ n, p n → q n) : Soon q := let ⟨n, h⟩ := h; ⟨n, fun m => f _ (h m)⟩
theorem Soon.succ {p : Nat → Prop} (h : Soon fun n => p (n + 1)) : Soon p := let ⟨n, h⟩ := h; ⟨n + 1, fun m => h m⟩
theorem Soon.all {p : Nat → Prop} (h : ∀ n, p n) : Soon p := ⟨0, fun _ => h _⟩

theorem gives_ok {α} {a : α} : (Res.ok a).Gives a := .inl rfl
theorem gives_eq {α} {r : Res α} {a : α} (h : r = .ok a) : r.Gives a := .inl h
theorem gives_bind {α β} {r : Res α} {f : α → Res β} {a b} (h : r.Gives a) (h' : (f a).Gives b) : (r.bind f).Gives b := by
  rcases h with rfl | rfl
  · exact h'
  · exact .inr rfl

section
variable {M : Module} {ρ : Env}

theorem ev_id {x v} (h : ρ.lookup x = some v) : Evals M ρ (.id x) v := .succ (.all fun _ => by simp only [eval, h, Res.of]; exact gives_ok)
theorem ev_big {k} : Evals M ρ (.int k "n") (.big k) := .succ (.all fun _ => by simp only [eval]; exact gives_ok)
theorem ev_num {k : Nat} (h : safe k = true) : Evals M ρ (.int k) (.num k) :=
  .succ (.all fun _ => by simp only [eval, number, h, String.reduceEq, ite_true, ite_false]; exact gives_ok)
theorem ev_chr {k : Nat} (h : safe k = true) : Evals M ρ (.chr k) (.num k) :=
  .succ (.all fun _ => by simp only [eval, number, h, ite_true]; exact gives_ok)
theorem ev_str {s : String} : Evals M ρ (.str s) (.str (TSString.enc s.toList)) := .succ (.all fun _ => by simp only [eval]; exact gives_ok)
theorem ev_bool {b} : Evals M ρ (X.bool b) (.bool b) := .succ (.all fun _ => by cases b <;> exact gives_ok)
theorem ev_true : Evals M ρ (.sym "true") (.bool true) := ev_bool (b := true)
theorem ev_false : Evals M ρ (.sym "false") (.bool false) := ev_bool (b := false)
theorem ev_null : Evals M ρ (.sym "null") .null := .succ (.all fun _ => gives_ok)
theorem ev_un {o e v r} (h : Evals M ρ e v) (hr : unop o v = .ok r) : Evals M ρ (.un o e) r :=
  .succ (h.mono fun _ h => by simp only [eval]; exact gives_bind h (gives_eq hr))
theorem ev_neg {e i} (h : Evals M ρ e (.big i)) : Evals M ρ (.un "-" e) (.big (-i)) := ev_un h rfl
theorem ev_not {e b} (h : Evals M ρ e (.bool b)) : Evals M ρ (.un "!" e) (.bool !b) := ev_un h rfl
theorem ev_typeof {e v} (h : Evals M ρ e v) : Evals M ρ (.un "typeof" e) (.str (v.type.toList.map (·.toNat))) := ev_un h rfl
theorem ev_cast {e t v} (h : Evals M ρ e v) : Evals M ρ (.cast t e) v := .succ (h.mono fun _ h => by simp only [eval]; exact h)
theorem ev_op {o a b v w r} (h : Evals M ρ a v) (h' : Evals M ρ b w) (hr : binop o v w = .ok r) (ho : o ≠ "&&") (ho' : o ≠ "||") :
    Evals M ρ (.bin o a b) r :=
  .succ ((h.and h').mono fun _ ⟨h, h'⟩ => by
    simp only [eval]; exact gives_bind h (by rw [ite_eq_right ho, ite_eq_right ho']; exact gives_bind h' (gives_eq hr)))
theorem ev_andF {a b} (h : Evals M ρ a (.bool false)) : Evals M ρ (.bin "&&" a b) (.bool false) :=
  .succ (h.mono fun _ h => by simp only [eval]; exact gives_bind h gives_ok)
theorem ev_andT {a b v} (h : Evals M ρ a (.bool true)) (h' : Evals M ρ b v) : Evals M ρ (.bin "&&" a b) v :=
  .succ ((h.and h').mono fun _ ⟨h, h'⟩ => by simp only [eval]; exact gives_bind h h')
theorem ev_orT {a b} (h : Evals M ρ a (.bool true)) : Evals M ρ (.bin "||" a b) (.bool true) :=
  .succ (h.mono fun _ h => by simp only [eval]; exact gives_bind h gives_ok)
theorem ev_orF {a b v} (h : Evals M ρ a (.bool false)) (h' : Evals M ρ b v) : Evals M ρ (.bin "||" a b) v :=
  .succ ((h.and h').mono fun _ ⟨h, h'⟩ => by simp only [eval]; exact gives_bind h h')
theorem ev_cond {c a b t v} (h : Evals M ρ c (.bool t)) (h' : Evals M ρ (if t then a else b) v) : Evals M ρ (.cond c a b) v :=
  .succ ((h.and h').mono fun _ ⟨h, h'⟩ => by simp only [eval]; exact gives_bind h h')
theorem ev_condT {c a b v} (h : Evals M ρ c (.bool true)) (h' : Evals M ρ a v) : Evals M ρ (.cond c a b) v := ev_cond h h'
theorem ev_condF {c a b v} (h : Evals M ρ c (.bool false)) (h' : Evals M ρ b v) : Evals M ρ (.cond c a b) v := ev_cond h h'
theorem ev_obj {c fs r} (h : EvalsF M ρ [] fs r) : Evals M ρ (.obj c fs) (.obj r) :=
  .succ (h.mono fun _ h => by simp only [eval]; exact gives_bind h gives_ok)
theorem ev_arr {es vs} (h : EvalsAll M ρ es vs) : Evals M ρ (.arr es) (.arr vs) :=
  .succ (h.mono fun _ h => by simp only [eval]; exact gives_bind h gives_ok)
theorem ev_mem {e f v w} (h : Evals M ρ e v) (h' : (member v f).Gives w) : Evals M ρ (.mem e f) w :=
  .succ (h.mono fun _ h => by simp only [eval]; exact gives_bind h h')
theorem ev_idx {e i v j w} (h : Evals M ρ e v) (hi : Evals M ρ i j) (h' : (element v j).Gives w) : Evals M ρ (.idx e i) w :=
  .succ ((h.and hi).mono fun _ ⟨h, hi⟩ => by simp only [eval]; exact gives_bind h (gives_bind hi h'))

theorem evs_nil : EvalsAll M ρ [] [] := .succ (.all fun _ => by simp only [evals]; exact gives_ok)
def X.isDots : X → Bool | .dots _ => true | _ => false
theorem evs_cons {e es v vs} (h : Evals M ρ e v) (h' : EvalsAll M ρ es vs) : EvalsAll M ρ (e :: es) (v :: vs) :=
  .succ ((h.and h').mono fun n ⟨h, h'⟩ => by
    cases e
    case dots => cases n <;> simp only [eval] at h <;> rcases h with h | h <;> cases h
    all_goals simp only [evals]; exact gives_bind h (gives_bind h' gives_ok))
theorem evs_dots {e es xs vs} (h : Evals M ρ e (.arr xs)) (h' : EvalsAll M ρ es vs) : EvalsAll M ρ (.dots e :: es) (xs ++ vs) :=
  .succ ((h.and h').mono fun _ ⟨h, h'⟩ => by simp only [evals]; exact gives_bind h (gives_bind gives_ok (gives_bind h' gives_ok)))

theorem evf_nil {acc} : EvalsF M ρ acc [] acc := .succ (.all fun _ => by simp only [evalF]; exact gives_ok)
theorem evf_field {acc f e fs v r} (h : Evals M ρ e v) (h' : EvalsF M ρ (put acc f v) fs r) : EvalsF M ρ acc ((f, e) :: fs) r :=
  .succ ((h.and h').mono fun n ⟨h, h'⟩ => by
    cases e
    case dots => cases n <;> simp only [eval] at h <;> rcases h with h | h <;> cases h
    all_goals simp only [evalF]; exact gives_bind h h')
theorem evf_spread {acc f e fs new r} (h : Evals M ρ e (.obj new)) (h' : EvalsF M ρ (puts acc new) fs r) : EvalsF M ρ acc ((f, .dots e) :: fs) r :=
  .succ ((h.and h').mono fun _ ⟨h, h'⟩ => by simp only [evalF]; exact gives_bind h h')

/-! ## Calls -/

theorem ev_rt {f g es vs w} (hc : callee M ρ f = .rt g) (h : EvalsAll M ρ es vs) (h' : Calls { M with own := M.rt, rt := [], files := [] } g vs w) :
    Evals M ρ (.call f es) w := by
  have hf : (find M.rt g).isSome = true := by
    obtain ⟨n, h'⟩ := h'
    have := h' 1
    rw [Nat.add_comm] at this
    cases hf : find M.rt g with
    | some _ => rfl
    | none => simp only [call, hf] at this; rcases this with h | h <;> cases h
  exact .succ ((h.and h').mono fun _ ⟨h, h'⟩ => by simp only [eval, hc, hf, ite_true]; exact gives_bind h h')
theorem ev_made {f es v vs} (hc : callee M ρ f = .rt "made") (hf : find M.rt "made" = none) (h : EvalsAll M ρ es (v :: vs)) : Evals M ρ (.call f es) v :=
  .succ (h.mono fun _ h => by
    simp only [eval, hc, hf, Option.isSome_none, Bool.false_eq_true, ite_false, ite_true]; exact gives_bind h gives_ok)
theorem ev_asked {f k e g u v} (hc : callee M ρ f = .rt "asked") (hf : find M.rt "asked" = none) (hg : ρ.lookup g = none) (hk : Evals M ρ k u) (h : Evals M ρ e v)
    (h' : Calls M g [v] (.bool true)) : Evals M ρ (.call f [k, e, .id g]) (.bool true) :=
  .succ (((hk.and h).and h').mono fun _ ⟨⟨hk, h⟩, h'⟩ => by
    simp only [eval, hc, hf, hg, asksOf, Option.isSome_none, Bool.false_eq_true, ite_false, ite_true, show ("asked" = "made") = False by decide]
    exact gives_bind hk (gives_bind h (gives_bind h' gives_ok)))
theorem ev_own {f g es vs w} (hc : callee M ρ f = .own g) (h : EvalsAll M ρ es vs) (h' : Calls M g vs w) : Evals M ρ (.call f es) w :=
  .succ ((h.and h').mono fun _ ⟨h, h'⟩ => by simp only [eval, hc]; exact gives_bind h h')
theorem ev_other {f F g es vs w} (hc : callee M ρ f = .other F g) (h : EvalsAll M ρ es vs) (he : F.exports.contains g = true)
    (h' : Calls { M with own := F.own, files := F.files } g vs w) : Evals M ρ (.call f es) w :=
  .succ ((h.and h').mono fun _ ⟨h, h'⟩ => by simp only [eval, hc, he, ite_true]; exact gives_bind h h')
theorem ev_global {f g es vs w} (hc : callee M ρ f = .global g) (h : EvalsAll M ρ es vs) (h' : (global g vs).Gives w) : Evals M ρ (.call f es) w :=
  .succ (h.mono fun _ h => by simp only [eval, hc]; exact gives_bind h h')
theorem ev_static {f m g es vs w} (hc : callee M ρ f = .static m g) (h : EvalsAll M ρ es vs) (h' : (static m g vs).Gives w) :
    Evals M ρ (.call f es) w :=
  .succ (h.mono fun _ h => by simp only [eval, hc]; exact gives_bind h h')
theorem ev_method {f e g es v vs w} (hc : callee M ρ f = .method e g) (he : Evals M ρ e v) (h : EvalsAll M ρ es vs) (h' : (method v g vs).Gives w) :
    Evals M ρ (.call f es) w :=
  .succ ((he.and h).mono fun _ ⟨he, h⟩ => by simp only [eval, hc]; exact gives_bind he (gives_bind h h'))
theorem ev_host {f k es vs w} (hc : callee M ρ f = .host k) (h : EvalsAll M ρ es vs) (h' : M.host k vs = some w) : Evals M ρ (.call f es) w :=
  .succ (h.mono fun _ h => by simp only [eval, hc]; exact gives_bind h (by rw [h']; exact gives_ok))

theorem calls {f g vs w} (hf : find M.own f = some g) (hl : g.args.length = vs.length) (ho : Fun.ok M g = true)
    (h : Runs M (g.args.zip vs) g.body (.ret w)) : Calls M f vs w :=
  .succ (h.mono fun _ h => by simp only [call, hf, hl, ho, and_self, ite_true]; exact gives_bind h gives_ok)

/-! ## Statements -/

theorem runs_nil : Runs M ρ [] (.next ρ) := .succ (.all fun _ => by simp only [run]; exact gives_ok)
theorem runs_ret {e w ss} (h : Evals M ρ e w) : Runs M ρ (.ret e :: ss) (.ret w) :=
  .succ (h.mono fun _ h => by simp only [run]; exact gives_bind h gives_ok)
theorem runs_cont {ss} : Runs M ρ (.cont :: ss) (.cont ρ) := .succ (.all fun _ => by simp only [run]; exact gives_ok)
theorem runs_brk {ss} : Runs M ρ (.brk :: ss) (.brk ρ) := .succ (.all fun _ => by simp only [run]; exact gives_ok)
theorem runs_let {x t e w ss r} (h : Evals M ρ e w) (h' : Runs M ((x, w) :: ρ) ss r) : Runs M ρ (.decl x t (some e) :: ss) r :=
  .succ ((h.and h').mono fun _ ⟨h, h'⟩ => by simp only [run]; exact gives_bind h h')
theorem runs_decl {x t ss r} (h : Runs M ((x, .undef) :: ρ) ss r) : Runs M ρ (.decl x t none :: ss) r :=
  .succ (h.mono fun _ h => by simp only [run]; exact h)
theorem runs_set {x e w ss r} (h : Evals M ρ e w) (h' : Runs M (ρ.set x w) ss r) : Runs M ρ (.set x e :: ss) r :=
  .succ ((h.and h').mono fun _ ⟨h, h'⟩ => by simp only [run]; exact gives_bind h h')
theorem runs_push {x e xs w ss r} (hx : ρ.lookup x = some (.arr xs)) (h : Evals M ρ e w) (h' : Runs M (ρ.set x (.arr (xs ++ [w]))) ss r) :
    Runs M ρ (pushS x e :: ss) r :=
  .succ ((h.and h').mono fun _ ⟨h, h'⟩ => by
    simp only [run, pushS, pushed, ite_true, hx, Res.of]; exact gives_bind gives_ok (gives_bind gives_ok (gives_bind h h')))
theorem runs_setAt {x i e xs} {j : Nat} {w ss r} (hx : ρ.lookup x = some (.arr xs)) (hi : Evals M ρ i (.num j)) (hj : j < xs.length)
    (h : Evals M ρ e w) (h' : Runs M (ρ.set x (.arr (xs.set j w))) ss r) : Runs M ρ (.setAt x i e :: ss) r :=
  .succ (((h.and hi).and h').mono fun _ ⟨⟨h, hi⟩, h'⟩ => by
    simp only [run, hx, Res.of]
    refine gives_bind gives_ok (gives_bind gives_ok (gives_bind hi (gives_bind h (gives_bind (a := xs[j]) ?_ h'))))
    simp only [element, Int.toNat_natCast, List.getElem?_eq_getElem hj, Int.natCast_nonneg, ite_true]
    split; exact gives_ok; exact .inr rfl)

/-- What comes after something that ended as `r` ends as `r'`. -/
inductive After (M : Module) (ss : List S) : End → End → Prop where
  | next {σ r} : Runs M σ ss r → After M ss (.next σ) r
  | ret {w} : After M ss (.ret w) (.ret w)
  | cont {σ} : After M ss (.cont σ) (.cont σ)
  | brk {σ} : After M ss (.brk σ) (.brk σ)
theorem After.soon {ss r r'} (h : After M ss r r') : Soon fun n => (andThen n M r ss).Gives r' := by
  cases h with
  | next h => exact .succ (h.mono fun _ h => by simp only [andThen]; exact h)
  | ret | cont | brk => exact .succ (.all fun _ => by simp only [andThen]; exact gives_ok)

theorem runs_block {b ss r r'} (h : Runs M ρ b r) (h' : After M ss (r.pop ρ) r') : Runs M ρ (.block b :: ss) r' :=
  .succ ((h.and h'.soon).mono fun _ ⟨h, h'⟩ => by simp only [run]; exact gives_bind h h')
theorem runs_if {c t a b ss r r'} (hc : Evals M ρ c (.bool t)) (h : Runs M ρ (if t then a else b) r) (h' : After M ss (r.pop ρ) r') :
    Runs M ρ (.ifS c a b :: ss) r' :=
  .succ (((hc.and h).and h'.soon).mono fun _ ⟨⟨hc, h⟩, h'⟩ => by simp only [run]; exact gives_bind hc (gives_bind gives_ok (gives_bind h h')))
theorem runs_ifT {c a b ss w} (hc : Evals M ρ c (.bool true)) (h : Runs M ρ a (.ret w)) : Runs M ρ (.ifS c a b :: ss) (.ret w) :=
  runs_if hc h .ret
theorem pop_self : ρ.pop ρ = ρ := by simp [Env.pop]
/-- An `if` without an `else`, whose test fails. -/
theorem runs_ifF {c a ss r} (hc : Evals M ρ c (.bool false)) (h : Runs M ρ ss r) : Runs M ρ (.ifS c a [] :: ss) r :=
  runs_if hc runs_nil (.next (by rw [pop_self]; exact h))

/-- What comes after a `switch` whose statements ended as `r`; `last`: they were the default's. -/
inductive AfterCase (M : Module) (last : Bool) (ss : List S) : End → End → Prop where
  | next {σ r} : last = true → Runs M σ ss r → AfterCase M last ss (.next σ) r
  | brk {σ r} : Runs M σ ss r → AfterCase M last ss (.brk σ) r
  | ret {w} : AfterCase M last ss (.ret w) (.ret w)
  | cont {σ} : AfterCase M last ss (.cont σ) (.cont σ)
theorem runs_switch {k u cs d b last ss r r'} (hk : Evals M ρ k (.str u)) (hp : pickCase u cs d = (b, last)) (h : Runs M ρ b r)
    (h' : AfterCase M last ss (r.pop ρ) r') : Runs M ρ (.switch k cs (some d) :: ss) r' := by
  have key {q : Prop} (g : ∀ n, (eval n M ρ k).Gives (.str u) → (run n M ρ b).Gives r → q → (run (n + 1) M ρ (.switch k cs (some d) :: ss)).Gives r')
      (hq : q) : Runs M ρ (.switch k cs (some d) :: ss) r' := .succ ((hk.and h).mono fun n ⟨a, b⟩ => g n a b hq)
  generalize hr : r.pop ρ = r1 at h'
  cases h' with
  | next hl hs => exact .succ (((hk.and h).and hs).mono fun _ ⟨⟨a, b⟩, c⟩ => by
      simp only [run]; refine gives_bind a (gives_bind gives_ok ?_); rw [hp]; exact gives_bind b (by rw [hr]; simp only [hl, ite_true]; exact c))
  | brk hs => exact .succ (((hk.and h).and hs).mono fun _ ⟨⟨a, b⟩, c⟩ => by
      simp only [run]; refine gives_bind a (gives_bind gives_ok ?_); rw [hp]; exact gives_bind b (by rw [hr]; exact c))
  | ret | cont => exact key (fun _ a b _ => by
      simp only [run]; refine gives_bind a (gives_bind gives_ok ?_); rw [hp]; exact gives_bind b (by rw [hr]; exact gives_ok)) trivial

/-- What comes after a turn of the loop `s` that ended as `r`. -/
inductive Again (M : Module) (s : S) (ss : List S) : End → End → Prop where
  | next {σ r} : Runs M σ (s :: ss) r → Again M s ss (.next σ) r
  | cont {σ r} : Runs M σ (s :: ss) r → Again M s ss (.cont σ) r
  | brk {σ r} : Runs M σ ss r → Again M s ss (.brk σ) r
  | ret {w} : Again M s ss (.ret w) (.ret w)
theorem Again.soon {s ss r r'} (h : Again M s ss r r') : Soon fun n => (again n M r s ss).Gives r' := by
  cases h with
  | next h | cont h | brk h => exact .succ (h.mono fun _ h => by simp only [again]; exact h)
  | ret => exact .succ (.all fun _ => by simp only [again]; exact gives_ok)
theorem runs_loop {b ss r r'} (h : Runs M ρ b r) (h' : Again M (.loop b) ss (r.pop ρ) r') : Runs M ρ (.loop b :: ss) r' :=
  .succ ((h.and h'.soon).mono fun _ ⟨h, h'⟩ => by simp only [run]; exact gives_bind h h')
theorem runs_while {c b ss r r'} (hc : Evals M ρ c (.bool true)) (h : Runs M ρ b r) (h' : Again M (.whileS c b) ss (r.pop ρ) r') :
    Runs M ρ (.whileS c b :: ss) r' :=
  .succ (((hc.and h).and h'.soon).mono fun _ ⟨⟨hc, h⟩, h'⟩ => by simp only [run]; exact gives_bind hc (gives_bind gives_ok (gives_bind h h')))
theorem runs_done {c b ss r} (hc : Evals M ρ c (.bool false)) (h : Runs M ρ ss r) : Runs M ρ (.whileS c b :: ss) r :=
  .succ ((hc.and h).mono fun _ ⟨hc, h⟩ => by simp only [run]; exact gives_bind hc (gives_bind gives_ok h))
/-! ## Too long

What can give two things reads something too long, and so does everything that it is a part of. -/

theorem long_of {α} {r : Res α} {a b : α} (hn : a ≠ b) (h : r.Gives a) (h' : r.Gives b) : r = .long := by
  rcases h with rfl | h
  · rcases h' with h' | h'
    · cases h'; exact absurd rfl hn
    · exact h'
  · exact h
theorem null_ne : Val.null ≠ Val.undef := by intro h; cases h
theorem runs_let_long {x t e ss r} (h : ∀ v, Evals M ρ e v) : Runs M ρ (.decl x t (some e) :: ss) r :=
  .succ (((h .null).and (h .undef)).mono fun _ ⟨a, b⟩ => by simp only [run, long_of null_ne a b]; exact .inr rfl)
theorem runs_while_long {c b ss r} (h : ∀ v, Evals M ρ c v) : Runs M ρ (.whileS c b :: ss) r :=
  .succ (((h .null).and (h .undef)).mono fun _ ⟨x, y⟩ => by simp only [run, long_of null_ne x y]; exact .inr rfl)
theorem ev_op_long {o a b v w} (ho : o ≠ "&&") (ho' : o ≠ "||") (h : Evals M ρ a v) (h' : ∀ w, Evals M ρ b w) : Evals M ρ (.bin o a b) w :=
  .succ ((h.and ((h' .null).and (h' .undef))).mono fun _ ⟨h, x, y⟩ => by
    simp only [eval, long_of null_ne x y]; rcases h with h | h <;> rw [h]
    · simp only [Res.bind, ite_eq_right ho, ite_eq_right ho']; exact .inr rfl
    · exact .inr rfl)
theorem runs_setAt_long {x i e xs j w ss r} (hx : ρ.lookup x = some (.arr xs)) (hi : Evals M ρ i j) (h : Evals M ρ e w)
    (hj : element (.arr xs) j = .long) : Runs M ρ (.setAt x i e :: ss) r :=
  .succ ((h.and hi).mono fun _ ⟨h, hi⟩ => by
    simp only [run, hx, Res.of]
    refine gives_bind gives_ok (gives_bind gives_ok (gives_bind hi (gives_bind h ?_)))
    rw [hj]; exact .inr rfl)
theorem ev_and_long {a b v} (h : ∀ w, Evals M ρ a w) : Evals M ρ (.bin "&&" a b) v :=
  .succ (((h .null).and (h .undef)).mono fun _ ⟨x, y⟩ => by simp only [eval, long_of null_ne x y]; exact .inr rfl)
end

end Leanto.Backend.TypeScript
