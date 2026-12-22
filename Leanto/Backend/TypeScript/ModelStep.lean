import Leanto.Backend.TypeScript.Model
/-! # One step of a run at a time: what each form gives, from what its parts give -/
namespace Leanto.Backend.TypeScript
set_option linter.unusedSimpArgs false
variable {M : Module} {ρ : Env}

/-- A fact that holds from some fuel on, at one larger. -/
theorem from_ {p : Nat → Prop} {a : Nat} (h : ∀ m, p (m + a)) {b : Nat} (hb : a ≤ b) (m : Nat) : p (m + b) := by
  have := h (m + (b - a)); rwa [Nat.add_assoc, Nat.sub_add_cancel hb] at this

theorem ev_id {x w} (h : ρ.lookup x = some w) : Evals M ρ (.id x) w := ⟨1, fun m => by simp only [eval, h]⟩
theorem ev_big {k : Nat} : Evals M ρ (.big k) (.big k) := ⟨1, fun m => by simp only [eval]⟩
theorem ev_num {k : Nat} {c} (h : safe k = true) : Evals M ρ (.num k c) (.num k) := ⟨1, fun m => by simp only [eval, number, h, ite_true]⟩
theorem ev_bool {b} : Evals M ρ (.bool b) (.bool b) := ⟨1, fun m => by simp only [eval]⟩
theorem ev_null : Evals M ρ .null .null := ⟨1, fun m => by simp only [eval]⟩
theorem ev_neg {e i} : Evals M ρ e (.big i) → Evals M ρ (.neg e) (.big (-i)) := fun ⟨n, h⟩ =>
  ⟨n + 1, fun m => by simp only [Nat.add_eq, eval, h m]⟩
theorem ev_not {e b} : Evals M ρ e (.bool b) → Evals M ρ (.not e) (.bool !b) := fun ⟨n, h⟩ =>
  ⟨n + 1, fun m => by simp only [Nat.add_eq, eval, h m]⟩
theorem ev_as {e t w} : Evals M ρ e w → Evals M ρ (.as e t) w := fun ⟨n, h⟩ =>
  ⟨n + 1, fun m => by simp only [Nat.add_eq, eval, h m]⟩
theorem ev_bin {o a b v w r} (ho : o ≠ "&&") (ho' : o ≠ "||") (hr : binop o v w = some r) :
    Evals M ρ a v → Evals M ρ b w → Evals M ρ (.bin o a b) r := fun ⟨n, h⟩ ⟨n', h'⟩ =>
  ⟨max n n' + 1, fun m => by
    simp only [Nat.add_eq, eval, ho, ho', ite_false, from_ (p := fun k => eval k M ρ a = some v) h (Nat.le_max_left n n') m,
      from_ (p := fun k => eval k M ρ b = some w) h' (Nat.le_max_right n n') m, hr]⟩
/-- The same, the operands first. -/
theorem ev_op {o a b v w r} (h : Evals M ρ a v) (h' : Evals M ρ b w) (hr : binop o v w = some r) (ho : o ≠ "&&") (ho' : o ≠ "||") :
    Evals M ρ (.bin o a b) r := ev_bin ho ho' hr h h'
theorem ev_andF {a b} : Evals M ρ a (.bool false) → Evals M ρ (.bin "&&" a b) (.bool false) := fun ⟨n, h⟩ =>
  ⟨n + 1, fun m => by simp only [Nat.add_eq, eval, h m, ite_true]⟩
theorem ev_andT {a b w} : Evals M ρ a (.bool true) → Evals M ρ b w → Evals M ρ (.bin "&&" a b) w := fun ⟨n, h⟩ ⟨n', h'⟩ =>
  ⟨max n n' + 1, fun m => by
    simp only [Nat.add_eq, eval, ite_true, from_ (p := fun k => eval k M ρ a = _) h (Nat.le_max_left n n') m,
      from_ (p := fun k => eval k M ρ b = some w) h' (Nat.le_max_right n n') m]⟩
theorem ev_orT {a b} : Evals M ρ a (.bool true) → Evals M ρ (.bin "||" a b) (.bool true) := fun ⟨n, h⟩ =>
  ⟨n + 1, fun m => by
    have : ("||" : String) ≠ "&&" := by decide
    simp only [Nat.add_eq, eval, h m, this, ite_true, ite_false]⟩
theorem ev_orF {a b w} : Evals M ρ a (.bool false) → Evals M ρ b w → Evals M ρ (.bin "||" a b) w := fun ⟨n, h⟩ ⟨n', h'⟩ =>
  ⟨max n n' + 1, fun m => by
    have : ("||" : String) ≠ "&&" := by decide
    simp only [Nat.add_eq, eval, this, ite_true, ite_false, from_ (p := fun k => eval k M ρ a = _) h (Nat.le_max_left n n') m,
      from_ (p := fun k => eval k M ρ b = some w) h' (Nat.le_max_right n n') m]⟩
theorem ev_cond {c a b t w} : Evals M ρ c (.bool t) → Evals M ρ (if t then a else b) w → Evals M ρ (.cond c a b) w := fun ⟨n, h⟩ ⟨n', h'⟩ =>
  ⟨max n n' + 1, fun m => by
    simp only [Nat.add_eq, eval, from_ (p := fun k => eval k M ρ c = _) h (Nat.le_max_left n n') m,
      from_ (p := fun k => eval k M ρ (if t then a else b) = some w) h' (Nat.le_max_right n n') m]⟩

theorem evs_nil : EvalsAll M ρ [] [] := ⟨1, fun m => by simp only [evals]⟩
theorem evs_cons {e es w ws} : Evals M ρ e w → EvalsAll M ρ es ws → EvalsAll M ρ (e :: es) (w :: ws) := fun ⟨n, h⟩ ⟨n', h'⟩ =>
  ⟨max n n' + 1, fun m => by
    simp only [Nat.add_eq, evals, from_ (p := fun k => eval k M ρ e = _) h (Nat.le_max_left n n') m,
      from_ (p := fun k => evals k M ρ es = some ws) h' (Nat.le_max_right n n') m]⟩

/-- A call of a function of the module's own. -/
theorem ev_own {f es ws w} (hf : ρ.lookup f = none) : EvalsAll M ρ es ws → Calls M f ws w → Evals M ρ (.call (.id f) es) w := fun ⟨n, h⟩ ⟨n', h'⟩ =>
  ⟨max n n' + 1, fun m => by
    simp only [Nat.add_eq, eval, hf, Option.isSome_none, Bool.false_eq_true, ite_false,
      from_ (p := fun k => evals k M ρ es = _) h (Nat.le_max_left n n') m,
      from_ (p := fun k => call k M f ws = some w) h' (Nat.le_max_right n n') m]⟩
/-- A call of a function of rt.ts: it runs there. -/
theorem ev_rt {f es ws w} (hf : ρ.lookup "rt" = none) :
    EvalsAll M ρ es ws → Calls ⟨M.rt, []⟩ f ws w → Evals M ρ (.call (.mem (.id "rt") f) es) w := fun ⟨n, h⟩ ⟨n', h'⟩ =>
  ⟨max n n' + 1, fun m => by
    simp only [Nat.add_eq, eval, hf, Option.isSome_none, Bool.false_eq_true, ite_false,
      from_ (p := fun k => evals k M ρ es = _) h (Nat.le_max_left n n') m,
      from_ (p := fun k => call k ⟨M.rt, []⟩ f ws = some w) h' (Nat.le_max_right n n') m]⟩

theorem calls {f g vs w} (hf : find M.own f = some g) (hl : g.params.length = vs.length) (ho : g.ok M = true) :
    Runs M (g.params.zip vs) g.body (.ret w) → Calls M f vs w := fun ⟨n, h⟩ =>
  ⟨n + 1, fun m => by simp only [Nat.add_eq, call, hf, hl, ho, and_self, ite_true, h m]⟩

theorem runs_nil : Runs M ρ [] (.next ρ) := ⟨1, fun m => by simp only [run]⟩
theorem runs_ret {e w ss} : Evals M ρ e w → Runs M ρ (.ret e :: ss) (.ret w) := fun ⟨n, h⟩ =>
  ⟨n + 1, fun m => by simp only [Nat.add_eq, run, h m]⟩
theorem runs_const {x e w ss r} : Evals M ρ e w → Runs M ((x, w) :: ρ) ss r → Runs M ρ (.const x e :: ss) r := fun ⟨n, h⟩ ⟨n', h'⟩ =>
  ⟨max n n' + 1, fun m => by
    simp only [Nat.add_eq, run, from_ (p := fun k => eval k M ρ e = _) h (Nat.le_max_left n n') m,
      from_ (p := fun k => run k M ((x, w) :: ρ) ss = some r) h' (Nat.le_max_right n n') m]⟩
theorem runs_decl {x ss r} : Runs M ((x, .undef) :: ρ) ss r → Runs M ρ (.decl x :: ss) r := fun ⟨n, h⟩ =>
  ⟨n + 1, fun m => by simp only [Nat.add_eq, run, h m]⟩
theorem runs_set {x e w ss r} : Evals M ρ e w → Runs M (ρ.set x w) ss r → Runs M ρ (.set x e :: ss) r := fun ⟨n, h⟩ ⟨n', h'⟩ =>
  ⟨max n n' + 1, fun m => by
    simp only [Nat.add_eq, run, from_ (p := fun k => eval k M ρ e = _) h (Nat.le_max_left n n') m,
      from_ (p := fun k => run k M (ρ.set x w) ss = some r) h' (Nat.le_max_right n n') m]⟩
/-- An `if` whose branch returns. -/
theorem runs_if_ret {c t a b ss w} : Evals M ρ c (.bool t) → Runs M ρ (if t then a else b.getD []) (.ret w) →
    Runs M ρ (.ifS c a b :: ss) (.ret w) := fun ⟨n, h⟩ ⟨n', h'⟩ =>
  ⟨max n n' + 2, fun m => by
    simp only [show m + (max n n' + 2) = (m + max n n' + 1) + 1 from rfl, Nat.add_eq, run, andThen,
      from_ (p := fun k => eval k M ρ c = _) h (Nat.le_trans (Nat.le_max_left n n') (Nat.le_succ _)) m,
      from_ (p := fun k => run k M ρ (if t then a else b.getD []) = some _) h' (Nat.le_max_right n n') m]⟩
/-- An `if` whose branch goes on to what follows. -/
theorem runs_if_next {c t a b ss ρ' r} : Evals M ρ c (.bool t) → Runs M ρ (if t then a else b.getD []) (.next ρ') →
    Runs M (ρ.pop ρ') ss r → Runs M ρ (.ifS c a b :: ss) r := fun ⟨n, h⟩ ⟨n', h'⟩ ⟨n'', h''⟩ =>
  ⟨max n (max n' n'') + 2, fun m => by
    have l : n ≤ max n (max n' n'') + 1 := by omega
    have l' : n' ≤ max n (max n' n'') := by omega
    have l'' : n'' ≤ max n (max n' n'') := by omega
    simp only [show m + (max n (max n' n'') + 2) = (m + max n (max n' n'') + 1) + 1 from rfl, Nat.add_eq, run, andThen,
      from_ (p := fun k => eval k M ρ c = _) h l m,
      from_ (p := fun k => run k M ρ (if t then a else b.getD []) = some _) h' l' m,
      from_ (p := fun k => run k M (ρ.pop ρ') ss = some r) h'' l'' m]⟩

end Leanto.Backend.TypeScript
