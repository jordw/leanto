import Leanto.Backend.Rust.RustRt
/-!
# Running the code of rt.rs and num.rs a step at a time

What `ev`, `call` and the others give of each form of code (RustRt.lean), as lemmas to run code with.
-/
namespace Leanto.Backend.Rust.Rt
section
variable {n : Nat} {M : Mod} {ρ : Env}
def out (v : Option V) (ρ : Env) : Option Ctl := v.map (Ctl.v · ρ)
theorem out_some {v} : out (.some v) ρ = .some (.v v ρ) := rfl
theorem next_v {v k} : next (.some (.v v ρ)) k = k v ρ := rfl
theorem next_ret {v k} : next (.some (.ret v ρ)) k = .some (.ret v ρ) := rfl
theorem next_out {v k} : next (out (.some v) ρ) k = k v ρ := rfl
/-- What follows a test. -/
def branch (v : V) (a b : Option α) : Option α := match v with | .b true => a | .b false => b | _ => Option.none
theorem branch_true {a b : Option α} : branch (.b true) a b = a := rfl
theorem branch_false {a b : Option α} : branch (.b false) a b = b := rfl
theorem branch_of {q : Prop} [Decidable q] {a b : Option α} : branch (.b (decide q)) a b = if q then a else b := by by_cases h : q <;> simp [h, branch]
/-- What a function returns when its body has run. -/
def fin (c : Option Ctl) : Option (V × Env) := match c with | .some (.v v ρ) | .some (.ret v ρ) => .some (v, ρ) | Option.none => Option.none
theorem fin_v {v} : fin (.some (.v v ρ)) = .some (v, ρ) := rfl
theorem fin_ret {v} : fin (.some (.ret v ρ)) = .some (v, ρ) := rfl
def left (ρ : Env) (c : Option Ctl) : Option Ctl := c.map (·.leave ρ)
theorem left_v {v ρ'} : left ρ (.some (.v v ρ')) = .some (.v v (pop ρ ρ')) := rfl
theorem left_ret {v ρ'} : left ρ (.some (.ret v ρ')) = .some (.ret v ρ') := rfl
section
variable {q : Prop} [Decidable q]
theorem next_ite {a b : Option Ctl} {k} : next (if q then a else b) k = if q then next a k else next b k := by split <;> rfl
theorem fin_ite {a b : Option Ctl} : fin (if q then a else b) = if q then fin a else fin b := by split <;> rfl
theorem left_ite {a b : Option Ctl} : left ρ (if q then a else b) = if q then left ρ a else left ρ b := by split <;> rfl
theorem out_ite {a b : Option V} : out (if q then a else b) ρ = if q then out a ρ else out b ρ := by split <;> rfl
theorem bind_ite {a b : Option α} {f : α → Option β} : (if q then a else b).bind f = if q then a.bind f else b.bind f := by split <;> rfl
theorem map_ite {a b : Option α} {f : α → β} : (if q then a else b).map f = if q then a.map f else b.map f := by split <;> rfl
end
/-! What comes after isn't looked at before it is known what it comes after. -/
theorem c_next {c c' : Option Ctl} {k} (h : c = c') : next c k = next c' k := h ▸ rfl
theorem c_branch {v v' : V} {a b : Option α} (h : v = v') : branch v a b = branch v' a b := h ▸ rfl
theorem c_fin {c c' : Option Ctl} (h : c = c') : fin c = fin c' := h ▸ rfl
theorem c_left {c c' : Option Ctl} (h : c = c') : left ρ c = left ρ c' := h ▸ rfl
theorem c_bind {x y : Option α} {f : α → Option β} (h : x = y) : x.bind f = y.bind f := h ▸ rfl
theorem c_map {x y : Option α} {f : α → β} (h : x = y) : x.map f = y.map f := h ▸ rfl

/-- What a name that is no variable is. -/
def name (n : Nat) (M : Mod) (ρ : Env) (x : String) : Option Ctl := match constant x with
  | .some v => .some (.v v ρ)
  | Option.none => match M.consts.lookup x with | .some e => next (ev n M [] e) fun v _ => .some (.v v ρ) | Option.none => .some (.v (.fn x) ρ)
theorem ev_path {x} : ev (n + 1) M ρ (.path x) = match ρ.lookup x with | .some v => .some (.v v ρ) | Option.none => name n M ρ x := by rw [ev]; rfl
theorem ev_lit {k} : ev (n + 1) M ρ (.int k "") = .some (.v (.lit k) ρ) := by rw [ev]; rfl
theorem ev_int {k t} (h : t ≠ "") : ev (n + 1) M ρ (.int k t) = out (num t k) ρ := by rw [ev]; simp only [h, ite_false]; rfl
theorem ev_chr {k} : ev (n + 1) M ρ (.chr k) = .some (.v (.c (Char.ofNat k)) ρ) := by rw [ev]
theorem ev_str {s} : ev (n + 1) M ρ (.str s) = .some (.v (.s s.toList) ρ) := by rw [ev]
theorem ev_mut {e} : ev (n + 1) M ρ (.un "&mut" e) = out ((place ρ e).map fun (x, p) => .mut x p) ρ := by rw [ev]; simp only [ite_true]; rfl
theorem ev_ref {e} : ev (n + 1) M ρ (.un "&" e) = next (ev n M ρ e) fun v ρ => .some (.v v ρ) := by rw [ev]; simp
theorem ev_star {e} : ev (n + 1) M ρ (.un "*" e) = next (ev n M ρ e) fun v ρ => .some (.v v ρ) := by rw [ev]; simp
def minus : V → Option V | .big t z => if t = "BigInt" then .some (.big t (-z)) else Option.none | _ => Option.none
theorem ev_neg {e} : ev (n + 1) M ρ (.un "-" e) = next (ev n M ρ e) fun v ρ => out (minus v) ρ := by
  rw [ev]; simp only [show ("-" = "&mut") = False by simp, ite_false]; congr 1; funext v ρ; cases v <;> simp [out, minus]
theorem ev_and {a b} : ev (n + 1) M ρ (.bin "&&" a b) = next (ev n M ρ a) fun v ρ => branch v (ev n M ρ b) (.some (.v (.b false) ρ)) := by
  rw [ev]; simp only [ite_true]; congr 1; funext v ρ; rcases v with _ | _ | ⟨_ | _⟩ <;> rfl
theorem ev_bin {o a b} (h : o ≠ "&&") : ev (n + 1) M ρ (.bin o a b) = next (ev n M ρ a) fun v ρ => next (ev n M ρ b) fun w ρ => out (op n M o v w) ρ := by rw [ev]; simp only [h, ite_false]; rfl
theorem ev_cast {t e} : ev (n + 1) M ρ (.cast t e) = next (ev n M ρ e) fun v ρ => out (match v with | .i _ k => .some (.i t (wrap t k)) | _ => Option.none) ρ := by rw [ev]; rfl
theorem ev_call {f es} : ev (n + 1) M ρ (.call f es) = next (ev n M ρ f) fun f ρ => (evs n M ρ es).bind fun (vs, ρ) => out (app n M f vs) ρ := by rw [ev]; rfl
theorem ev_field {e f} : ev (n + 1) M ρ (.field e f) = next (ev n M ρ e) fun v ρ => out ((load ρ v).bind (get · [f])) ρ := by rw [ev]; rfl
/-- A method that changes what is at `x`, `p`. -/
def changing (n : Nat) (M : Mod) (m : String) (es : List E) (x : String) (p : List String) (ρ : Env) : Option Ctl :=
  if m = "as_mut" then out ((load ρ (.mut x p)).bind fun | .some _ => .some (.some (.mut x (p ++ ["?"]))) | .none => .some .none | _ => Option.none) ρ
  else (evs n M ρ es).bind fun (vs, ρ) => (load ρ (.mut x p)).bind fun v => (change v m vs).bind fun (r, v) => (store ρ x p v).map (.v r)
/-- A method of a value. -/
def ask (n : Nat) (M : Mod) (m ty : String) (es : List E) (v : V) (ρ : Env) : Option Ctl :=
  match v with
  | .mut x p => if changes.contains m then changing n M m es x p ρ else (evs n M ρ es).bind fun (vs, ρ) => (load ρ (.mut x p)).bind fun v => out (meth n M v m ty vs) ρ
  | v => (evs n M ρ es).bind fun (vs, ρ) => out (meth n M v m ty vs) ρ
theorem ev_place {e m ty es} (h : changes.contains m = true) :
    ev (n + 1) M ρ (.method e m ty es) = match place ρ e with | .some (x, p) => changing n M m es x p ρ | Option.none => next (ev n M ρ e) (ask n M m ty es) := by
  cases h' : place ρ e with
  | some q => rw [ev]; simp only [h, ite_true, h']; rfl
  | none =>
    rw [ev]; simp only [h, ite_true, h']; congr 1; funext v ρ; cases v <;> simp only [ask, h, ite_true] <;> rfl
theorem ev_meth {e m ty es} (h : changes.contains m = false ∨ place ρ e = Option.none) : ev (n + 1) M ρ (.method e m ty es) = next (ev n M ρ e) (ask n M m ty es) := by
  have : (if changes.contains m = true then place ρ e else Option.none) = Option.none := by rcases h with h | h <;> simp only [h, ite_self, Bool.false_eq_true, ite_false]
  rw [ev]; simp only [this]; congr 1; funext v ρ; cases v <;> rfl
theorem ask_is {m ty es v} (h : ∀ x p, v ≠ .mut x p) : ask n M m ty es v ρ = (evs n M ρ es).bind fun (vs, ρ) => out (meth n M v m ty vs) ρ := by
  cases v <;> first | rfl | exact absurd rfl (h _ _)
theorem ev_isP {p e} : ev (n + 1) M ρ (.isP p e) = next (ev n M ρ e) fun v ρ => (P.run p v).map fun | .some new => .v (.b true) (new ++ ρ) | Option.none => .v (.b false) ρ := by
  rw [ev]; first | done | rfl | (congr 1; funext v ρ; congr 1; funext o; cases o <;> rfl)
theorem ev_if {q a b} : ev (n + 1) M ρ (.ifE q a (.some b)) = next (ev n M ρ q) fun v ρ' => branch v (left ρ (ev n M ρ' a)) (ev n M (pop ρ ρ') b) := by
  rw [ev.eq_def]; first | rfl | (dsimp only; congr 1; funext v ρ; rcases v with _ | _ | ⟨_ | _⟩ <;> rfl)
theorem ev_when {q a} : ev (n + 1) M ρ (.ifE q a Option.none) = next (ev n M ρ q) fun v ρ' => branch v (left ρ (ev n M ρ' a)) (.some (.v .unit (pop ρ ρ'))) := by
  rw [ev.eq_def]; first | rfl | (dsimp only; congr 1; funext v ρ; rcases v with _ | _ | ⟨_ | _⟩ <;> rfl)
theorem ev_cases {e as} : ev (n + 1) M ρ (.cases e as) = next (ev n M ρ e) fun v ρ' => left ρ (choose n M ρ' v as) := by rw [ev]; rfl
theorem ev_while {q b} : ev (n + 1) M ρ (.whileE q b) = loop n M ρ q b := by rw [ev]
theorem ev_ret {e} : ev (n + 1) M ρ (.ret e) = next (ev n M ρ e) fun v ρ => .some (.ret v ρ) := by rw [ev]
theorem ev_ask {e} : ev (n + 1) M ρ (.ask e) = next (ev n M ρ e) fun v ρ => match v with | .some v => .some (.v v ρ) | .none => .some (.ret .none ρ) | _ => Option.none := by rw [ev]; rfl
theorem ev_let {p e} : ev (n + 1) M ρ (.letE p e) = next (ev n M ρ e) fun v ρ => match P.run p v with | .some (.some new) => .some (.v .unit (new ++ ρ)) | _ => Option.none := by rw [ev]; rfl
theorem ev_set {l e x p} (h : place ρ' l = .some (x, p)) (hl : ∀ a i, l ≠ .index a i) (he : ev n M ρ e = .some (.v w ρ')) :
    ev (n + 1) M ρ (.set l e) = (store ρ' x p w).map (.v .unit) := by
  rw [ev, he, next_v]
  split
  · rename_i a i; exact absurd rfl (hl a i)
  · rw [h]; rfl
theorem ev_setF {a f e} : ev (n + 1) M ρ (.set (.field a f) e) = next (ev n M ρ e) fun w ρ => (place ρ (.field a f)).bind fun (x, p) => (store ρ x p w).map (.v .unit) := by rw [ev]
theorem ev_setP {y e} : ev (n + 1) M ρ (.set (.path y) e) = next (ev n M ρ e) fun w ρ => (place ρ (.path y)).bind fun (x, p) => (store ρ x p w).map (.v .unit) := by rw [ev]
/-- `a[i] = w`, of an array that `&mut` goes to. -/
def putAt (i w : V) (a : V) (ρ : Env) : Option Ctl := match a with
  | .mut x p => (load ρ a).bind fun
    | .vec xs => (nat? i).bind fun i => if i < xs.length then (store ρ x p (.vec (xs.set i w))).map (.v .unit) else Option.none
    | _ => Option.none
  | _ => Option.none
theorem ev_setI {f es i e} : ev (n + 1) M ρ (.set (.index (.call f es) i) e) = next (ev n M ρ e) fun w ρ => next (ev n M ρ (.call f es)) fun a ρ => next (ev n M ρ i) fun i ρ => putAt i w a ρ := by
  rw [ev]; rfl
/-- What is indexed: an array is what it derefs to. -/
def whole (n : Nat) (M : Mod) (v : V) : Option V := if typeOf v = "Array" then call n M "Deref for Array::deref" [v] else .some v
def cut (i j : V) (xs : List V) : Option V := (nat? i).bind fun i => (nat? j).bind fun j => if i ≤ j ∧ j ≤ xs.length then .some (.vec ((xs.drop i).take (j - i))) else Option.none
/-- What `[i]` gives of it. -/
def parts (n : Nat) (M : Mod) (ρ : Env) (i : E) (v : V) : Option Ctl := match v with
  | .vec xs => match i with
    | .range a b =>
      next (match a with | .some a => ev n M ρ a | Option.none => .some (.v (.lit 0) ρ)) fun i ρ =>
      next (match b with | .some b => ev n M ρ b | Option.none => .some (.v (usize xs.length) ρ)) fun j ρ => out (cut i j xs) ρ
    | i => next (ev n M ρ i) fun i ρ => out ((nat? i).bind (xs[·]?)) ρ
  | _ => Option.none
theorem ev_idx {e i} : ev (n + 1) M ρ (.index e i) = next (ev n M ρ e) fun v ρ => (load ρ v).bind fun v => (whole n M v).bind (parts n M ρ i) := by rw [ev]; rfl
theorem parts_at {i xs} (h : ∀ a b, i ≠ .range a b) : parts n M ρ i (.vec xs) = next (ev n M ρ i) fun i ρ => out ((nat? i).bind (xs[·]?)) ρ := by
  cases i <;> first | rfl | exact (h _ _ rfl).elim
theorem parts_to {b xs} : parts n M ρ (.range Option.none (.some b)) (.vec xs) = next (ev n M ρ b) fun j ρ => out (cut (.lit 0) j xs) ρ := rfl
theorem parts_of {a b xs} : parts n M ρ (.range (.some a) (.some b)) (.vec xs) = next (ev n M ρ a) fun i ρ => next (ev n M ρ b) fun j ρ => out (cut i j xs) ρ := rfl
theorem whole_vec {xs} : whole n M (.vec xs) = .some (.vec xs) := rfl
theorem ev_index {e i} (h : ∀ a b, i ≠ .range a b) (he : ev n M ρ e = .some (.v v ρ)) (hv : (load ρ v).bind (whole n M) = .some (.vec xs)) :
    ev (n + 1) M ρ (.index e i) = next (ev n M ρ i) fun i ρ => out ((nat? i).bind (xs[·]?)) ρ := by
  rw [ev]; simp only [he, next_v]
  obtain ⟨u, h1, h2⟩ := Option.bind_eq_some_iff.1 hv
  unfold whole at h2
  rw [h1]; simp only [Option.bind_some, h2]
  cases i <;> first | rfl | exact (h _ _ rfl).elim
theorem ev_tup {es} : ev (n + 1) M ρ (.tup es) = (evs n M ρ es).map fun (vs, ρ) => .v (.tup vs) ρ := by rw [ev]
theorem ev_vec {es} : ev (n + 1) M ρ (.vec es) = (evs n M ρ es).map fun (vs, ρ) => .v (.vec vs) ρ := by rw [ev]
theorem ev_obj {t fs} : ev (n + 1) M ρ (.obj t fs) = (evs n M ρ (fs.map (·.2))).map fun (vs, ρ) => .v (.o t ((fs.map (·.1)).zip vs)) ρ := by rw [ev]
theorem ev_fn {xs e} : ev (n + 1) M ρ (.fn xs e) = .some (.v (.clo xs e ρ) ρ) := by rw [ev]
theorem ev_block {es e} : ev (n + 1) M ρ (.block es e) = left ρ (seq n M ρ es e) := by rw [ev]; rfl
theorem evs0 : evs (n + 1) M ρ [] = .some ([], ρ) := by rw [evs]
/-- The value of the first, and those of the others. -/
def also (c : Option Ctl) (k : Env → Option (List V × Env)) : Option (List V × Env) := match c with | .some (.v v ρ) => (k ρ).map fun (vs, ρ) => (v :: vs, ρ) | _ => Option.none
theorem also_v {v k} : also (.some (.v v ρ)) k = (k ρ).map fun (vs, ρ) => (v :: vs, ρ) := rfl
theorem c_also {c c' : Option Ctl} {k} (h : c = c') : also c k = also c' k := h ▸ rfl
theorem evs1 {e es} : evs (n + 1) M ρ (e :: es) = also (ev n M ρ e) fun ρ => evs n M ρ es := by rw [evs]; rfl
theorem seq_end {e} : seq (n + 1) M ρ [] (.some e) = ev n M ρ e := by rw [seq]
theorem seq_unit : seq (n + 1) M ρ [] Option.none = .some (.v .unit ρ) := by rw [seq]
theorem seq1 {x es e} : seq (n + 1) M ρ (x :: es) e = next (ev n M ρ x) fun _ ρ => seq n M ρ es e := by rw [seq]
theorem choose1 {v p e as} : choose (n + 1) M ρ v ((p, Option.none, e) :: as) = (P.run p v).bind fun | Option.none => choose n M ρ v as | .some new => ev n M (new ++ ρ) e := by rw [choose]; rfl
theorem chooseIf {v p g e as} : choose (n + 1) M ρ v ((p, .some g, e) :: as) = (P.run p v).bind fun
    | Option.none => choose n M ρ v as | .some new => next (ev n M (new ++ ρ) g) fun w ρ' => branch w (ev n M ρ' e) (choose n M ρ v as) := by
  rw [choose]; congr 1; funext o; cases o with
  | none => rfl
  | some new => simp only []; congr 1; funext v ρ; rcases v with _ | _ | ⟨_ | _⟩ <;> rfl
theorem loop1 {q b} : loop (n + 1) M ρ q b = next (ev n M ρ q) fun v ρ => branch v (next (ev n M ρ b) fun _ ρ => loop n M ρ q b) (.some (.v .unit ρ)) := by
  rw [loop]; congr 1; funext v ρ; rcases v with _ | _ | ⟨_ | _⟩ <;> rfl
/-- What comparing by a function of the files gives. -/
def told (o : String) (r : V) : Option V := if o = "==" then .some r else if o = "!=" then (match r with | .b b => .some (.b !b) | _ => Option.none) else ordered o r
theorem op_own {o a b} (h : comparing o a b = Option.none) : op (n + 1) M o a b = binop o a b := by rw [op]; simp only [h]
theorem op_call {o a b f} (h : comparing o a b = .some f) : op (n + 1) M o a b = (call n M f [a, b]).bind (told o) := by rw [op]; simp only [h]; rfl
theorem app_get {v} : app (n + 1) M (.fn "Arc::get_mut") [v] = .some (if M.alone n v then .some v else .none) := by rw [app]; rfl
theorem app_call {f vs} (h : f ≠ "Arc::get_mut") (h' : (M.fns.find? (·.name == fromOf f vs)).isSome = true) : app (n + 1) M (.fn f) vs = call n M (fromOf f vs) vs := by
  rw [app]; simp only [h, ite_false, h', ite_true]
theorem app_static {f vs} (h : f ≠ "Arc::get_mut") (h' : (M.fns.find? (·.name == fromOf f vs)).isSome = false) : app (n + 1) M (.fn f) vs = static (M.alone n) f vs := by
  rw [app]; simp only [h, ite_false, h', Bool.false_eq_true]
theorem call1 {f vs} : call (n + 1) M f vs = (run n M f vs).map (·.1) := by rw [call]
theorem run_is {f g vs} (h : M.fns.find? (·.name == f) = .some g) (h' : g.params.length = vs.length) : run (n + 1) M f vs = fin (ev n M (g.params.zip vs).reverse g.body) := by
  rw [run, h]; simp only [h', ne_eq, not_true_eq_false, ite_false]; rfl
def value (c : Option Ctl) : Option V := match c with | .some (.v v _) => .some v | _ => Option.none
theorem value_v {v} : value (.some (.v v ρ)) = .some v := rfl
theorem c_value {c c' : Option Ctl} (h : c = c') : value c = value c' := h ▸ rfl
theorem app_clo {xs e ρ vs} : app (n + 1) M (.clo xs e ρ) vs = value (ev n M (xs.zip vs ++ ρ) e) := by rw [app]; rfl
/-- A method of the files'. -/
theorem meth_own {v m ty vs f} (h : m ≠ "into" ∧ m ≠ "parse") (h2 : methodOf M (typeOf v) m = .some f) : meth (n + 1) M v m ty vs = call n M f.name (v :: vs) := by
  rw [meth, h2]; simp only [h.1, h.2, false_and, ite_false]
/-- One of Rust's own. -/
theorem meth_is {v m ty vs} (h : m ≠ "into" ∧ (m ≠ "parse" ∨ ty ≠ "Nat" ∧ ty ≠ "Int")) (h' : typeOf v = "") : meth (n + 1) M v m ty vs = higher (app n M) (all n M) (fold n M) v m ty vs := by
  have : ¬ (m = "parse" ∧ (ty = "Nat" ∨ ty = "Int")) := by rcases h.2 with h | ⟨h, h'⟩ <;> simp [*]
  rw [meth, h', show methodOf M "" m = Option.none from rfl]; simp only [h.1, this, ite_false]; rfl
/-- `m::<ty>` isn't one that goes by the type. -/
def plain (m ty : String) : Bool := !(m == "into") && (!(m == "parse") || !(ty == "Nat") && !(ty == "Int"))
theorem meth_plain {v m ty vs} (h : plain m ty = true) (h' : typeOf v = "") : meth (n + 1) M v m ty vs = higher (app n M) (all n M) (fold n M) v m ty vs := by
  apply meth_is _ h'; simp [plain] at h; exact ⟨h.1, h.2⟩
section
variable {m ty : String} {vs : List V} (h : plain m ty = true)
include h
theorem m_some {v} : meth (n + 1) M (.some v) m ty vs = higher (app n M) (all n M) (fold n M) (.some v) m ty vs := meth_plain h rfl
theorem m_none : meth (n + 1) M .none m ty vs = higher (app n M) (all n M) (fold n M) .none m ty vs := meth_plain h rfl
theorem m_ok {v} : meth (n + 1) M (.ok v) m ty vs = higher (app n M) (all n M) (fold n M) (.ok v) m ty vs := meth_plain h rfl
theorem m_err : meth (n + 1) M .err m ty vs = higher (app n M) (all n M) (fold n M) .err m ty vs := meth_plain h rfl
theorem m_held {v} : meth (n + 1) M (.held v) m ty vs = higher (app n M) (all n M) (fold n M) (.held v) m ty vs := meth_plain h rfl
theorem m_i {t k} : meth (n + 1) M (.i t k) m ty vs = higher (app n M) (all n M) (fold n M) (.i t k) m ty vs := meth_plain h rfl
theorem m_big {t k} : meth (n + 1) M (.big t k) m ty vs = higher (app n M) (all n M) (fold n M) (.big t k) m ty vs := meth_plain h rfl
theorem m_s {cs} : meth (n + 1) M (.s cs) m ty vs = higher (app n M) (all n M) (fold n M) (.s cs) m ty vs := meth_plain h rfl
theorem m_c {c} : meth (n + 1) M (.c c) m ty vs = higher (app n M) (all n M) (fold n M) (.c c) m ty vs := meth_plain h rfl
theorem m_vec {xs} : meth (n + 1) M (.vec xs) m ty vs = higher (app n M) (all n M) (fold n M) (.vec xs) m ty vs := meth_plain h rfl
theorem m_it {xs} : meth (n + 1) M (.it xs) m ty vs = higher (app n M) (all n M) (fold n M) (.it xs) m ty vs := meth_plain h rfl
theorem m_any {v} : meth (n + 1) M (.any v) m ty vs = higher (app n M) (all n M) (fold n M) (.any v) m ty vs := meth_plain h rfl
end
/-- One of Rust's own, of a structure: `clone` is all there is. -/
theorem meth_clone {t fs} (h2 : methodOf M t "clone" = Option.none) (h : t ≠ "Array" ∧ t ≠ "Iter") : meth (n + 1) M (.o t fs) "clone" "" [] = .some (.o t fs) := by
  rw [meth, show typeOf (.o t fs) = t from rfl, h2]; simp [higher, method, h]
theorem meth_into {v ty} : meth (n + 1) M v "into" ty [] = call n M s!"From<Vec> for {ty}::from" [v] := by rw [meth]; simp
theorem meth_iter {fs m ty vs} (h : m ≠ "into" ∧ m ≠ "parse") (h2 : methodOf M "Iter" m = Option.none) :
    meth (n + 1) M (.o "Iter" fs) m ty vs = (drain n M (.o "Iter" fs)).bind fun xs => meth n M (.it xs) m ty vs := by
  rw [meth, show typeOf (.o "Iter" fs) = "Iter" from rfl, h2]; simp [h]
theorem meth_array {fs m ty vs} (h : m ≠ "into" ∧ m ≠ "parse") (h2 : methodOf M "Array" m = Option.none) :
    meth (n + 1) M (.o "Array" fs) m ty vs = (call n M "Deref for Array::deref" [.o "Array" fs]).bind fun v => meth n M v m ty vs := by
  rw [meth, show typeOf (.o "Array" fs) = "Array" from rfl, h2]; simp [h]
theorem drain1 {v} : drain (n + 1) M v = (run n M "Iterator for Iter::next" [v]).bind fun | (.none, _) => .some [] | (.some x, ρ) => (ρ.lookup "self").bind fun v => (drain n M v).map (x :: ·) | _ => Option.none := by
  rw [drain]; cases run n M "Iterator for Iter::next" [v] with | none => rfl | some r => obtain ⟨r, ρ⟩ := r; cases r <;> rfl
theorem fold0 {f w} : fold (n + 1) M f w [] = .some w := by rw [fold]
theorem fold1 {f w x xs} : fold (n + 1) M f w (x :: xs) = (app n M f [w, x]).bind fun w => fold n M f w xs := by rw [fold]
end

theorem load_mut {ρ : Env} {x p} : load ρ (.mut x p) = (ρ.lookup x).bind (get · p) := rfl
theorem load_o {ρ : Env} {t fs} : load ρ (.o t fs) = .some (.o t fs) := rfl
theorem load_vec {ρ : Env} {xs} : load ρ (.vec xs) = .some (.vec xs) := rfl
theorem load_tup {ρ : Env} {xs} : load ρ (.tup xs) = .some (.tup xs) := rfl
theorem spot_mut {x y p} : spot x (.some (.mut y p)) = .some (y, p) := rfl
theorem spot_o {x t fs} : spot x (.some (.o t fs)) = .some (x, []) := rfl
theorem spot_vec {x xs} : spot x (.some (.vec xs)) = .some (x, []) := rfl
theorem spot_it {x xs} : spot x (.some (.it xs)) = .some (x, []) := rfl
theorem spot_lit {x k} : spot x (.some (.lit k)) = .some (x, []) := rfl
theorem spot_i {x t k} : spot x (.some (.i t k)) = .some (x, []) := rfl
theorem spot_no {x} : spot x Option.none = Option.none := rfl
/-! Numbers that their types hold. -/
theorem fits_u {n : Int} : fits "u64" n = decide (0 ≤ n ∧ n < 18446744073709551616) := rfl
theorem fits_i {n : Int} : fits "i64" n = decide (-9223372036854775808 ≤ n ∧ n < 9223372036854775808) := rfl
theorem fits_z {n : Int} : fits "usize" n = decide (0 ≤ n ∧ n < 18446744073709551616) := rfl

macro "steps" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp (config := { implicitDefEqProofs := false }) [ev_path, name, ev_lit, ev_int, ev_chr, ev_str, ev_mut, ev_ref, ev_star, ev_neg,
  ev_and, ev_bin, ev_cast, ev_call, ev_field, ev_place, ev_meth, ask_is, ev_isP, ev_if, ev_when, ev_cases, ev_ret, ev_ask, ev_let, ev_tup, ev_vec, ev_obj, ev_fn, ev_block, ev_setF, ev_setP, ev_setI, evs0, evs1, also_v, seq_end, seq_unit, seq1,
  choose1, chooseIf, next_v, next_ret, next_out, out_some, branch_true, branch_false, branch_of, fin_v, fin_ret, value_v, left_v, left_ret, next_ite, fin_ite, left_ite, out_ite, bind_ite, map_ite,
  plain, m_some, m_none, m_ok, m_err, m_held, m_i, m_big, m_s, m_c, m_vec, m_it, m_any, higher, method, op_own, comparing, typeOf, app_clo, List.lookup, constant, load_mut, load_o, load_vec, load_tup, get, place, spot_mut, spot_o, spot_vec, spot_it, spot_lit, spot_i, spot_no, changes, pop, P.run, runs, fromOf, $ts,*])
attribute [congr] c_next c_branch c_fin c_left c_also c_value
end Leanto.Backend.Rust.Rt
