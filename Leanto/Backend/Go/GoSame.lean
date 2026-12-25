import Leanto.Backend.Go.GoTree
import Leanto.Backend.Go.GoOps
import Leanto.Verification.JSDepth
/-!
# One value, in the proved tree and in Go

`Same W t w v`: `w`, a value of the proved tree (JS.lean), and `v`, one of the model of Go (GoModel.lean), are the same value of
type `t`. And what each form of a Go tree gives, from what the expressions in it give.
-/
namespace Leanto.Backend.Go.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Tree
open RuntimeGo
open Check.Read Model

/-- A module's types, and the names of their fields and constructors. -/
structure W where
  types : Table Data
  field : String → String
  variant : String → String
  fns : Table String
  sigs : Table (List Ty × Ty)
def Cx.w (c : Cx) : W := ⟨c.types, c.field, c.variant, c.fns, c.sigs⟩
def W.data (W : W) : Ty → Option Data | .data l => W.types.lookup l | _ => none
def W.ctor (W : W) (d : Data) (k : String) : String := d.base ++ W.variant k
mutual
inductive Same (W : W) : Ty → J → Val → Prop where
  | nat {n} : Same W .nat (.gnat (natOf n)) (.nat n)
  | int {i} : Same W .int (.gint (intOwned i)) (.int i)
  | str {s} : Same W .str (.str s) (.str s)
  | chr {n : Nat} : n.isValidChar → Same W .char (.num n) (.chr n)
  | u {w n} : n < 2 ^ w → Same W (.u w) (.num n) (.u w n)
  | bool {b} : Same W boolTy (.bool b) (.bool b)
  | fn {k a r} : Same W (.fn a r) (.fn k (.fn a r)) (.fn k)
  | arr {t js vs} : SameL W (List.replicate js.length t) js vs → Same W (.arr t) (.arr js) (.arr vs)
  | noChars {t d} : W.data t = some d → d.kind = .chars → Same W t .null (.chars [])
  | chars {t d n k j} {a : Nat} {cs} : W.data t = some d → d.kind = .chars → d.ctors = [n, (k, [("head", .char), ("tail", t)])] →
      a.isValidChar → Same W t j (.chars cs) → Same W t (.obj [("head", .num a), ("tail", j)]) (.chars (a :: cs))
  | nil {t d} : W.data t = some d → d.kind = .list → Same W t .null .nil
  | cons {t d n k u h a j v} : W.data t = some d → d.kind = .list → d.ctors = [n, (k, [("head", u), ("tail", t)])] →
      Same W u h a → Same W t j v → Same W t (.obj [("head", h), ("tail", j)]) (Model.cons a v)
  | none {t d} : W.data t = some d → d.kind = .opt → Same W t .null .nil
  | some {t d n k f u j v} : W.data t = some d → d.kind = .opt → d.ctors = [n, (k, [(f, u)])] → Same W u j v →
      Same W t (.obj [(f, j)]) (.ptr v)
  | leaf {t d} : W.data t = some d → d.kind = .map → Same W t .null .nil
  | node {t d n k fs js vs} : W.data t = some d → d.kind = .map → d.ctors = [n, (k, fs)] → SameL W (fs.map (·.2)) js vs →
      Same W t (.obj ((fs.map (·.1)).zip js)) (.ptr (.data d.base ((fs.map (W.field ·.1)).zip vs)))
  | pair {t d k fs js vs} : W.data t = some d → plain d → d.shape = .pair → d.ctors = [(k, fs)] → SameL W (fs.map (·.2)) js vs →
      Same W t (.arr js) (.data "rt.Pair" (["A", "B"].zip vs))
  | enum {t d s} : W.data t = some d → plain d → d.shape = .enum → s ∈ d.ctors.map (·.1) → Same W t (.str s) (.data (W.ctor d s) [])
  | struct {t d k fs js vs} : W.data t = some d → plain d → d.shape = .struct → d.ctors = [(k, fs)] → SameL W (fs.map (·.2)) js vs →
      Same W t (.obj ((fs.map (·.1)).zip js)) (.data d.base ((fs.map (W.field ·.1)).zip vs))
  | union {t d k fs js vs} : W.data t = some d → plain d → d.shape = .union → d.ctors.lookup k = some fs → SameL W (fs.map (·.2)) js vs →
      Same W t (.obj (("tag", .str k) :: (fs.map (·.1)).zip js)) (.data (W.ctor d k) ((fs.map (W.field ·.1)).zip vs))
inductive SameL (W : W) : List Ty → List J → List Val → Prop where
  | nil : SameL W [] [] []
  | cons {t ts j js v vs} : Same W t j v → SameL W ts js vs → SameL W (t :: ts) (j :: js) (v :: vs)
end

theorem Same.held {W t w v} (h : Same W t w v) : held v = Option.some v := by cases h <;> rfl
theorem SameL.held {W} : ∀ {ts ws vs}, SameL W ts ws vs → vs.mapM Model.held = some vs
  | _, _, _, .nil => rfl
  | _, _, _, .cons h hs => by rw [List.mapM_cons, h.held, SameL.held hs]; rfl

/-! ## What the forms of a tree give -/

/-- `f` gives `r`, with enough fuel. -/
def Gives {α} (f : Nat → Option α) (r : α) : Prop := ∃ n, ∀ m, n ≤ m → f m = some r
theorem Gives.succ {α} {f g : Nat → Option α} {r} (h : Gives f r) (e : ∀ n, g (n + 1) = f n) : Gives g r := by
  obtain ⟨n, h⟩ := h
  refine ⟨n + 1, fun m hm => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [e]; exact h m (by omega)
theorem Gives.const {α} {a : Option α} {r} (h : a = some r) : Gives (fun _ => a) r := ⟨0, fun _ _ => h⟩
theorem Gives.bind {α β} {f : Nat → Option α} {k : Nat → α → Option β} {v r} (h : Gives f v) (hk : Gives (k · v) r) :
    Gives (fun n => (f n).bind (k n)) r := by
  obtain ⟨n, h⟩ := h; obtain ⟨m, hk⟩ := hk
  exact ⟨max n m, fun i hi => by have h := h i (by omega); dsimp only; rw [h]; exact hk i (by omega)⟩
theorem Gives.map {α β} {f : Nat → Option α} {k : α → β} {v} (h : Gives f v) : Gives (fun n => (f n).map k) (k v) :=
  h.imp fun _ h m hm => by have h := h m hm; dsimp only; rw [h]; rfl

/-- `x` gives `v`. -/
def Evals (M : Module) (σ : Model.Env) (x : X) (v : Val) : Prop := Gives (eval · M σ x) v
def EvalsL (M : Module) (σ : Model.Env) (xs : List X) (vs : List Val) : Prop := Gives (evals · M σ xs) vs

section
variable {M : Module} {σ : Model.Env}
theorem evl_nil : EvalsL M σ [] [] := (Gives.const rfl).succ fun _ => by rw [evals]
theorem evl_cons {x xs v vs} (h : Evals M σ x v) (hs : EvalsL M σ xs vs) : EvalsL M σ (x :: xs) (v :: vs) :=
  (h.bind (k := fun n v => (evals n M σ xs).map (v :: ·)) (Gives.map hs)).succ fun _ => by rw [evals]
theorem evl_one {x v} (h : Evals M σ x v) : EvalsL M σ [x] [v] := evl_cons h evl_nil
theorem ev_var {y v} (h : σ.lookup y = some v) (hv : held v = some v) : Evals M σ (.id y) v := (Gives.const hv).succ fun _ => by rw [eval, h]
theorem ev_name {y v} (h : σ.lookup y = none) (hv : global y = some v) : Evals M σ (.id y) v := (Gives.const hv).succ fun _ => by rw [eval, h]
theorem ev_int {n} : Evals M σ (.int n) (.lit n) := (Gives.const rfl).succ fun _ => by rw [eval]; rfl
theorem ev_chr {n} : Evals M σ (.chr n) (.chr n) := (Gives.const rfl).succ fun _ => by rw [eval]
theorem ev_str {s} : Evals M σ (.str s) (.str s) := (Gives.const rfl).succ fun _ => by rw [eval]
theorem ev_un {o x v w} (ho : o ≠ "&") (h : Evals M σ x v) (hv : unop o v = some w) : Evals M σ (.un o x) w :=
  (h.bind (k := fun _ => unop o) (.const hv)).succ fun _ => by rw [eval.eq_def]; dsimp only; rw [ite_eq_right ho]
theorem ev_ref {t fs v} (h : Evals M σ (.obj t fs) v) : Evals M σ (.un "&" (.obj t fs)) (.ptr v) :=
  (Gives.map (k := Val.ptr) h).succ fun _ => by rw [eval]; rfl
theorem ev_bin {o a b v w u} (ho : o ≠ "&&" ∧ o ≠ "||") (ha : Evals M σ a v) (hb : Evals M σ b w) (h : binop o v w = some u) : Evals M σ (.bin o a b) u :=
  (ha.bind (k := fun n v => (eval n M σ b).bind (binop o v)) (hb.bind (k := fun _ => binop o v) (.const h))).succ fun _ => by
    rw [eval]; simp only [ho.1, ho.2, ite_false]
theorem ev_and {a b t v} (ha : Evals M σ a (.bool t)) (hb : t = true → Evals M σ b v) (hv : t = false → v = .bool false) : Evals M σ (.bin "&&" a b) v := by
  refine (ha.bind (k := fun n v => match v with | .bool true => eval n M σ b | .bool false => some v | _ => none) ?_).succ
    fun _ => by rw [eval]; simp only [ite_true]; rfl
  cases t with
  | true => exact hb rfl
  | false => rw [hv rfl]; exact .const rfl
theorem ev_or {a b t v} (ha : Evals M σ a (.bool t)) (hb : t = false → Evals M σ b v) (hv : t = true → v = .bool true) : Evals M σ (.bin "||" a b) v := by
  refine (ha.bind (k := fun n v => match v with | .bool false => eval n M σ b | .bool true => some v | _ => none) ?_).succ
    fun _ => by rw [eval]; simp only [ite_true, show ("||" = "&&") = False by simp, ite_false]; rfl
  cases t with
  | false => exact hb rfl
  | true => rw [hv rfl]; exact .const rfl
theorem ev_field {f x v w} (h : Evals M σ x v) (hv : field v f = some w) : Evals M σ (.mem x f) w :=
  (h.bind (k := fun _ v => field v f) (.const hv)).succ fun _ => by rw [eval]
theorem ev_index {x i xs k v} (h : Evals M σ x (.arr xs)) (hi : Evals M σ i k) (hk : ∃ n, (k = .index n ∨ k = .lit n) ∧ xs[n]? = some v) :
    Evals M σ (.idx x i) v := by
  obtain ⟨n, hk, hn⟩ := hk
  refine (h.bind (k := fun m v => (eval m M σ i).bind fun i => match v, i with
      | .arr xs, .index i => xs[i]? | .arr xs, .lit i => if 0 ≤ i then xs[i.toNat]? else Option.none | _, _ => Option.none)
    (hi.bind (k := fun _ i => match Val.arr xs, i with
      | .arr xs, .index i => xs[i]? | .arr xs, .lit i => if 0 ≤ i then xs[i.toNat]? else Option.none | _, _ => Option.none) (.const ?_))).succ
    fun _ => by rw [eval]; rfl
  rcases hk with rfl | rfl
  · exact hn
  · simpa using hn
theorem ev_obj {t fs vs v} (h : EvalsL M σ (fs.map (·.2)) vs) (hh : vs.mapM held = some vs) (hv : make t ((fs.map (·.1)).zip vs) = some v) :
    Evals M σ (.obj t fs) v :=
  (Gives.bind h (k := fun _ vs => (vs.mapM held).bind fun vs => make t ((fs.map (·.1)).zip vs)) (.const (by rw [hh]; exact hv))).succ fun _ => by rw [eval]
theorem ev_is {x ts v b} (h : Evals M σ x v) (hb : isOf v ts = some b) : Evals M σ (.isA x ts none) (.bool b) :=
  (h.bind (k := fun _ v => (isOf v ts).map .bool) (.const (by rw [hb]; rfl))).succ fun _ => by rw [eval]
theorem ev_cast {x t v} (h : Evals M σ x v) (hb : isOf v [t] = some true) : Evals M σ (.cast t x) v :=
  (h.bind (k := fun _ v => (isOf v [t]).bind fun is => if is then some v else none) (.const (by rw [hb]; rfl))).succ fun _ => by rw [eval]
theorem ev_method {m x xs v vs w} (h : Evals M σ x v) (hs : EvalsL M σ xs vs) (hv : method v m vs = some w) : Evals M σ (.call (.mem x m) xs) w :=
  (h.bind (k := fun n v => (evals n M σ xs).bind fun vs => method v m vs) (Gives.bind hs (k := fun _ => method v m) (.const hv))).succ fun _ => by
    rw [eval, ite_eq_right (by rintro rfl; unfold method at hv; split at hv <;> first | (simp at hv; done) | (rename_i cs; cases cs <;> simp at hv))]; rfl
/-- `x.Asked(g)`, where `g(x)` is `true`. -/
theorem ev_asked {x g v} (h : Evals M σ x v) (hg : σ.lookup g = none) (hh : held v = some v) (hc : Gives (Model.call · M g [v]) (.bool true)) :
    Evals M σ (.call (.mem x "Asked") [.id g]) (.bool true) :=
  (h.bind (k := fun n v => (held v).bind fun v => (Model.call n M g [v]).bind fun (u : Val) => match u with | .bool true => some (Val.bool true) | _ => none)
    (by rw [hh]; exact Gives.bind hc (k := fun _ (u : Val) => match u with | .bool true => some (Val.bool true) | _ => none) (.const rfl))).succ fun _ => by
      rw [eval]; simp only [ite_true, askedBy, hg, Option.isSome_none, Bool.false_eq_true, ite_false]; rfl

/-- What calls the name `f` with values (`x...` is written of `rt.CharsOf` alone). -/
def callId (n : Nat) (M : Module) (σ : Model.Env) (f : String) (vs : List Val) : Option Val := match σ.lookup f with
  | some (.fn k) => (vs.mapM held).bind (M.host k)
  | some _ => none
  | none =>
    if (M.fns.find? (·.name == f)).isSome then (vs.mapM held).bind (call n M f)
    else if f = "rt.CharsOf" then (runes vs).map .chars
    else if f.startsWith "rt." then Model.rt (f.drop 3).toString vs
    else match vs with | [v] => convert f v | _ => none
def isDots : X → Bool | .dots _ => true | _ => false
theorem eval_call {n f es} (h : es.any isDots = false) : eval (n + 1) M σ (.call (.id f) es) = (evals n M σ es).bind (callId n M σ f) := by
  rw [eval]
  · rfl
  · rintro e rfl; simp [isDots] at h
theorem ev_call {f es vs v} (hd : es.any isDots = false) (h : EvalsL M σ es vs) (hv : Gives (callId · M σ f vs) v) : Evals M σ (.call (.id f) es) v :=
  (Gives.bind h (k := fun n => callId n M σ f) hv).succ fun _ => eval_call hd
theorem ev_dots {x cs} {vs : List Val} (h : Evals M σ x (.arr vs)) (hv : runes vs = some cs) : Evals M σ (.call (.id "rt.CharsOf") [.dots x]) (.chars cs) :=
  (h.bind (k := fun _ v => match v with | .arr xs => if "rt.CharsOf" = "rt.CharsOf" then (runes xs).map .chars else none | _ => none)
    (.const (by simp [hv]))).succ fun _ => by rw [eval]; rfl
end

end Leanto.Backend.Go.Tree
