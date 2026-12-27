import Leanto.Backend.Fuel
import Leanto.Backend.Go.GoTree
import Leanto.Backend.Go.GoOps
import Leanto.Verification.JSDepth
/-!
# What the forms of a tree give

What each form of a Go tree gives, from what the expressions in it give.
-/
namespace Leanto.Backend.Go.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Tree
open RuntimeGo
open Check.Read Model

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
