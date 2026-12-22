import Leanto.Backend.Rust.RustTree
import Leanto.Backend.Rust.RustOps
import Leanto.Verification.JSDepth
/-!
# One value, in the proved tree and in Rust

`Same W t w v`: `w`, a value of the proved tree (JS.lean), and `v`, one of the model of Rust (RustModel.lean), are the same
value of type `t`. And what each form of a Rust tree gives, from what the expressions in it give.
-/
namespace Leanto.Backend.Rust.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Read Model

/-- A module's types, and the names of their fields and constructors. -/
structure W where
  types : List (String × Data)
  field : String → String
  variant : String → String
  fns : List (String × String)
  sigs : Sigs
def Cx.w (c : Cx) : W := ⟨c.types, c.field, c.variant, c.fns, c.sigs⟩
def W.data (W : W) : Ty → Option Data | .data l => W.types.lookup l | _ => none
def W.ctor (W : W) (d : Data) (k : String) : List String := base d ++ [W.variant k]
/-- Held as its fields, with or without a constructor's name. -/
def plain (d : Data) : Prop := d.kind ≠ .opt ∧ d.kind ≠ .list ∧ d.kind ≠ .map

mutual
inductive Same (W : W) : Ty → J → Val → Prop where
  | nat {n} : Same W .nat (.rnat (natOf n)) (.nat n)
  | int {i} : Same W .int (.rint (intOf i)) (.int i)
  | str {s} : Same W .str (.str s) (.str s)
  | chr {n : Nat} : n.isValidChar → Same W .char (.num n) (.chr n)
  | u {w n} : n < 2 ^ w → Same W (.u w) (.num n) (.u w n)
  | bool {b} : Same W boolTy (.bool b) (.bool b)
  | fn {k a r} : Same W (.fn a r) (.fn k (.fn a r)) (.fn k)
  | arr {t js vs} : SameL W (List.replicate js.length t) js vs → Same W (.arr t) (.arr js) (.arr vs)
  | nil {t d} : W.data t = some d → d.kind = .list → Same W t .null (.list [])
  | cons {t d n k u h a j vs} : W.data t = some d → d.kind = .list → d.ctors = [n, (k, [("head", u), ("tail", t)])] →
      Same W u h a → Same W t j (.list vs) → Same W t (.obj [("head", h), ("tail", j)]) (.list (a :: vs))
  | none {t d} : W.data t = some d → d.kind = .opt → Same W t .null .none
  | some {t d n k f u j v} : W.data t = some d → d.kind = .opt → d.ctors = [n, (k, [(f, u)])] → Same W u j v →
      Same W t (.obj [(f, j)]) (.some v)
  | leaf {t d} : W.data t = some d → d.kind = .map → Same W t .null .leaf
  | node {t d n k fs js vs} : W.data t = some d → d.kind = .map → d.ctors = [n, (k, fs)] → fs.map (·.1) = ["size", "key", "val", "left", "right"] →
      SameL W (fs.map (·.2)) js vs → Same W t (.obj ((fs.map (·.1)).zip js)) (.data ["rt", "Node"] ((fs.map (·.1)).zip vs))
  | pair {t d k fs js vs} : W.data t = some d → plain d → d.shape = .pair → d.ctors = [(k, fs)] → SameL W (fs.map (·.2)) js vs →
      Same W t (.arr js) (.tuple vs)
  | enum {t d s} : W.data t = some d → plain d → d.shape = .enum → s ∈ d.ctors.map (·.1) → Same W t (.str s) (.data (W.ctor d s) [])
  | struct {t d k fs js vs} : W.data t = some d → plain d → d.shape = .struct → d.ctors = [(k, fs)] → SameL W (fs.map (·.2)) js vs →
      Same W t (.obj ((fs.map (·.1)).zip js)) (.data (base d) ((fs.map (W.field ·.1)).zip vs))
  | union {t d k fs js vs} : W.data t = some d → plain d → d.shape = .union → d.ctors.lookup k = some fs → SameL W (fs.map (·.2)) js vs →
      Same W t (.obj (("tag", .str k) :: (fs.map (·.1)).zip js)) (.data (W.ctor d k) ((fs.map (W.field ·.1)).zip vs))
inductive SameL (W : W) : List Ty → List J → List Val → Prop where
  | nil : SameL W [] [] []
  | cons {t ts j js v vs} : Same W t j v → SameL W ts js vs → SameL W (t :: ts) (j :: js) (v :: vs)
end

/-! ## What the forms of a tree give -/

/-- `x` gives `v`, and leaves the variables as they are. -/
def Evals (M : Module) (σ : Model.Env) (x : RE) (v : Val) : Prop := Gives (eval · M σ x) (.val v σ)
def EvalsL (M : Module) (σ : Model.Env) (xs : List RE) (vs : List Val) : Prop := Gives (evals · M σ xs) (vs, σ)

section
variable {M : Module} {σ : Model.Env}
theorem ev_step {f : Nat → Option Ctl} {x : RE} {v} (h : Gives f (.val v σ)) (e : ∀ n, eval (n + 1) M σ x = f n) : Evals M σ x v := h.succ e
theorem andV {f : Nat → Option Ctl} {k : Nat → Val → Model.Env → Option Ctl} {v r} (h : Gives f (.val v σ)) (hk : Gives (k · v σ) r) :
    Gives (fun n => next (f n) (k n)) r := by
  obtain ⟨n, h⟩ := h; obtain ⟨m, hk⟩ := hk
  exact ⟨max n m, fun i hi => by have h := h i (by omega); dsimp only; rw [h]; exact hk i (by omega)⟩
theorem andL {f : Nat → Option (List Val × Model.Env)} {k : Nat → List Val × Model.Env → Option Ctl} {vs r} (h : Gives f (vs, σ))
    (hk : Gives (k · (vs, σ)) r) : Gives (fun n => (f n).bind (k n)) r := by
  obtain ⟨n, h⟩ := h; obtain ⟨m, hk⟩ := hk
  exact ⟨max n m, fun i hi => by have h := h i (by omega); dsimp only at h ⊢; rw [h]; exact hk i (by omega)⟩
theorem next_same {r : Option Ctl} {k k' : Val → Model.Env → Option Ctl} (h : ∀ v ρ, k v ρ = k' v ρ) : next r k = next r k' := by
  rw [show k = k' from funext fun v => funext (h v)]
theorem evl_nil : EvalsL M σ [] [] := (Gives.const rfl).succ fun _ => by rw [evals]
theorem evl_cons {x xs v vs} (h : Evals M σ x v) (hs : EvalsL M σ xs vs) : EvalsL M σ (x :: xs) (v :: vs) := by
  obtain ⟨n, h⟩ := h; obtain ⟨m, hs⟩ := hs
  refine ⟨max n m + 1, fun i hi => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have h := h i (by omega); have hs := hs i (by omega); dsimp only at h hs ⊢
  rw [evals, h]; dsimp only; rw [hs]; rfl
theorem evl_one {x v} (h : Evals M σ x v) : EvalsL M σ [x] [v] := evl_cons h evl_nil
theorem ev_var {y v} (h : σ.lookup y = some v) : Evals M σ (.path [y]) v := ev_step (Gives.const rfl) fun _ => by rw [eval, h]
theorem ev_name {y v} (h : σ.lookup y = none) (hv : global [y] = some v) : Evals M σ (.path [y]) v :=
  ev_step (Gives.const rfl) fun _ => by rw [eval, h]; dsimp only; rw [hv]; rfl
theorem ev_global {a b p v} (hv : global (a :: b :: p) = some v) : Evals M σ (.path (a :: b :: p)) v :=
  ev_step (Gives.const rfl) fun _ => by rw [eval]; dsimp only; rw [hv]; rfl; intro x h; cases h
theorem ev_int {n} : Evals M σ (.int n none) (.lit n) := ev_step (Gives.const rfl) fun _ => by rw [eval]
theorem ev_uint {n w} (h : n < 2 ^ w) : Evals M σ (.int n (some w)) (.u w n) := ev_step (Gives.const rfl) fun _ => by rw [eval]; simp [h]
theorem ev_chr {n} : Evals M σ (.chr n) (.chr n) := ev_step (Gives.const rfl) fun _ => by rw [eval]
theorem ev_str {s} : Evals M σ (.str s) (.str s) := ev_step (Gives.const rfl) fun _ => by rw [eval]
theorem ev_un {o x v w} (h : Evals M σ x v) (hv : unop o v = some w) : Evals M σ (.un o x) w :=
  ev_step (andV h (k := fun _ v σ => (unop o v).map (Ctl.val · σ)) (.const (by rw [hv]; rfl))) fun _ => by rw [eval]
theorem ev_cast {t x v w} (h : Evals M σ x v) (hv : cast v t = some w) : Evals M σ (.cast x t) w :=
  ev_step (andV h (k := fun _ v σ => (cast v t).map (Ctl.val · σ)) (.const (by rw [hv]; rfl))) fun _ => by rw [eval]
theorem ev_field {f x v w} (h : Evals M σ x v) (hv : field v f = some w) : Evals M σ (.field x f) w :=
  ev_step (andV h (k := fun _ v σ => (field v f).map (Ctl.val · σ)) (.const (by rw [hv]; rfl))) fun _ => by rw [eval]
theorem ev_bin {o a b v w u} (ho : o ≠ "&&" ∧ o ≠ "||") (ha : Evals M σ a v) (hb : Evals M σ b w) (h : binop o v w = some u) : Evals M σ (.bin o a b) u :=
  ev_step (andV ha (k := fun n v σ => next (eval n M σ b) fun w σ => (binop o v w).map (Ctl.val · σ))
    (andV hb (k := fun _ w σ => (binop o v w).map (Ctl.val · σ)) (.const (by rw [h]; rfl)))) fun _ => by rw [eval]; simp only [ho.1, ho.2, ite_false]
theorem ev_and {a b t v} (ha : Evals M σ a (.bool t)) (hb : t = true → Evals M σ b v) (hv : t = false → v = .bool false) : Evals M σ (.bin "&&" a b) v := by
  refine ev_step (andV ha (k := fun n v σ => match v with | .bool true => eval n M σ b | .bool false => some (.val v σ) | _ => none) ?_)
    fun _ => by rw [eval]; simp only [ite_true]; exact next_same fun v _ => by cases v with | bool b => cases b <;> rfl | _ => rfl
  cases t with
  | true => exact hb rfl
  | false => rw [hv rfl]; exact .const rfl
theorem ev_or {a b t v} (ha : Evals M σ a (.bool t)) (hb : t = false → Evals M σ b v) (hv : t = true → v = .bool true) : Evals M σ (.bin "||" a b) v := by
  refine ev_step (andV ha (k := fun n v σ => match v with | .bool false => eval n M σ b | .bool true => some (.val v σ) | _ => none) ?_)
    fun _ => by
      rw [eval]; simp only [ite_true, show ("||" = "&&") = False by simp, ite_false]
      exact next_same fun v _ => by cases v with | bool b => cases b <;> rfl | _ => rfl
  cases t with
  | false => exact hb rfl
  | true => rw [hv rfl]; exact .const rfl
theorem ev_method {m x xs v vs w} (h : Evals M σ x v) (hs : EvalsL M σ xs vs) (hv : method v m vs = some w) : Evals M σ (.method x m xs) w :=
  ev_step (andV h (k := fun n v σ => (evals n M σ xs).bind fun (vs, σ) => (method v m vs).map (Ctl.val · σ))
    (andL hs (k := fun _ (vs, σ) => (method v m vs).map (Ctl.val · σ)) (.const (by dsimp only; rw [hv]; rfl)))) fun _ => by rw [eval]
theorem ev_index {x i xs k v} (h : Evals M σ x (.arr xs)) (hi : Evals M σ i k) (hk : ∃ n, like (.u 0 0) k = some (.u 0 n) ∧ xs[n]? = some v) :
    Evals M σ (.index x i) v := by
  obtain ⟨n, hk, hn⟩ := hk
  refine ev_step (andV h (k := fun n v σ => next (eval n M σ i) fun i σ => match v, like (.u 0 0) i with
      | .arr xs, .some (.u 0 i) => xs[i]?.map (Ctl.val · σ) | _, _ => Option.none)
    (andV hi (k := fun _ i σ => match Val.arr xs, like (.u 0 0) i with | .arr xs, .some (.u 0 i) => xs[i]?.map (Ctl.val · σ) | _, _ => Option.none)
      (.const (by rw [hk]; show xs[n]?.map _ = _; rw [hn]; rfl)))) fun _ => by
    rw [eval]; refine next_same fun v _ => next_same fun k _ => ?_
    cases v <;> cases like (.u 0 0) k <;> rfl
theorem ev_tuple {xs vs} (h : EvalsL M σ xs vs) : Evals M σ (.tuple xs) (.tuple vs) :=
  ev_step (andL h (k := fun _ (vs, σ) => some (.val (.tuple vs) σ)) (.const rfl)) fun _ => by rw [eval]
theorem ev_static {a b p xs vs v} (h : EvalsL M σ xs vs) (hv : static (a :: b :: p) vs = some v) : Evals M σ (.call (.path (a :: b :: p)) xs) v :=
  ev_step (andL h (k := fun _ (vs, σ) => (static (a :: b :: p) vs).map (Ctl.val · σ)) (.const (by dsimp only; rw [hv]; rfl))) fun _ => by rw [eval]
theorem ev_block {n r x} (h : eval n M σ x = some (.val r σ)) : Model.block (n + 2) M σ (one x) = some (.val r σ) := by
  rw [one, Model.block, Model.stmts, h]; simp [Ctl.leave, Model.pop]
theorem ev_if {q a b t v} (hq : Evals M σ q (.bool t)) (h : Evals M σ (if t then a else b) v) : Evals M σ (.ifE q (one a) (some (one b))) v := by
  refine ev_step (andV hq (k := fun n v σ => match v with
    | .bool true => Model.block n M σ (one a) | .bool false => Model.block n M σ (one b) | _ => none) ?_)
    fun _ => by rw [eval]; exact next_same fun v _ => by cases v with | bool b => cases b <;> rfl | _ => rfl
  obtain ⟨n, h⟩ := h
  refine ⟨n + 2, fun i hi => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
  have h := h i (by omega)
  cases t <;> exact ev_block h
theorem ev_struct {p fs vs} (h : EvalsL M σ (fs.map (·.2)) vs) : Evals M σ (.struct p fs none) (.data p ((fs.map (·.1)).zip vs)) :=
  ev_step (andL h (k := fun _ (vs, σ) => some (.val (.data p ((fs.map (·.1)).zip vs)) σ)) (.const rfl)) fun _ => by rw [eval]
theorem ev_is {x ps v r} (h : Evals M σ x v) (hr : anyPat v ps = some r) : Evals M σ (.isMatch x ps) (.bool r.isSome) :=
  ev_step (andV h (k := fun _ v σ => (anyPat v ps).bind fun r => some (.val (.bool r.isSome) σ)) (.const (by rw [hr]; rfl))) fun _ => by rw [eval]
theorem ev_match {x as v new e w} (h : Evals M σ x v) (ha : armOf v as = some (new, e)) (he : Evals M (new ++ σ) e w) : Evals M σ (.matchE x as) w := by
  refine ev_step (andV h (k := fun n v σ => (armOf v as).bind fun (new, e) => (eval n M (new ++ σ) e).map (·.leave σ)) ?_) fun _ => by rw [eval]
  obtain ⟨n, he⟩ := he
  exact ⟨n, fun i hi => by have he := he i hi; dsimp only at he ⊢; rw [ha]; dsimp only [Option.bind]; rw [he]; simp [Ctl.leave, Model.pop]⟩
theorem ev_ifLet {p x a b v r w} (h : Evals M σ x v) (hr : Pat.run v p = some r)
    (hw : match r with | some new => Evals M (new ++ σ) a w | none => Evals M σ b w) : Evals M σ (.ifLet p x (one a) (some (one b))) w := by
  refine ev_step (andV h (k := fun n v σ => (Pat.run v p).bind fun
      | some new => (Model.block n M (new ++ σ) (one a)).map (·.leave σ) | none => Model.block n M σ (one b)) ?_)
    fun _ => by rw [eval]; exact next_same fun v _ => congrArg _ (funext fun r => by cases r <;> rfl)
  rw [hr]
  cases r with
  | some new =>
    obtain ⟨n, hw⟩ := hw
    refine ⟨n + 2, fun i hi => ?_⟩
    obtain ⟨i, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
    dsimp only [Option.bind]; rw [ev_block (hw i (by omega))]; simp [Ctl.leave, Model.pop]
  | none =>
    obtain ⟨n, hw⟩ := hw
    refine ⟨n + 2, fun i hi => ?_⟩
    obtain ⟨i, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
    exact ev_block (hw i (by omega))
end

end Leanto.Backend.Rust.Tree
