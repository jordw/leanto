import Leanto.Verification.JS
/-!
# Code by how deep its calls go

`JEv` and `JSs` (JS.lean) run the functions that code calls. Here the meaning of a call is a parameter, `K`, and `Depth P d`
is what calls that go `d` deep give. All that code does, it does at some depth (`JEv.deep`): so what is proved of a function's
body can take as given what the functions that it calls do.
-/
namespace Leanto.Verification
open Leanto.Core

abbrev Calls := String → List J → J → Prop

mutual
inductive DEv [Lang] [JHost] (K : Calls) : JEnv → JE → J → Prop where
  | var {ρ x w} : ρ.lookup x = some w → DEv K ρ (.var x) w
  | big {ρ i nat} : DEv K ρ (.big i nat) (if nat then Lang.nat i.toNat else Lang.int i)
  | num {ρ n c} : DEv K ρ (.num n c) (.num n)
  | ncmp {ρ o a b m n} : DEv K ρ a (.num m) → DEv K ρ b (.num n) → DEv K ρ (.ncmp o a b) (.bool (o.run m n))
  | str {ρ s} : DEv K ρ (.str s) (.str s)
  | bool {ρ b} : DEv K ρ (.bool b) (.bool b)
  | null {ρ} : DEv K ρ .null .null
  | obj {ρ fs es ws} : DEvs K ρ es ws → DEv K ρ (.obj fs es) (.obj (fs.zip ws))
  | arr {ρ es ws} : DEvs K ρ es ws → DEv K ρ (.arr es) (.arr ws)
  | spread {ρ e o fs es ws} : DEv K ρ e (.obj o) → Has o fs → DEvs K ρ es ws → DEv K ρ (.spread e fs es) (.obj (override o (fs.zip ws)))
  | mem {ρ e o f w} : DEv K ρ e (.obj o) → o.lookup f = some w → DEv K ρ (.mem e f) w
  | idx {ρ e xs i w} : DEv K ρ e (.arr xs) → xs[i]? = some w → DEv K ρ (.idx e i) w
  | isNull {ρ e w} : DEv K ρ e w → DEv K ρ (.isNull e) (.bool w.isNull)
  | eqs {ρ e t s} : DEv K ρ e (.str t) → DEv K ρ (.eqs e s) (.bool (decide (t = s)))
  | not {ρ e b} : DEv K ρ e (.bool b) → DEv K ρ (.not e) (.bool !b)
  | andF {ρ a b} : DEv K ρ a (.bool false) → DEv K ρ (.and a b) (.bool false)
  | andT {ρ a b w} : DEv K ρ a (.bool true) → DEv K ρ b w → DEv K ρ (.and a b) w
  | orT {ρ a b} : DEv K ρ a (.bool true) → DEv K ρ (.or a b) (.bool true)
  | orF {ρ a b w} : DEv K ρ a (.bool false) → DEv K ρ b w → DEv K ρ (.or a b) w
  | cond {ρ c a b t w} : DEv K ρ c (.bool t) → DEv K ρ (if t then a else b) w → DEv K ρ (.cond c a b) w
  | call {ρ f es ws w} : DEvs K ρ es ws → K f ws w → DEv K ρ (.call f es) w
  | prim {ρ o es ws w} : DEvs K ρ es ws → Lang.op o ws = some w → DEv K ρ (.prim o es) w
  | host {ρ f r es k τ ws w D v} : DEv K ρ f (.fn k τ) → DEvs K ρ es ws → JHost.host k τ ws = some w → Rep D r v w → DEv K ρ (.host f r es) w
inductive DEvs [Lang] [JHost] (K : Calls) : JEnv → List JE → List J → Prop where
  | nil {ρ} : DEvs K ρ [] []
  | cons {ρ e es w ws} : DEv K ρ e w → DEvs K ρ es ws → DEvs K ρ (e :: es) (w :: ws)
end
mutual
inductive DSs [Lang] [JHost] (K : Calls) : JEnv → List JS → Out → Prop where
  | nil {ρ} : DSs K ρ [] (.next ρ)
  | const {ρ x t e w ss o} : DEv K ρ e w → DSs K ((x, w) :: ρ) ss o → DSs K ρ (.const x t e :: ss) o
  | decl {ρ x t ss o} : DSs K ((x, .undef) :: ρ) ss o → DSs K ρ (.decl x t :: ss) o
  | set {ρ x e w ss o} : DEv K ρ e w → DSs K (ρ.set x w) ss o → DSs K ρ (.set x e :: ss) o
  | ret {ρ e w ss} : DEv K ρ e w → DSs K ρ (.ret e :: ss) (.ret w)
  | cont {ρ ss} : DSs K ρ (.cont :: ss) (.cont ρ)
  | subRet {ρ s b w ss} : DSel K ρ s b → DSs K ρ b (.ret w) → DSs K ρ (s :: ss) (.ret w)
  | subCont {ρ s b ρ' ss} : DSel K ρ s b → DSs K ρ b (.cont ρ') → DSs K ρ (s :: ss) (.cont (pop ρ ρ'))
  | subNext {ρ s b ρ' ss o} : DSel K ρ s b → DSs K ρ b (.next ρ') → DSs K (pop ρ ρ') ss o → DSs K ρ (s :: ss) o
inductive DSel [Lang] [JHost] (K : Calls) : JEnv → JS → List JS → Prop where
  | block {ρ b} : DSel K ρ (.block b) b
  | ifS {ρ c t a b} : DEv K ρ c (.bool t) → DSel K ρ (.ifS c a b) (if t then a else b)
  | switch {ρ k s cs d} : DEv K ρ k (.str s) → DSel K ρ (.switch k cs d) ((cs.lookup s).getD d)
end
inductive DLoop [Lang] [JHost] (K : Calls) : JEnv → List JS → J → Prop where
  | done {ρ b w} : DSs K ρ b (.ret w) → DLoop K ρ b w
  | again {ρ b ρ' w} : DSs K ρ b (.cont ρ') → DLoop K (pop ρ ρ') b w → DLoop K ρ b w

variable [Lang] [JHost] {K K' : Calls} {P : JProg}

/-- What the function `fn` gives, whose calls give `K`. -/
def DRuns (K : Calls) (fn : JFn) (ws : List J) (w : J) : Prop :=
  fn.params.length = ws.length ∧ if fn.loop then DLoop K (fn.params.zip ws) fn.body w else DSs K (fn.params.zip ws) fn.body (.ret w)
/-- What calls give that go `d` deep. -/
def Depth (P : JProg) : Nat → Calls
  | 0 => fun _ _ _ => False
  | d + 1 => fun f ws w => ∃ fn, P.lookup f = some fn ∧ DRuns (Depth P d) fn ws w

/-! ## Deeper calls give no less -/

mutual
theorem DEv.mono (h : ∀ f ws w, K f ws w → K' f ws w) {ρ e w} : DEv K ρ e w → DEv K' ρ e w
  | .var a => .var a | .big => .big | .num => .num | .str => .str | .bool => .bool | .null => .null
  | .ncmp a b => .ncmp (a.mono h) (b.mono h)
  | .obj a => .obj (a.mono h) | .arr a => .arr (a.mono h)
  | .spread a b c => .spread (a.mono h) b (c.mono h)
  | .mem a b => .mem (a.mono h) b | .idx a b => .idx (a.mono h) b
  | .isNull a => .isNull (a.mono h) | .eqs a => .eqs (a.mono h) | .not a => .not (a.mono h)
  | .andF a => .andF (a.mono h) | .andT a b => .andT (a.mono h) (b.mono h)
  | .orT a => .orT (a.mono h) | .orF a b => .orF (a.mono h) (b.mono h)
  | .cond a b => .cond (a.mono h) (b.mono h)
  | .call a b => .call (a.mono h) (h _ _ _ b)
  | .prim a b => .prim (a.mono h) b
  | .host a b c d => .host (a.mono h) (b.mono h) c d
theorem DEvs.mono (h : ∀ f ws w, K f ws w → K' f ws w) {ρ es ws} : DEvs K ρ es ws → DEvs K' ρ es ws
  | .nil => .nil
  | .cons a b => .cons (a.mono h) (b.mono h)
end
mutual
theorem DSs.mono (h : ∀ f ws w, K f ws w → K' f ws w) {ρ ss o} : DSs K ρ ss o → DSs K' ρ ss o
  | .nil => .nil
  | .const a b => .const (a.mono h) (b.mono h)
  | .decl a => .decl (a.mono h)
  | .set a b => .set (a.mono h) (b.mono h)
  | .ret a => .ret (a.mono h)
  | .cont => .cont
  | .subRet a b => .subRet (a.mono h) (b.mono h)
  | .subCont a b => .subCont (a.mono h) (b.mono h)
  | .subNext a b c => .subNext (a.mono h) (b.mono h) (c.mono h)
theorem DSel.mono (h : ∀ f ws w, K f ws w → K' f ws w) {ρ s b} : DSel K ρ s b → DSel K' ρ s b
  | .block => .block
  | .ifS a => .ifS (a.mono h)
  | .switch a => .switch (a.mono h)
end
theorem DLoop.mono (h : ∀ f ws w, K f ws w → K' f ws w) {ρ b w} : DLoop K ρ b w → DLoop K' ρ b w
  | .done a => .done (a.mono h)
  | .again a b => .again (a.mono h) (b.mono h)
theorem Depth.succ (P : JProg) : ∀ d f ws w, Depth P d f ws w → Depth P (d + 1) f ws w
  | 0, _, _, _, h => h.elim
  | d + 1, _, _, _, ⟨fn, hf, hl, h⟩ => ⟨fn, hf, hl, by
    split
    · rename_i e; rw [ite_eq_left e] at h; exact h.mono (Depth.succ P d)
    · rename_i e; rw [ite_eq_right e] at h; exact h.mono (Depth.succ P d)⟩
theorem Depth.le (P : JProg) {d d' : Nat} (hd : d ≤ d') : ∀ f ws w, Depth P d f ws w → Depth P d' f ws w := by
  induction hd with | refl => exact fun _ _ _ h => h | step _ ih => exact fun f ws w h => Depth.succ P _ f ws w (ih f ws w h)

/-! ## All that code does, it does at some depth -/

/-- Something that holds at some depth, and then at every greater one. -/
def Deep (p : Nat → Prop) : Prop := ∃ d, ∀ d', d ≤ d' → p d'
omit [Lang] [JHost] in
theorem Deep.one {p : Nat → Prop} (h : ∀ d, p d) : Deep p := ⟨0, fun d _ => h d⟩
omit [Lang] [JHost] in
theorem Deep.map {p q : Nat → Prop} (h : ∀ d, p d → q d) (a : Deep p) : Deep q := a.imp fun _ a d hd => h d (a d hd)
omit [Lang] [JHost] in
theorem Deep.two {p q r : Nat → Prop} (h : ∀ d, p d → q d → r d) (a : Deep p) (b : Deep q) : Deep r := by
  obtain ⟨m, a⟩ := a; obtain ⟨n, b⟩ := b
  exact ⟨max m n, fun d hd => h d (a d (by omega)) (b d (by omega))⟩
theorem Deep.call {f fn ws w} (hf : P.lookup f = some fn) (h : Deep fun d => DRuns (Depth P d) fn ws w) : Deep fun d => Depth P d f ws w := by
  obtain ⟨d, h⟩ := h
  refine ⟨d + 1, fun d' hd => ?_⟩
  obtain ⟨d', rfl⟩ : ∃ k, d' = k + 1 := ⟨d' - 1, by omega⟩
  exact ⟨fn, hf, h d' (by omega)⟩

mutual
theorem JEv.deep {ρ e w} : JEv P ρ e w → Deep fun d => DEv (Depth P d) ρ e w
  | .var a => .one fun _ => .var a | .big => .one fun _ => .big | .num => .one fun _ => .num | .str => .one fun _ => .str
  | .bool => .one fun _ => .bool | .null => .one fun _ => .null
  | .ncmp a b => .two (fun _ => .ncmp) a.deep b.deep
  | .obj a => a.deep.map fun _ => .obj | .arr a => a.deep.map fun _ => .arr
  | .spread a b c => .two (fun _ a c => .spread a b c) a.deep c.deep
  | .mem a b => a.deep.map fun _ a => .mem a b | .idx a b => a.deep.map fun _ a => .idx a b
  | .isNull a => a.deep.map fun _ => .isNull | .eqs a => a.deep.map fun _ => .eqs | .not a => a.deep.map fun _ => .not
  | .andF a => a.deep.map fun _ => .andF | .andT a b => .two (fun _ => .andT) a.deep b.deep
  | .orT a => a.deep.map fun _ => .orT | .orF a b => .two (fun _ => .orF) a.deep b.deep
  | .cond a b => .two (fun _ => .cond) a.deep b.deep
  | .call a b c d e => .two (fun _ => .call) a.deep (.call b (e.deep.map fun _ e => ⟨c, by rw [d]; exact e⟩))
  | .callLoop a b c d e => .two (fun _ => .call) a.deep (.call b (e.deep.map fun _ e => ⟨c, by rw [d]; exact e⟩))
  | .prim a b => a.deep.map fun _ a => .prim a b
  | .host a b c d => .two (fun _ a b => .host a b c d) a.deep b.deep
theorem JEvs.deep {ρ es ws} : JEvs P ρ es ws → Deep fun d => DEvs (Depth P d) ρ es ws
  | .nil => .one fun _ => .nil
  | .cons a b => .two (fun _ => .cons) a.deep b.deep
theorem JSs.deep {ρ ss o} : JSs P ρ ss o → Deep fun d => DSs (Depth P d) ρ ss o
  | .nil => .one fun _ => .nil
  | .const a b => .two (fun _ => .const) a.deep b.deep
  | .decl a => a.deep.map fun _ => .decl
  | .set a b => .two (fun _ => .set) a.deep b.deep
  | .ret a => a.deep.map fun _ => .ret
  | .cont => .one fun _ => .cont
  | .subRet a b => .two (fun _ => .subRet) a.deep b.deep
  | .subCont a b => .two (fun _ => .subCont) a.deep b.deep
  | .subNext a b c => .two (fun _ ab c => .subNext ab.1 ab.2 c) (.two (fun _ => And.intro) a.deep b.deep) c.deep
theorem Sel.deep {ρ s b} : Sel P ρ s b → Deep fun d => DSel (Depth P d) ρ s b
  | .block => .one fun _ => .block
  | .ifS a => a.deep.map fun _ => .ifS
  | .switch a => a.deep.map fun _ => .switch
theorem Loop.deep {ρ b w} : Loop P ρ b w → Deep fun d => DLoop (Depth P d) ρ b w
  | .done a => a.deep.map fun _ => .done
  | .again a b => .two (fun _ => .again) a.deep b.deep
end

end Leanto.Verification
