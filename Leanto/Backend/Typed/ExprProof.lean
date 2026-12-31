import Leanto.Backend.Typed.Expr
import Leanto.Backend.Typed.OpsProof
/-!
# Soundness of `Typed.exForm` and expression helpers

Proves `var_does`, `enum_does`, `str_does`, `is_does`, `tuple_does`, `call_does`, `host_does`,
and `form_does` once for all statically-typed backends (Go, Rust) given per-language leaf `ExprLaws`.
-/
namespace Leanto.Backend.Typed
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data)
open Leanto.Backend.Tree

/-- Soundness of a multi-context recursive expression translator `r : Cx β → Bool → Ty → JE → E.M X`. -/
def Sem.GoodR {E : Eff} {V P β X : Type} [Held V P] {T : ModSpec V P β} (Sm : Sem E T X)
    [Verification.Lang] [JHost] (Wr : Tree.W) (K : Calls) (M : T.Mod)
    (r : Cx β → Bool → Ty → JE → E.M X) : Prop :=
  ∀ c sure, Sm.Good1 Wr K M c (r c sure)

/-- Per-language leaf correctness obligations for `ExprWr`. -/
structure ExprLaws {E : Eff} {V P β X : Type} [Held V P] {T : ModSpec V P β}
    (Sm : Sem E T X) (W : ExprWr E β X)
    (ShrVal : Nat → Nat → V → Prop)
    (Extra : (Cx β → Bool → Ty → JE → E.M X) → Prop)
    [L : Verification.Lang] [LangOps] [JHost]
    (Wr : Tree.W) (K : Calls) (M : T.Mod) : Prop where
  opLaws : OpLaws Sm W.opWr ShrVal Wr K M
  var_ok : ∀ {c s ρ σ x y t w v}, State T.state Wr c ρ σ → Sm.Ok c s →
    c.vars.lookup x = some (y, t) → σ.lookup y = some v → Same Wr t w v →
    Sm.Has M s σ (W.var y) v
  bigNat_ok : ∀ {c s ρ σ i}, State T.state Wr c ρ σ → Sm.Ok c s → 0 ≤ i →
    Sm.Has M s σ (W.big i true) (Held.nat i.toNat)
  bigInt_ok : ∀ {c s ρ σ i}, State T.state Wr c ρ σ → Sm.Ok c s →
    Sm.Has M s σ (W.big i false) (Held.int i)
  charLit_ok : ∀ {c s ρ σ n}, State T.state Wr c ρ σ → Sm.Ok c s → n.isValidChar →
    Sm.Has M s σ (W.charLit n) (Held.chr n)
  strLit_ok : ∀ {c s ρ σ a}, State T.state Wr c ρ σ → Sm.Ok c s →
    Sm.Has M s σ (W.enumWr.strLit a) (Held.str a)
  enumCtor_ok : ∀ {c s ρ σ t d k}, State T.state Wr c ρ σ → Sm.Ok c s →
    Wr.data t = some d → d.shape = .enum → k ∈ d.ctors.map (·.1) →
    Sm.Has M s σ (W.enumWr.enumCtor c d k) (Held.data (Held.ctor (V := V) (P := P) Wr d k) [])
  bool_ok : ∀ {c s ρ σ b}, State T.state Wr c ρ σ → Sm.Ok c s →
    Sm.Has M s σ (W.bool b) (Held.bool b)
  null_ok : ∀ {c s ρ σ t}, State T.state Wr c ρ σ → Sm.Ok c s →
    Sm.Gets M (W.null c t) s σ (Same Wr t .null)
  obj_ok : ∀ {r c sure s ρ σ t fs es w}, Sm.GoodR Wr K M r → State T.state Wr c ρ σ → Sm.Ok c s →
    DEv K ρ (.obj fs es) w → Sm.Gets M (W.obj r c sure t fs es) s σ (Same Wr t w)
  pair_ok : ∀ {c s ρ σ xs vs}, State T.state Wr c ρ σ → Sm.Ok c s →
    vs.length = 2 → Sm.HasL M s σ xs vs → Sm.Has M s σ (W.pair xs) (Held.pair vs)
  spread_ok : ∀ {r c sure s ρ σ t e fs es w}, Sm.GoodR Wr K M r → State T.state Wr c ρ σ → Sm.Ok c s →
    DEv K ρ (.spread e fs es) w → Sm.Gets M (W.spread r c sure t e fs es) s σ (Same Wr t w)
  mem_ok : ∀ {r c sure s ρ σ t e f w}, Sm.GoodR Wr K M r → State T.state Wr c ρ σ → Sm.Ok c s →
    ty c (.mem e f) = some t → DEv K ρ (.mem e f) w →
    Sm.Gets M (W.mem r c sure e f) s σ (Same Wr t w)
  idx_ok : ∀ {r c sure s ρ σ t e i w}, Sm.GoodR Wr K M r → State T.state Wr c ρ σ → Sm.Ok c s →
    ty c (.idx e i) = some t → DEv K ρ (.idx e i) w →
    Sm.Gets M (W.idx r c sure e i) s σ (Same Wr t w)
  isNull_ok : ∀ {r c sure s ρ σ e w}, Sm.GoodR Wr K M r → State T.state Wr c ρ σ → Sm.Ok c s →
    DEv K ρ e w → Sm.Gets M (W.isNull r c sure e) s σ (· = Held.bool w.isNull)
  tag_ok : ∀ {r c sure s ρ σ e k b}, Sm.GoodR Wr K M r → State T.state Wr c ρ σ → Sm.Ok c s →
    Tests K c ρ e k b → Sm.Gets M (W.tag r c sure e k) s σ (· = Held.bool b)
  eqStr_ok : ∀ {s σ t a b x y v v' no}, Held.ok (V := V) (P := P) Wr = true →
    Sm.Has M s σ x v → Sm.Has M s σ y v' → Same Wr t (.str a) v → Same Wr t (.str b) v' →
    Sm.Has M s σ (W.enumWr.eqStr no x y) (Held.bool (decide (a = b) != no))
  cmp_ok : ∀ {r c sure s ρ σ o a b b'}, Sm.GoodR Wr K M r → State T.state Wr c ρ σ → Sm.Ok c s →
    DEv K ρ (.ncmp o a b) (.bool b') → Sm.Gets M (W.cmp r c sure o a b) s σ (· = Held.bool b')
  not_ok : ∀ {r c sure s ρ σ e w}, Sm.GoodR Wr K M r → State T.state Wr c ρ σ → Sm.Ok c s →
    Means K c ρ (.not e) w → Sm.Gets M (W.not r c sure e) s σ (Same Wr boolTy w)
  and_ok : ∀ {r c sure s ρ σ a b w}, Extra r → Sm.GoodR Wr K M r → State T.state Wr c ρ σ → Sm.Ok c s →
    DEv K ρ (.and a b) w →
    Sm.Gets M (E.bind (r c sure boolTy a) fun x => E.bind (r (c.learn true a) false boolTy b) fun y => E.pure (W.andBin x y))
      s σ (Same Wr boolTy w)
  or_ok : ∀ {r c sure s ρ σ a b w}, Extra r → Sm.GoodR Wr K M r → State T.state Wr c ρ σ → Sm.Ok c s →
    DEv K ρ (.or a b) w →
    Sm.Gets M (E.bind (r c sure boolTy a) fun x => E.bind (r (c.learn false a) false boolTy b) fun y => E.pure (W.orBin x y))
      s σ (Same Wr boolTy w)
  cond_ok : ∀ {r c sure s ρ σ t q a b w}, Sm.GoodR Wr K M r → State T.state Wr c ρ σ → Sm.Ok c s →
    DEv K ρ (.cond q a b) w → Sm.Gets M (W.cond r c sure t q a b) s σ (Same Wr t w)
  callFn_ok : ∀ {c s ρ σ f g ts ws xs vs v}, State T.state Wr c ρ σ → Sm.Ok c s →
    Wr.fns.lookup f = some g → ((T.modFns M).find? (T.fnName · == g)).isSome = true →
    Sm.HasL M s σ xs vs → SameL Wr ts ws vs → Gives (T.modCall · M g vs) v →
    Sm.Has M s σ (W.callFn g xs) v
  callHost_ok : ∀ {c s ρ σ f y τ k ts ws xs vs w v}, State T.state Wr c ρ σ → Sm.Ok c s →
    c.vars.lookup f = some (y, τ) → σ.lookup y = some (Held.fn k) →
    Sm.HasL M s σ xs vs → SameL Wr ts ws vs →
    T.modHost M k vs = some v → Same Wr τ.uncurry.2 w v →
    Sm.Has M s σ (W.callHost τ.uncurry.2 y xs) v
  same_fn : ∀ {τ τ' k} {v : V}, Same Wr τ (.fn k τ') v → τ = τ' ∧ v = Held.fn k

/-! ## Standalone expression form proofs -/

section
variable {E : Eff} {V P β X : Type} [Held V P] {T : ModSpec V P β}
variable {Sm : Sem E T X}
variable [L : Verification.Lang] [JHost]
variable {Wr : Tree.W} {K : Calls} {M : T.Mod} {c : Cx β} {ρ : JEnv} {σ : Env V} {s : Sm.Ctx}

theorem var_does {var : String → X}
    (hvar : ∀ {x y t w v}, c.vars.lookup x = some (y, t) → σ.lookup y = some v → Same Wr t w v →
      Sm.Has M s σ (var y) v)
    (hs : State T.state Wr c ρ σ) {x t w} (ht : ty c (.var x) = some t) (hw : DEv K ρ (.var x) w) :
    Sm.Gets M (exVar E var c x) s σ (Same Wr t w) := by
  unfold exVar; split
  · exact Sm.gets_fail
  · rename_i hu
    refine Sm.gets_ofOpt fun ⟨y, t'⟩ hv => ?_
    rw [ty.eq_def] at ht; simp only [hv, Option.map_some, narrow_eq hs.noOpt, Option.some.injEq] at ht; subst ht
    cases hw with | var hw =>
    obtain ⟨v, a, b⟩ := hs.vars _ _ _ _ hv (by simpa using hu) hw
    exact Sm.gets_pure (hvar hv a b) b

omit L [JHost] in
theorem enum_does {W : EnumWr β X}
    (henum : ∀ {t d k}, Wr.data t = some d → d.shape = .enum → k ∈ d.ctors.map (·.1) →
      Sm.Has M s σ (W.enumCtor c d k) (Held.data (Held.ctor (V := V) (P := P) Wr d k) []))
    (hs : State T.state Wr c ρ σ) {t k} :
    Sm.Gets M (exEnum E W c t k) s σ (Same Wr t (.str k)) := by
  unfold exEnum
  refine Sm.gets_ofOpt fun d hd => ?_
  rw [hs.data] at hd
  split
  · rename_i h; simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨fs, h2⟩ := Option.isSome_iff_exists.1 h.2
    have hk := List.mem_map_of_mem (f := (·.1)) (lookup_mem h2)
    have hp : plain d := plain_of hs.ok hd (by rw [h.1]; nofun)
    exact Sm.gets_pure (henum hd h.1 hk) (.enum hd hp h.1 hk)
  · exact Sm.gets_fail

omit L [JHost] in
theorem str_does {W : EnumWr β X}
    (hstr : ∀ {a}, Sm.Has M s σ (W.strLit a) (Held.str a))
    (henum : ∀ {t d k}, Wr.data t = some d → d.shape = .enum → k ∈ d.ctors.map (·.1) →
      Sm.Has M s σ (W.enumCtor c d k) (Held.data (Held.ctor (V := V) (P := P) Wr d k) []))
    (hs : State T.state Wr c ρ σ) {t k} :
    Sm.Gets M (exStr E W c t k) s σ (Same Wr t (.str k)) := by
  unfold exStr; split
  · exact Sm.gets_pure hstr .str
  · exact enum_does henum hs

theorem is_does {W : EnumWr β X} {r : Ty → JE → E.M X}
    (hstr : ∀ {s₁ σ₁ a}, State T.state Wr c ρ σ₁ → Sm.Ok c s₁ → Sm.Has M s₁ σ₁ (W.strLit a) (Held.str a))
    (henum : ∀ {s₁ σ₁ t d k}, State T.state Wr c ρ σ₁ → Sm.Ok c s₁ →
      Wr.data t = some d → d.shape = .enum → k ∈ d.ctors.map (·.1) →
      Sm.Has M s₁ σ₁ (W.enumCtor c d k) (Held.data (Held.ctor (V := V) (P := P) Wr d k) []))
    (heq : ∀ {s₂ σ₂ t a b x y v v' no}, Held.ok (V := V) (P := P) Wr = true →
      Sm.Has M s₂ σ₂ x v → Sm.Has M s₂ σ₂ y v' → Same Wr t (.str a) v → Same Wr t (.str b) v' →
      Sm.Has M s₂ σ₂ (W.eqStr no x y) (Held.bool (decide (a = b) != no)))
    (hr : Sm.Good1 Wr K M c r) (hs : State T.state Wr c ρ σ) (hl : Sm.Ok c s)
    {e k no b} (hw : DEv K ρ (.eqs e k) (.bool b)) :
    Sm.Gets M (exIs E W r c e k no) s σ (· = Held.bool (b != no)) := by
  generalize hj : J.bool b = j at hw
  cases hw with | eqs he =>
  cases hj
  unfold exIs
  refine Sm.gets_ofOpt fun t ht => ?_
  refine Sm.gets_bind (hr t e s ρ σ _ hs hl he) fun x v s₁ σ₁ st1 hx sx => ?_
  obtain ⟨hs₁, hl₁⟩ := Sm.step_state hs hl st1
  have h2 : Sm.Gets M (if W.isAllowsStr then exStr E W c t k else exEnum E W c t k) s₁ σ₁ (Same Wr t (.str k)) := by
    split
    · exact str_does (hstr hs₁ hl₁) (henum hs₁ hl₁) hs₁
    · exact enum_does (henum hs₁ hl₁) hs₁
  refine Sm.gets_bind h2 fun y v' s₂ σ₂ st2 hy sy => ?_
  exact Sm.gets_pure (heq hs₁.ok (Sm.has_step hx st2) hy sx sy) rfl

theorem tuple_does {pair : List X → X} {r : Ty → JE → E.M X}
    (hpair : ∀ {s₁ σ₁ xs vs}, State T.state Wr c ρ σ₁ → Sm.Ok c s₁ →
      vs.length = 2 → Sm.HasL M s₁ σ₁ xs vs → Sm.Has M s₁ σ₁ (pair xs) (Held.pair vs))
    (hr : Sm.Good1 Wr K M c r) (hs : State T.state Wr c ρ σ) (hl : Sm.Ok c s)
    {t es w} (hw : DEv K ρ (.arr es) w) :
    Sm.Gets M (exTuple E pair r c t es) s σ (Same Wr t w) := by
  cases hw with | arr hw =>
  unfold exTuple
  refine Sm.gets_ofOpt fun d hd => ?_
  rw [hs.data] at hd
  split
  · rename_i k ts hsh hc
    have hp : plain d := plain_of hs.ok hd (by rw [hsh]; nofun)
    obtain ⟨_, a, b, hc'⟩ := (Wr.fine hs.ok hd).pair hsh
    refine Sm.getsL_bind (Sm.all_does hr hs hl hw) fun xs vs s₁ σ₁ st1 hx sx => ?_
    obtain ⟨hs₁, hl₁⟩ := Sm.step_state hs hl st1
    have hlen : vs.length = 2 := by
      rw [hc] at hc'; cases hc'; have := sx.length; simp at this; omega
    exact Sm.gets_pure (hpair hs₁ hl₁ hlen hx) (.pair hd hp hsh hc sx)
  · exact Sm.gets_fail

theorem call_does {callFn : String → List X → X} {r : Ty → JE → E.M X}
    (hcall : ∀ {s₁ σ₁ f g ts ws xs vs v}, State T.state Wr c ρ σ₁ → Sm.Ok c s₁ →
      Wr.fns.lookup f = some g → ((T.modFns M).find? (T.fnName · == g)).isSome = true →
      Sm.HasL M s₁ σ₁ xs vs → SameL Wr ts ws vs → Gives (T.modCall · M g vs) v →
      Sm.Has M s₁ σ₁ (callFn g xs) v)
    (hM : World T Wr K M) (hr : Sm.Good1 Wr K M c r) (hs : State T.state Wr c ρ σ) (hl : Sm.Ok c s)
    {f es t w} (ht : ty c (.call f es) = some t) (hw : DEv K ρ (.call f es) w) :
    Sm.Gets M (exCall E callFn r c f es) s σ (Same Wr t w) := by
  cases hw with | call hd hk =>
  unfold exCall
  refine Sm.gets_ofOpt fun g hg => Sm.gets_ofOpt fun ⟨ts, t'⟩ hsig => ?_
  rw [ty.eq_def] at ht; simp only [hsig, Option.map_some, Option.some.injEq] at ht; subst ht
  have e1 : c.fns = Wr.fns := by rw [← hs.w]; rfl
  have e2 : c.sigs = Wr.sigs := by rw [← hs.w]; rfl
  refine Sm.getsL_bind (Sm.all_does hr hs hl hd) fun xs vs s₁ σ₁ st1 hx sx => ?_
  obtain ⟨hs₁, hl₁⟩ := Sm.step_state hs hl st1
  obtain ⟨h3, v, h4, h5⟩ := hM.call _ _ _ _ _ _ _ hk (e1 ▸ hg) (e2 ▸ hsig) sx
  exact Sm.gets_pure (hcall hs₁ hl₁ (e1 ▸ hg) h3 hx sx h4) h5

theorem host_does {callHost : Ty → String → List X → X} {r : Ty → JE → E.M X}
    (hfn : ∀ {τ τ' k} {v : V}, Same Wr τ (.fn k τ') v → τ = τ' ∧ v = Held.fn k)
    (hhost : ∀ {s₁ σ₁ f y τ k ts ws xs vs w v}, State T.state Wr c ρ σ₁ → Sm.Ok c s₁ →
      c.vars.lookup f = some (y, τ) → σ₁.lookup y = some (Held.fn k) →
      Sm.HasL M s₁ σ₁ xs vs → SameL Wr ts ws vs →
      T.modHost M k vs = some v → Same Wr τ.uncurry.2 w v →
      Sm.Has M s₁ σ₁ (callHost τ.uncurry.2 y xs) v)
    (hM : World T Wr K M) (hr : Sm.Good1 Wr K M c r) (hs : State T.state Wr c ρ σ) (hl : Sm.Ok c s)
    {f u es t w} (ht : ty c (.host (.var f) u es) = some t) (hw : DEv K ρ (.host (.var f) u es) w) :
    Sm.Gets M (exHost E callHost r c f es) s σ (Same Wr t w) := by
  cases hw with | host hf hd hh _ =>
  unfold exHost; split
  · exact Sm.gets_fail
  · rename_i hu
    refine Sm.gets_ofOpt fun ⟨y, τ⟩ hv => ?_
    have hv' : ty c (.var f) = some τ := by rw [ty.eq_def]; simp only [hv, Option.map_some, narrow_eq hs.noOpt]
    rw [ty.eq_def] at ht; simp only [hv', Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at ht; subst ht
    cases hf with | var hf =>
    obtain ⟨v0, _, b0⟩ := hs.vars _ _ _ _ hv (by simpa using hu) hf
    obtain ⟨rfl, _⟩ := hfn b0
    refine Sm.getsL_bind (Sm.all_does hr hs hl hd) fun xs vs s₁ σ₁ st1 hx sx => ?_
    obtain ⟨hs₁, hl₁⟩ := Sm.step_state hs hl st1
    obtain ⟨v1, a1, b1⟩ := hs₁.vars _ _ _ _ hv (by simpa using hu) hf
    obtain ⟨_, rfl⟩ := hfn b1
    obtain ⟨v, h3, h4⟩ := hM.host _ _ _ _ _ hh sx
    exact Sm.gets_pure (hhost hs₁ hl₁ hv a1 hx sx h3 h4) h4

end

/-! ## All expression forms (`form_does`) -/

section
variable {E : Eff} {V P β X : Type} [Held V P] {T : ModSpec V P β}
variable {Sm : Sem E T X} {W : ExprWr E β X}
variable {ShrVal : Nat → Nat → V → Prop} {Extra : (Cx β → Bool → Ty → JE → E.M X) → Prop}
variable [L : Verification.Lang] [LangOps] [JHost]
variable {Wr : Tree.W} {K : Calls} {M : T.Mod} {r : Cx β → Bool → Ty → JE → E.M X}
variable {c : Cx β} {sure : Bool} {ρ : JEnv} {σ : Env V} {s : Sm.Ctx}

/-- **Every `JE` expression translated by `Typed.exForm` evaluates to the same value.** -/
theorem form_does (hM : World T Wr K M) (hL : ExprLaws Sm W ShrVal Extra Wr K M)
    (hE : Extra r) (hr : Sm.GoodR Wr K M r) (hs : State T.state Wr c ρ σ) (hl : Sm.Ok c s)
    {t e w} (ht : loose e = true ∨ ty c e = some t) (hw : Means K c ρ e w) :
    Sm.Gets M (exForm E W r c sure t e) s σ (Same Wr t w) := by
  have dev : (∀ e0 k, e ≠ .eqs (.mem e0 "tag") k) → (∀ e', e ≠ .not e') → DEv K ρ e w := by
    intro h1 h2
    rcases hw with hw | ⟨_, _, _, e, _⟩ | ⟨_, _, _, e, _⟩
    · exact hw
    · exact absurd e (h1 _ _)
    · exact absurd e (h2 _)
  have hty : loose e = false → ty c e = some t := fun h => by
    rcases ht with h' | h'; rw [h] at h'; cases h'; exact h'
  have bl : ∀ {p : E.M X} {b}, w = .bool b → t = boolTy →
      Sm.Gets M p s σ (· = Held.bool b) → Sm.Gets M p s σ (Same Wr t w) := by
    rintro p b rfl rfl h; exact Sm.gets_imp h fun _ e' => e' ▸ .bool
  unfold exForm; split
  · exact var_does (hL.var_ok hs hl) hs (hty rfl) (dev nofun nofun)
  · rename_i i nat
    have hw := dev nofun nofun
    split
    · exact Sm.gets_fail
    · rename_i hn
      have := hty rfl; rw [ty.eq_def] at this; simp only [Option.some.injEq] at this; subst this
      cases hw
      cases nat
      · exact Sm.gets_pure (hL.bigInt_ok hs hl) (by simp only [Bool.false_eq_true, ite_false, ← hL.opLaws.jint_eq]; exact .int)
      · simp at hn
        exact Sm.gets_pure (hL.bigNat_ok hs hl hn) (by simp only [ite_true, ← hL.opLaws.jnat_eq]; exact .nat)
  · rename_i n char
    have hw := dev nofun nofun
    split
    · rename_i hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      have := hty rfl; rw [ty.eq_def] at this; simp only [Option.some.injEq] at this; subst this
      cases hw
      exact Sm.gets_pure (hL.charLit_ok hs hl hv.2) (.chr hv.2)
    · exact Sm.gets_fail
  · cases dev nofun nofun
    exact str_does (hL.strLit_ok hs hl) (hL.enumCtor_ok hs hl) hs
  · rename_i b
    have := hty rfl; rw [ty.eq_def] at this; simp only [Option.some.injEq] at this; subst this
    cases dev nofun nofun
    exact Sm.gets_pure (hL.bool_ok hs hl) .bool
  · cases dev nofun nofun
    exact hL.null_ok hs hl
  · exact hL.obj_ok hr hs hl (dev nofun nofun)
  · exact tuple_does (fun hs' hl' hlen hx => hL.pair_ok hs' hl' hlen hx) (hr c sure) hs hl (dev nofun nofun)
  · exact hL.spread_ok hr hs hl (dev nofun nofun)
  · exact hL.mem_ok hr hs hl (hty rfl) (dev nofun nofun)
  · exact hL.idx_ok hr hs hl (hty rfl) (dev nofun nofun)
  · have := hty rfl; rw [ty.eq_def] at this; simp only [Option.some.injEq] at this
    cases dev nofun nofun with | isNull h =>
    exact bl rfl this.symm (hL.isNull_ok hr hs hl h)
  · have := hty rfl; rw [ty.eq_def] at this; simp only [Option.some.injEq] at this
    rcases hw with hw | ⟨_, _, b, e, hT, rfl⟩ | ⟨_, _, _, e, _⟩
    · have hw' := hw
      cases hw' with | eqs => exact bl rfl this.symm (hL.tag_ok hr hs hl (.tag hw))
    · cases e; exact bl rfl this.symm (hL.tag_ok hr hs hl hT)
    · cases e
  · rename_i hne
    have := hty rfl; rw [ty.eq_def] at this; simp only [Option.some.injEq] at this
    have hw := dev (fun e0 k e => by cases e; exact hne _ rfl) nofun
    have hw' := hw
    cases hw' with | eqs =>
    have his := is_does (fun hs' hl' => hL.strLit_ok hs' hl')
      (fun hs' hl' hd hsh hk => hL.enumCtor_ok hs' hl' hd hsh hk)
      (fun hok hx hy sx sy => hL.eqStr_ok hok hx hy sx sy) (hr c sure) hs hl (no := false) hw
    exact bl rfl this.symm (by simpa using his)
  · have := hty rfl; rw [ty.eq_def] at this; simp only [Option.some.injEq] at this
    have hw := dev nofun nofun
    have hw' := hw
    cases hw' with | ncmp =>
    exact bl rfl this.symm (hL.cmp_ok hr hs hl hw)
  · have := hty rfl; rw [ty.eq_def] at this; simp only [Option.some.injEq] at this; subst this
    exact hL.not_ok hr hs hl hw
  · have := hty rfl; rw [ty.eq_def] at this; simp only [Option.some.injEq] at this; subst this
    exact hL.and_ok hE hr hs hl (dev nofun nofun)
  · have := hty rfl; rw [ty.eq_def] at this; simp only [Option.some.injEq] at this; subst this
    exact hL.or_ok hE hr hs hl (dev nofun nofun)
  · exact hL.cond_ok hr hs hl (dev nofun nofun)
  · exact call_does (fun hs' hl' hg hf hx sx hG => hL.callFn_ok hs' hl' hg hf hx sx hG)
      hM (hr c sure) hs hl (hty rfl) (dev nofun nofun)
  · exact host_does hL.same_fn (fun hs' hl' hv ha hx sx hh hS => hL.callHost_ok hs' hl' hv ha hx sx hh hS)
      hM (hr c sure) hs hl (hty rfl) (dev nofun nofun)
  · exact Sm.gets_fail
  · exact op_does hL.opLaws (hr c sure) hs hl ht (dev nofun nofun)

end
end Leanto.Backend.Typed
