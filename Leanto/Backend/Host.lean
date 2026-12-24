import Leanto.Backend.File
/-!
# What the host's functions are taken for

For every language that says how it holds a value of the proved tree (`S`, and `SL` of several). `HostFns`: the functions that the
host passes in give what the theorem about a file takes them to give. `hosts`: then the proofs of the tree may take them so too.
-/
namespace Leanto.Backend.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS

/-- How a language holds values: one, several, and whether what it holds has no function in it. -/
structure Holds (Val : Type) where
  one : Ty → J → Val → Prop
  all : List Ty → List J → List Val → Prop
  isData : Val → Bool
variable {Val : Type} [Lang]

/-- `u` is how the language holds the core value `v` of type `τ`. -/
def IsHeld [JHost] (D : Types) (S : Holds Val) (τ : Ty) (v : V) (u : Val) : Prop := ∃ w, Rep D τ v w ∧ S.one τ w u
def AreHeld [JHost] (D : Types) (S : Holds Val) (ts : List Ty) (vs : List V) (us : List Val) : Prop := ∃ ws, RepL D ts vs ws ∧ S.all ts ws us

/-- The host's functions are what the theorem takes them for: where the oracle's `k` answers, the language can hold the arguments,
and `h k`, given them, returns the answer. (Of the types that `k` takes: see `HostOK`.) -/
def HostFns [JHost] [Oracle] (D : Types) (S : Holds Val) (h : Nat → List Val → Option Val) : Prop :=
  ∀ (k : Nat) (ts : List Ty) (r : Ty) (vs : List V) (v : V) (ws : List J), (JHost.ty k).apply ts = some r → r.isFn = false → RepL D ts vs ws → Oracle.ext k vs = some v →
    (∃ us, S.all ts ws us) ∧ ∀ us, S.all ts ws us → ∃ u, h k us = some u ∧ S.isData u = true ∧ IsHeld D S r v u
/-- With no host functions there is nothing to ask. -/
theorem HostFns.none [JHost] (D : Types) (S : Holds Val) (h) : @HostFns _ _ _ ⟨fun _ _ => Option.none⟩ D S h := by
  intro _ _ _ _ _ _ _ _ _ e; cases e
omit [Lang] in
theorem uncurry_apply : ∀ {t : Ty} {ts r}, t.apply ts = some r → r.isFn = false → t.uncurry = (ts, r)
  | t, [], r, h, hr => by
    simp only [Ty.apply, Option.some.injEq] at h; subst h
    cases t <;> first | rfl | cases hr
  | .fn a r', b :: ts, r, h, hr => by
    simp only [Ty.apply] at h; split at h
    · rename_i e; subst e; simp only [Ty.uncurry, uncurry_apply h hr]
    · cases h
  | .nat, _ :: _, _, h, _ | .int, _ :: _, _, h, _ | .str, _ :: _, _, h, _ | .char, _ :: _, _, h, _ | .u _, _ :: _, _, h, _ | .arr _, _ :: _, _, h, _ | .data _, _ :: _, _, h, _ => by cases h

/-- Callbacks give what the host's functions do. -/
def Hosted [JHost] (S : Holds Val) (h : Nat → List Val → Option Val) : Prop :=
  ∀ k τ ws w vs, JHost.host k τ ws = some w → S.all τ.uncurry.1 ws vs → ∃ v, h k vs = some v ∧ S.one τ.uncurry.2 w v
/-- There is something that the callbacks of the proved tree give that is both what the oracle's do and what the host's do. -/
theorem hosts [J0 : JHost] [Oracle] {D : Types} {S : Holds Val} {h : Nat → List Val → Option Val} (unique : ∀ {t w w' u}, S.one t w u → S.one t w' u → S.isData u = true → w = w')
    (hh : HostFns D S h) : ∃ host, @Hosted _ ⟨J0.ty, host⟩ S h ∧ @ToJS.HostOK _ ⟨J0.ty, host⟩ _ D := by
  classical
  -- `w` is what the host's `k` returns at `ws`, for the oracle and for the language
  let Ans (k : Nat) (τ : Ty) (ws : List J) (w : J) : Prop :=
    (∀ ts r vs v, (J0.ty k).apply ts = some r → r.isFn = false → RepL D ts vs ws → Oracle.ext k vs = some v → Rep D r v w) ∧
    ∀ us, S.all τ.uncurry.1 ws us → ∃ u, h k us = some u ∧ S.one τ.uncurry.2 w u
  refine ⟨fun k τ ws => if e : ∃ w, Ans k τ ws w then some e.choose else none, ?_, ?_⟩
  · intro k τ ws w vs e s
    change (if e : ∃ w, Ans k τ ws w then some e.choose else none) = some w at e
    split at e
    · rename_i e'; cases e; exact e'.choose_spec.2 vs s
    · cases e
  · letI J1 : JHost := ⟨J0.ty, fun k τ ws => if e : ∃ w, Ans k τ ws w then some e.choose else none⟩
    intro k ts r vs ws v ha hf hr he
    have hr := RepL.types (J := J1) (J' := J0) rfl hr
    obtain ⟨⟨us, s⟩, H⟩ := hh k ts r vs v ws ha hf hr he
    obtain ⟨u, hu, hd, w, hw, sw⟩ := H us s
    have un : (J0.ty k).uncurry = (ts, r) := uncurry_apply ha hf
    have e' : ∃ w, Ans k (J0.ty k) ws w := by
      refine ⟨w, fun ts' r' vs' v' ha' hf' hr' he' => ?_, fun us' s' => ?_⟩
      · have e := un.symm.trans (uncurry_apply ha' hf'); cases e
        obtain ⟨u', hu', _, w', hw', sw'⟩ := (hh k ts r vs' v' ws ha' hf' hr' he').2 us s
        rw [hu] at hu'; cases hu'
        rw [unique sw sw' hd]; exact hw'
      · have s' : S.all (J0.ty k).uncurry.1 ws us' := s'
        rw [un] at s'
        show ∃ u, h k us' = some u ∧ S.one (J0.ty k).uncurry.2 w u
        rw [un]
        obtain ⟨u', hu', _, w', hw', sw'⟩ := H us' s'
        rw [@Rep.unique _ J0 _ _ _ _ _ hw hw']; exact ⟨u', hu', sw'⟩
    exact ⟨e'.choose, dite_eq_left e', Rep.types (J := J0) (J' := J1) rfl (e'.choose_spec.1 ts r vs v ha hf hr he)⟩

end Leanto.Backend.Tree
