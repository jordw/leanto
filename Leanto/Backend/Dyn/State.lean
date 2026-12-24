import Leanto.Backend.Dyn.Tree
import Leanto.Backend.Dyn.Gives
/-!
# What is known where an expression is

`State`: the variables of the proved tree and of the code hold the same values, and what a `Cx` says of the constructors of values is
so. `learn` keeps it, and `narrow_ok`: what an option holds, where it is known not to be `null`.
-/
namespace Leanto.Backend.Dyn.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Check.Read hiding Lang
open Leanto.Backend.Tree Leanto.Backend.Dyn

def Cx.w (c : Cx) : W := ⟨c.types, c.field, c.variant, c.word, c.fns, c.sigs⟩

variable [Verification.Lang] [JHost] [Hold]
/-- What the proofs of Known.lean ask of values. -/
def Typed (W : W) (t : Ty) (w : J) : Prop := ∃ v, Same W t w v
/-- `R`: the names that mean something else, which no variable has. -/
structure State (W : W) (R : String → Prop) (c : Cx) (ρ : JEnv) (σ : Env) : Prop where
  w : c.w = W
  ok : W.okTypes = true
  clear : ∀ y, R y → σ.lookup y = none
  vars : ∀ x y t w, c.vars.lookup x = some (y, t) → c.unset.contains x = false → ρ.lookup x = some w → ∃ v, σ.lookup y = some v ∧ Same W t w v
  knows : Knows (Typed W) c ρ

variable {W : W} {R : String → Prop} {K : Calls} {c : Cx} {ρ : JEnv} {σ : Env} {t : Ty} {d : Data} {e : JE} {w : J} {v : Val}

omit [Verification.Lang] [JHost] [Hold] in
theorem data_w (h : c.w = W) (t : Ty) : c.data t = W.data t := by rw [← h]; cases t <;> rfl
omit [Lang] [JHost] in
theorem State.data (hs : State W R c ρ σ) (t : Ty) : c.data t = W.data t := data_w hs.w t

omit [Verification.Lang] [JHost] [Hold] in
theorem plain_kind {W : Dyn.W} (hW : W.okTypes = true) (hd : W.data t = some d) (h1 : d.shape ≠ .nul) (h2 : d.shape ≠ .opt) : plain d := by
  have F := W.fine hW hd
  exact ⟨fun e => (F.opt.1 e).1.elim h1 h2, fun e => h1 (F.list e).1, fun e => h1 (F.map e)⟩
omit [Verification.Lang] [JHost] [Hold] in
theorem opt_kind {W : Dyn.W} (hW : W.okTypes = true) (hd : W.data t = some d) (hs : d.shape = .opt) : d.kind = .opt := by
  have F := W.fine hW hd
  refine F.opt.2 ⟨.inr hs, fun e => ?_, fun e => ?_⟩
  · have := (F.list e).1; rw [hs] at this; cases this
  · have := F.map e; rw [hs] at this; cases this
omit [Verification.Lang] [JHost] in
/-- What has a tag is of a type that has them. -/
theorem same_tag (hW : W.okTypes = true) (h : Same W t w v) (hd : W.data t = some d) {o s} (hw : w = .obj o) (ho : o.lookup "tag" = some s) (hs : d.shape ≠ .opt) :
    d.shape = .union ∧ ∃ k ∈ d.ctors.map (·.1), s = .str k := by
  have F := W.fine hW hd
  have none_of : ∀ {k fs} {js : List J}, (k, fs) ∈ d.ctors → ((fs.map (·.1)).zip js).lookup "tag" = none := fun hm => zip_none (F.names _ _ hm).2.2
  cases e : d.shape with
  | opt => exact absurd e hs
  | nul =>
    exfalso
    by_cases hk : d.kind = .list
    · rcases same_list hW h hd hk with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, rfl, _⟩
      · cases hw
      · cases hw; simp [List.lookup] at ho
    · rcases same_boxed hW h hd ⟨e, hk⟩ with ⟨rfl, _⟩ | ⟨_, k, _, _, _, hc, rfl, _⟩
      · cases hw
      · cases hw; rw [none_of (k := k) (by rw [hc]; simp)] at ho; cases ho
  | bool => obtain ⟨_, e', _⟩ := same_bool hW (F.bool.2 e ▸ h); rw [e'] at hw; cases hw
  | pair => obtain ⟨_, _, _, _, _, _, _, rfl, _⟩ := same_pair hW h hd e; cases hw
  | enum => obtain ⟨_, _, rfl, _⟩ := same_enum hW h hd e; cases hw
  | struct => obtain ⟨k, _, _, _, hc, _, rfl, _⟩ := same_struct hW h hd e; cases hw; rw [none_of (k := k) (by rw [hc]; simp)] at ho; cases ho
  | union =>
    obtain ⟨k, fs, _, _, hl, _, rfl, _⟩ := same_union hW h hd e
    cases hw; simp [List.lookup] at ho
    exact ⟨rfl, k, List.mem_map_of_mem (f := (·.1)) (lookup_mem hl), ho.symm⟩

omit [Verification.Lang] [JHost] in
theorem same_kinds (hW : W.okTypes = true) : Kinds W.data (Typed W) where
  tag := by
    intro t w d o s ⟨v, h⟩ hd hw ho
    have F := W.fine hW hd
    by_cases hs : d.shape = .opt
    · refine .inr ⟨hs, ?_, ?_⟩
      · exact opt_kind hW hd hs
      · obtain ⟨k, f, u, hc, hn⟩ := F.bare hs
        rintro k' rfl
        rcases same_opt hW h hd hs hc with ⟨rfl, _⟩ | ⟨_, h⟩
        · cases hw
        · rw [hc]; simp only [List.head?_cons, Option.map_some, ne_eq, Option.some.injEq]
          rintro rfl
          -- the option's value is of a type with a tag, whose constructors have other names
          cases hu : W.data u with
          | none => cases h <;> first | (cases hw; done) | simp_all
          | some d' =>
            have hs' : d'.shape ≠ .opt := fun e => by rw [(nullable_iff hu).2 (.inr e)] at hn; cases hn
            obtain ⟨_, k, hk, e⟩ := same_tag hW h hu hw ho hs'
            cases e; exact (W.fine hW hu).user hs' hk
    · obtain ⟨h1, _⟩ := same_tag hW h hd hw ho hs
      exact .inl ⟨plain_kind hW hd (by rw [h1]; decide) hs, h1⟩
  one := by
    intro t w d ⟨v, h⟩ hd ht
    have F := W.fine hW hd
    rcases ht with hk | ⟨hp, hs⟩
    · -- `null`, or not
      obtain ⟨n, k, fs, hc⟩ : ∃ n k fs, d.ctors = [(n, []), (k, fs)] := by
        rcases (F.opt.1 hk).1 with e | e
        · exact F.boxed e (F.opt.1 hk).2.1
        · obtain ⟨_, _, _, h, _⟩ := F.bare e; exact ⟨_, _, _, h⟩
      have hn : n ≠ k := by have := F.ctors; rw [hc] at this; simpa using this
      simp only [hc, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, Is, ite_eq_left hk, List.head?_cons, Option.map_some, Option.some.injEq]
      by_cases e : w = .null
      · exact ⟨n, .inl rfl, by simp [e], fun k' _ h => (h.1 e).symm⟩
      · refine ⟨k, .inr rfl, by simp [e, hn], fun k' hk' h => hk'.resolve_left fun e' => e (h.2 e'.symm)⟩
    · obtain ⟨k, fs, _, _, hl, _, _, _, hi⟩ := same_union hW h hd hs
      exact ⟨k, List.mem_map_of_mem (f := (·.1)) (lookup_mem hl), (hi k).2 rfl, fun k' _ h => (hi k').1 h⟩
omit [Lang] [JHost] in
theorem State.kinds (hs : State W R c ρ σ) : Kinds c.data (Typed W) := by
  have : c.data = W.data := funext hs.data
  rw [this]; exact same_kinds hs.ok

/-- What is known of a value's constructor is so. -/
theorem known_ok (hs : State W R c ρ σ) (hd : W.data t = some d) (ht : tagged d) (h : Same W t w v) (he : DEv K ρ e w) {k ns}
    (hk : c.known t d e = some (k, ns)) : Is d k w := hs.knows.known hs.kinds (by rwa [hs.data]) ht ⟨v, h⟩ he hk
theorem learn_ok : ∀ {e : JE} {c : Cx} {b}, State W R c ρ σ → DEv K ρ e (.bool b) → State W R (c.learn b e) ρ σ
  | .and x y, c, b, hs, h => by
    cases b
    · simpa [Cx.learn] using hs
    · cases h with | andT h1 h2 => simpa [Cx.learn] using learn_ok (learn_ok hs h1) h2
  | .or x y, c, b, hs, h => by
    cases b
    · cases h with | orF h1 h2 => simpa [Cx.learn] using learn_ok (learn_ok hs h1) h2
    · simpa [Cx.learn] using hs
  | .not e, c, b, hs, h => by
    generalize hj : J.bool b = j at h
    cases h with | not h => cases hj; simpa only [Cx.learn, Bool.not_not] using learn_ok hs h
  | .var _, _, _, hs, h | .big .., _, _, hs, h | .num .., _, _, hs, h | .str _, _, _, hs, h | .bool _, _, _, hs, h | .null, _, _, hs, h | .obj .., _, _, hs, h
  | .arr _, _, _, hs, h | .spread .., _, _, hs, h | .mem .., _, _, hs, h | .idx .., _, _, hs, h | .cond .., _, _, hs, h | .call .., _, _, hs, h
  | .prim .., _, _, hs, h | .host .., _, _, hs, h | .isNull _, _, _, hs, h | .ncmp .., _, _, hs, h | .eqs .., _, _, hs, h =>
    { hs with knows := hs.knows.learn' hs.kinds (norm_means h) }

/-- What an option holds, where it is known not to be `null`. -/
theorem narrow_ok (hs : State W R c ρ σ) (h : Same W t w v) (he : DEv K ρ e w) : Same W (c.narrow e t) w v := by
  unfold Cx.narrow; split
  · rename_i d hd
    split
    · rename_i n k f u hsh hc
      split
      · rename_i k' _ hk
        split
        · rename_i e'; subst e'
          rw [hs.data] at hd
          have F := W.fine hs.ok hd
          have hk' : d.kind = .opt := opt_kind hs.ok hd hsh
          have hi := known_ok hs hd (.inl hk') h he hk
          rcases same_opt hs.ok h hd hsh hc with ⟨rfl, _⟩ | ⟨_, h⟩
          · rw [Is, ite_eq_left hk', hc] at hi
            have := F.ctors; rw [hc] at this; simp at this hi; exact absurd hi this
          · exact h
        · exact h
      · exact h
    · exact h
  · exact h
end Leanto.Backend.Dyn.Tree
