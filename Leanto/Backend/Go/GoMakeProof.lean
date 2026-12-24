import Leanto.Backend.Go.GoFieldProof
/-!
# Values made of others

Structures, constructors, lists and pairs; and a list that is written as its own head and tail.
-/
namespace Leanto.Backend.Go.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Leanto.Backend.Tree
open RuntimeGo
open Check.Read Model
attribute [local instance] goLang

variable [JHost] {W : W} {K : Calls} {M : Module} {r : Rec} {c : Cx} {ρ : JEnv} {σ : Model.Env} {t u : Ty} {d : Data} {e : JE} {w : J} {v : Val}
  {s : Out} {sure : Bool}

/-! ## Structures -/

omit [JHost] in
theorem evals_length {n} : ∀ {xs vs}, evals n M σ xs = some vs → xs.length = vs.length := by
  induction n with
  | zero => intro xs vs h; simp [evals] at h
  | succ n ih =>
    intro xs vs h
    cases xs with
    | nil => simp [evals] at h; subst h; rfl
    | cons x xs =>
      rw [evals] at h
      obtain ⟨v, _, h2⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨us, h3, rfl⟩ := Option.map_eq_some_iff.1 h2
      simp [ih h3]
omit [JHost] in
theorem HasL.length {xs vs} (h : HasL M s σ xs vs) : xs.length = vs.length := by
  obtain ⟨n, h⟩ := h _ (.refl σ); exact evals_length (h n (Nat.le_refl _))
omit [JHost] in
theorem slice_name {t : String} (h : ['[', ']'].isPrefixOf t.toList = false) : t.startsWith "[]" = false := by
  rw [Bool.eq_false_iff] at h ⊢
  intro e; apply h
  simpa using e
omit [JHost] in
theorem make_own {t : String} (h : isOwn t = true) (fs : List (String × Val)) : make t fs = some (.data t fs) := by
  simp only [isOwn, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2⟩ := h
  have h3 := slice_name h2
  simp at h1
  have h4 : t ≠ "[]" := by rintro rfl; revert h2; decide
  unfold make; simp [h1, h3, h4]
/-- The fields of a structure, by their names in Go. -/
theorem fields_does (hr : Good W K M r) (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) {ts : List (String × Ty)} {es ws} {q : List (String × X) → G X}
    {Q : Val → Prop} (hd : DEvs K ρ es ws)
    (h : ∀ fs vs s' σ', HasL M s' σ' (fs.map (·.2)) vs → fs.map (·.1) = ts.map (W.field ·.1) → SameL W (ts.map (·.2)) ws vs → Gets M (q fs) s' σ' Q) :
    Gets M (exFields r c sure ts es >>= q) s σ Q := by
  have e : (exFields r c sure ts es >>= q) = (all (r c sure) (ts.map (·.2)) es >>= fun xs => q ((ts.map (c.field ·.1)).zip xs)) := by
    unfold exFields; rw [bind_assoc]; simp only [pure_bind]
  rw [e]
  refine (all_does hr hs hl hd).bind fun xs vs s₁ σ₁ _ hx sx => ?_
  have h1 := hx.length; have h2 := sx.length; simp at h2
  refine h _ vs _ _ ?_ ?_ sx
  · rw [List.map_snd_zip (by simp; omega)]; exact hx
  · rw [List.map_fst_zip (by simp; omega), hs.field]
omit [JHost] in
theorem has_obj {n fs vs} (hn : isOwn n = true) (h : HasL M s σ (fs.map (·.2)) vs) (hh : vs.mapM held = some vs) :
    Has M s σ (.obj n fs) (.data n ((fs.map (·.1)).zip vs)) := fun _ hm => ev_obj (h _ hm) hh (make_own hn _)
theorem struct_does (hr : Good W K M r) (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) {ts : List (String × Ty)} {es ws n} {Q : Val → Prop}
    (hd : DEvs K ρ es ws) (hn : isOwn n = true) (h : ∀ vs, SameL W (ts.map (·.2)) ws vs → Q (.data n ((ts.map (W.field ·.1)).zip vs))) :
    Gets M (do let xs ← exFields r c sure ts es; pure (.obj n xs)) s σ Q :=
  fields_does hr hs hl hd fun _fs vs _s' _σ' a1 a2 a3 => .pure (has_obj hn a1 a3.held) (a2 ▸ h vs a3)

/-! ## Lists written as a head and a tail -/

/-- Every value of type `t` that isn't empty has a head and a tail, itself of type `t`. -/
def Listy (W : Tree.W) (t : Ty) : Prop := ∀ o, Typed W t (.obj o) → ∃ h l, o = [("head", h), ("tail", l)] ∧ Typed W t l
omit [JHost] in
theorem listy (hW : W.ok = true) (hd : W.data t = some d) (hk : d.kind = .list ∨ d.kind = .chars) : Listy W t := by
  rintro o ⟨v, hv⟩
  rcases hk with hk | hk
  · rcases same_list hW hv hd hk with ⟨e, _⟩ | ⟨_, _, _, _, _, _, _, _, e, _, _, h⟩
    · cases e
    · cases e; exact ⟨_, _, rfl, _, h⟩
  · rcases same_chars hW hv hd hk with ⟨e, _⟩ | ⟨_, _, _, _, _, _, e, _, _, h⟩
    · cases e
    · cases e; exact ⟨_, _, rfl, _, h⟩
omit [JHost] in
theorem part_obj {f o} : part f (.obj o) = o.lookup f := rfl
omit [JHost] in
theorem rebuilt_eq {es p} (h : rebuilt es = some p) : ∃ y q k, es = [.mem p "head", y] ∧ key p = some k ∧ key q = some k ∧
    (y = .mem q "tail" ∨ ∃ ys, y = .obj ["head", "tail"] ys ∧ rebuilt ys = some (.mem q "tail")) := by
  have inner : ∀ {e z}, rebuiltE e = some z → ∃ ys, e = .obj ["head", "tail"] ys ∧ rebuilt ys = some z := fun {e z} h => by
    have h' := h
    unfold rebuiltE at h; split at h
    · split at h
      · rename_i hf; subst hf; exact ⟨_, rfl, h'⟩
      · cases h
    · cases h
  unfold rebuilt rebuiltE at h; split at h
  · rename_i e; cases e
    rename_i p0 y
    rw [ite_eq_left rfl] at h
    split at h
    · rename_i q hq
      split at h
      · rename_i hk; cases h
        simp only [Bool.and_eq_true, beq_iff_eq] at hk
        obtain ⟨k, hk1⟩ := Option.isSome_iff_exists.1 hk.1
        refine ⟨y, q, k, rfl, hk1, by rw [← hk.2]; exact hk1, ?_⟩
        cases hr : rebuiltE y with
        | none => rw [hr] at hq; exact .inl hq
        | some z =>
          rw [hr] at hq; simp only [Option.getD_some] at hq; subst hq
          obtain ⟨ys, rfl, h⟩ := inner hr
          exact .inr ⟨ys, rfl, h⟩
      · cases h
    · cases h
  · cases h
theorem rebuilt_ok (hL : Listy W t) {n : Nat} : ∀ {es p ws w'}, sizeOf es < n → rebuilt es = some p → DEvs K ρ es ws → (∀ k, key p = some k → look ρ k = some w') →
    Typed W t w' → J.obj (["head", "tail"].zip ws) = w' := by
  induction n with
  | zero => intro _ _ _ _ h; omega
  | succ n ih =>
    intro es p ws w' hn h hd hp hT
    obtain ⟨y, q, k, rfl, hk1, hk2, hy⟩ := rebuilt_eq h
    obtain ⟨jh, jl, rfl, d1, d2⟩ := des2 hd
    cases d1 with | mem d1 h1 =>
    obtain ⟨hne, hlk⟩ := key_look d1 hk1
    have := hp k hk1; rw [hlk] at this; cases this
    obtain ⟨h', l', rfl, hTl⟩ := hL _ hT
    simp [List.lookup] at h1; subst h1
    have hl : jl = l' := by
      rcases hy with rfl | ⟨ys, rfl, hr⟩
      · cases d2 with | mem d2 h2 =>
        have := (key_look d2 hk2).2; rw [hlk] at this; cases this
        simp [List.lookup] at h2; exact h2.symm
      · cases d2 with | obj d2 =>
        refine ih (by simp at hn ⊢; omega) hr d2 (fun k' hk' => ?_) hTl
        simp only [key, hk2, Option.map_some, Option.some.injEq] at hk'; subst hk'
        rw [look_cons hne, hlk]; simp [part, List.lookup]
    subst hl; rfl
/-- `[a, b, …]`, characters, as a list. -/
def charList : List J → J | [] => .null | a :: l => .obj [("head", a), ("tail", charList l)]
theorem spelled_ok : ∀ {e : JE} {es w}, spelled e = some es → DEv K ρ e w → ∃ ws, DEvs K ρ es ws ∧ w = charList ws
  | .null, _, _, h, hd => by simp [spelled] at h; subst h; cases hd; exact ⟨[], .nil, rfl⟩
  | .obj fs [x, l], es, w, h, hd => by
    simp only [spelled] at h; split at h
    · rename_i hf; subst hf
      obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.1 h
      cases hd with | obj hd =>
      obtain ⟨a, b, rfl, d1, d2⟩ := des2 hd
      obtain ⟨ws, h1, rfl⟩ := spelled_ok hy d2
      exact ⟨a :: ws, .cons d1 h1, rfl⟩
    · cases h
  | .obj _ [], _, _, h, _ | .obj _ [_], _, _, h, _ | .obj _ (_ :: _ :: _ :: _), _, _, h, _ | .var _, _, _, h, _ | .big .., _, _, h, _ | .num .., _, _, h, _
  | .str _, _, _, h, _ | .bool _, _, _, h, _ | .arr _, _, _, h, _ | .spread .., _, _, h, _ | .mem .., _, _, h, _ | .idx .., _, _, h, _ | .isNull _, _, _, h, _
  | .eqs .., _, _, h, _ | .ncmp .., _, _, h, _ | .not _, _, _, h, _ | .and .., _, _, h, _ | .or .., _, _, h, _ | .cond .., _, _, h, _ | .call .., _, _, h, _
  | .prim .., _, _, h, _ | .host .., _, _, h, _ => by simp [spelled] at h
omit [JHost] in
theorem chars_list (hd : W.data t = some d) (hk : d.kind = .chars) {n k} (hc : d.ctors = [n, (k, [("head", .char), ("tail", t)])]) : ∀ {es : List JE} {ws vs},
    SameL W (es.map fun _ => .char) ws vs → ∃ cs, runes vs = some cs ∧ Same W t (charList ws) (.chars cs)
  | [], _, _, .nil => ⟨[], rfl, .noChars hd hk⟩
  | _ :: es, _, _, .cons h hs => by
    obtain ⟨cs, h1, h2⟩ := chars_list hd hk hc (es := es) hs
    obtain ⟨a, ha, rfl, rfl⟩ := same_chr h
    exact ⟨a :: cs, by simp [runes, h1], .chars hd hk hc ha h2⟩
theorem has_charsLit (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) (hM : World W K M) {xs vs cs} (h : HasL M s σ xs vs) (hv : runes vs = some cs) :
    Has M s σ (rt "CharsOf" xs) (.chars cs) := fun σ' hm => by
  have hb := hs.builtin hl hM (f := "rt.CharsOf") (by decide) hm
  refine ev_call (h _ hm).dots (h _ hm) ⟨0, fun n _ => ?_⟩
  simp only [callId, show "rt." ++ "CharsOf" = "rt.CharsOf" from rfl, hb.1, hb.2, Option.isSome_none, Bool.false_eq_true, ite_false, ite_true, hv, Option.map_some]

end Leanto.Backend.Go.Tree
