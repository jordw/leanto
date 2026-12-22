import Leanto.Backend.Go.GoCopyProof
import Leanto.Verification.Digits
/-!
# Every expression means what the proved tree means

The forms that are left, that what may not be worked out needs nothing before it, and the theorem that joins all of them: `ex_does`.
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

/-! ## Values made of others -/

omit [JHost] in
theorem rt_some (h : Same W t w v) : Model.rt "Some" [v] = some (.ptr v) := by
  cases h <;> simp [Model.rt, Model.rt.one, Model.cons]

theorem same_ref (hr : Good W K M r) (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) {e'} (he : DEv K ρ e' w) (hv : ∀ v, Same W t w v → Same W t u' v) :
    Gets M (r c sure t e') s σ (Same W t u') := (hr _ _ _ _ _ _ _ _ hs hl he).imp hv
theorem copy_of {fs es} (h : copyOf fs es = some e) : ∃ f, .mem e f ∈ es := by
  unfold copyOf at h
  obtain ⟨a, ha, h⟩ := List.exists_of_findSome?_eq_some h
  split at h
  · dsimp only at h; split at h <;> cases h; exact ⟨_, ha⟩
  · cases h
theorem DEvs.mem : ∀ {es ws}, DEvs K ρ es ws → ∀ e ∈ es, ∃ w, DEv K ρ e w
  | _, _, .cons h hs, e, hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨_, h⟩
    · exact DEvs.mem hs e hm
theorem obj_does (hM : World W K M) (hr : Good W K M r) (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) {fs es} (hw : DEv K ρ (.obj fs es) w) :
    Gets M (exObj r c sure t fs es) s σ (Same W t w) := by
  cases hw with | obj hw =>
  rename_i ws
  unfold exObj
  refine .of fun d hd => ?_
  rw [hs.data] at hd
  have F := W.fine hs.ok hd
  split
  · -- an option
    rename_i n k f u hk hc
    split; · exact .none
    rename_i hf; have hf : fs = [f] := by simpa using hf
    subst hf
    have some_does : ∀ {e}, DEvs K ρ [e] ws → Gets M (do let x ← r c sure u e; pure (rt "Some" [x])) s σ (Same W t (.obj ([f].zip ws))) := fun hw => by
      obtain ⟨j, rfl, h1⟩ := des1 hw
      refine one_does (q := fun x => rt "Some" [x]) hr hs hl h1 fun x v s₁ σ₁ hs₁ hl₁ hx sx => ?_
      refine ⟨.ptr v, has_rt hs₁ hl₁ hM (by decide) (by decide) (.cons hx .nil) ?_, .some hd hk hc sx⟩
      exact rt_some sx
    split
    · rename_i o g
      split
      · rename_i h; simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨_, rfl⟩ := h
        obtain ⟨j, rfl, h1⟩ := des1 hw
        cases h1 with | mem h1 h2 =>
        refine (hr _ _ _ _ _ _ _ _ hs hl h1).imp fun v sv => ?_
        rcases same_opt hs.ok sv hd hk with ⟨e, _⟩ | ⟨_, _, _, _, _, _, hc', e, _⟩
        · cases e
        · cases e; rw [hc] at hc'; simp at hc'; obtain ⟨_, ⟨_, rfl, _⟩⟩ := hc'
          simp [List.lookup] at h2; subst h2; exact sv
      · exact some_does hw
    · exact some_does hw
    · exact .none
  · -- characters
    rename_i n k ts hk hc
    split; · exact .none
    rename_i hf; have hf : fs = ts.map (·.1) := by simpa using hf
    obtain ⟨_, _, hc'⟩ := F.chars hk
    have hc'' := hc'
    rw [hc] at hc'; simp at hc'; obtain ⟨rfl, _, rfl⟩ := hc'
    have hf : fs = ["head", "tail"] := hf
    subst hf
    split
    · rename_i p hp
      obtain ⟨y, q, kk, rfl, hk1, _, _⟩ := rebuilt_eq hp
      obtain ⟨_, _, rfl, h1, _⟩ := des2 hw
      cases h1 with | mem h1 h2 =>
      refine (hr _ _ _ _ _ _ _ _ hs hl h1).imp fun v sv => ?_
      rw [rebuilt_ok (listy hs.ok hd (.inr hk)) (Nat.lt_succ_self _) hp hw (fun k' hk' => (key_look h1 hk').2) ⟨v, sv⟩]; exact sv
    · rename_i x y
      obtain ⟨a, l, rfl, h1, h2⟩ := des2 hw
      split
      · rename_i ys hys
        obtain ⟨ws, h3, rfl⟩ := spelled_ok hys h2
        refine (all_does hr hs hl (.cons h1 h3)).bind fun xs vs s₁ σ₁ h4 hx sx => ?_
        obtain ⟨hs₁, hl₁⟩ := hs.step hl h4
        obtain ⟨cs, h5, h6⟩ := chars_list hd hk hc'' (es := x :: ys) sx
        exact .pure (has_charsLit hs₁ hl₁ hM hx h5) h6
      · refine (all_does hr hs hl hw).bind fun xs vs s₁ σ₁ h4 hx sx => ?_
        obtain ⟨hs₁, hl₁⟩ := hs.step hl h4
        cases sx with | cons s1 sx =>
        cases sx with | cons s2 sx =>
        cases sx
        obtain ⟨n, hn, rfl, rfl⟩ := same_chr s1
        obtain ⟨cs, rfl, _, _⟩ := same_chars_of hs.ok ⟨d, hd, hk⟩ s2
        exact .pure (v := .chars (n :: cs)) (has_rt hs₁ hl₁ hM (by decide) (by decide) hx (by simp [Model.rt])) (.chars hd hk hc'' hn s2)
    · exact .none
  · -- a list
    rename_i n k ts hk hc
    split; · exact .none
    rename_i hf; have hf : fs = ts.map (·.1) := by simpa using hf
    obtain ⟨_, _, u, hc'⟩ := F.list hk
    have hc'' := hc'
    rw [hc] at hc'; simp at hc'; obtain ⟨rfl, _, rfl⟩ := hc'
    have hf : fs = ["head", "tail"] := hf
    subst hf
    split
    · rename_i p hp
      obtain ⟨y, q, kk, rfl, hk1, _, _⟩ := rebuilt_eq hp
      obtain ⟨_, _, rfl, h1, _⟩ := des2 hw
      cases h1 with | mem h1 h2 =>
      refine (hr _ _ _ _ _ _ _ _ hs hl h1).imp fun v sv => ?_
      rw [rebuilt_ok (listy hs.ok hd (.inl hk)) (Nat.lt_succ_self _) hp hw (fun k' hk' => (key_look h1 hk').2) ⟨v, sv⟩]; exact sv
    · refine (all_does hr hs hl hw).bind fun xs vs s₁ σ₁ h4 hx sx => ?_
      obtain ⟨hs₁, hl₁⟩ := hs.step hl h4
      cases sx with | cons s1 sx =>
      cases sx with | cons s2 sx =>
      cases sx
      exact .pure (has_rt hs₁ hl₁ hM (by decide) (by decide) hx (by simp [Model.rt])) (.cons hd hk hc'' s1 s2)
  · -- a map's node
    rename_i n k ts hk hc
    split; · exact .none
    rename_i hf; have hf : fs = ts.map (·.1) := by simpa using hf
    subst hf
    obtain ⟨hn, _⟩ := F.map hk
    refine fields_does hr hs hl hw fun fs vs s' σ' a1 a2 a3 => .pure (fun _ hm => ev_ref (has_obj hn a1 a3.held _ hm)) ?_
    rw [a2]; exact .node hd hk hc a3
  · -- a structure
    rename_i k ts hsh hc
    split; · exact .none
    rename_i hf; have hf : fs = ts.map (·.1) := by simpa using hf
    subst hf
    have hp : plain d := plain_of hs.ok hd (by rw [hsh]; nofun)
    have make := struct_does (M := M) (sure := sure) (s := s) hr hs hl hw (F.struct hp hsh).1 fun vs sv => Same.struct hd hp hsh hc sv
    split
    · rename_i e he
      split
      · rename_i h; simp only [Bool.and_eq_true] at h
        have he : copyOf (ts.map (·.1)) es = some e := by split at he; exact he; cases he
        obtain ⟨f, hm⟩ := copy_of he
        obtain ⟨_, h1⟩ := DEvs.mem hw _ hm
        cases h1 with | mem h1 _ =>
        exact copy_does hr hs hl hd hsh hc h.1.2 h1 hw (eq_of_beq h.2)
      · exact make
    · exact make
  · -- a constructor
    have hsh : d.shape = .union := by assumption
    have hp : plain d := plain_of hs.ok hd (by rw [hsh]; nofun)
    split
    · rename_i k es
      refine .of fun ts hk => ?_
      split
      · rename_i hf; have hf := eq_of_beq hf; subst hf
        cases hw with | cons h1 hw =>
        cases h1
        rw [hs.ctor]
        exact struct_does hr hs hl hw (F.own hp (.inr hsh) _ (List.mem_map_of_mem (f := (·.1)) (lookup_mem hk))) fun vs sv => Same.union hd hp hsh hk sv
      · exact .none
    · exact .none
  · exact .none
theorem tuple_does (hM : World W K M) (hr : Good W K M r) (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) {es} (hw : DEv K ρ (.arr es) w) :
    Gets M (exTuple r c sure t es) s σ (Same W t w) := by
  cases hw with | arr hw =>
  unfold exTuple
  refine .of fun d hd => ?_
  rw [hs.data] at hd
  split
  · rename_i k ts hsh hc
    have hp : plain d := plain_of hs.ok hd (by rw [hsh]; nofun)
    obtain ⟨_, a, b, hc'⟩ := (W.fine hs.ok hd).pair hp hsh
    refine fn_does hM hr hs hl (f := "PairOf") (by decide) (by decide) hw fun vs sv => ?_
    have := Same.pair hd hp hsh hc sv
    rw [hc] at hc'; cases hc'
    cases sv with | cons s1 sv =>
    cases sv with | cons s2 sv =>
    cases sv
    exact ⟨_, by simp [Model.rt], this⟩
  · exact .none


/-! ## Numbers that are written out -/

theorem has_int {i : Int} : Has M s σ (int i) (.lit i) := by
  unfold int; split
  · have : unop "-" (.lit (i.natAbs : Nat)) = some (.lit i) := by
      simp only [unop, ite_true, Option.some.injEq, Val.lit.injEq]; omega
    exact fun _ _ => ev_un (by simp) ev_int this
  · have e : ((i.natAbs : Nat) : Int) = i := by omega
    have : Has M s σ (.int i.natAbs) (.lit ((i.natAbs : Nat) : Int)) := fun _ _ => ev_int
    rwa [e] at this
theorem nat_does (hM : World W K M) (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) {i : Int} (hi : 0 ≤ i) :
    Has M s σ (if i.toNat < 2 ^ 64 then rt "NatOf" [int i] else rt "NatFromString" [.str (toString i)]) (.nat i.toNat) := by
  split
  · refine has_rt hs hl hM (by decide) (by decide) (.cons has_int .nil) ?_
    simp only [Model.rt, ite_true]; exact ite_eq_left ⟨hi, by omega⟩
  · refine has_rt hs hl hM (by decide) (by decide) (.cons (fun _ _ => ev_str) .nil) ?_
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    simp only [Model.rt, ite_true, show ("NatFromString" = "NatOf") = False by simp, ite_false]
    rw [show toString (n : Int) = Nat.repr n from rfl, decimal_repr]; rfl
theorem int_does (hM : World W K M) (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) {i : Int} :
    Has M s σ (if -(2 ^ 63) ≤ i ∧ i < 2 ^ 63 then rt "IntOf" [int i] else rt "IntFromString" [.str (toString i)]) (.int i) := by
  split
  · rename_i h
    refine has_rt hs hl hM (by decide) (by decide) (.cons has_int .nil) ?_
    simp only [Model.rt, ite_true, show ("IntOf" = "NatOf") = False by simp, ite_false]; exact ite_eq_left h
  · refine has_rt hs hl hM (by decide) (by decide) (.cons (fun _ _ => ev_str) .nil) ?_
    simp only [Model.rt, ite_true, show ("IntFromString" = "NatFromString") = False by simp, ite_false]
    rw [signed_repr]; rfl

/-! ## Calls -/

theorem call_does (hM : World W K M) (hr : Good W K M r) (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) {f es} (ht : ty c (.call f es) = some t)
    (hw : DEv K ρ (.call f es) w) :
    Gets M (do let g ← of (c.fns.lookup f); let s ← of (c.sigs.lookup f); let xs ← all (r c sure) s.1 es; pure (.call (.id g) xs)) s σ (Same W t w) := by
  cases hw with | call hd hk =>
  refine .of fun g hg => .of fun sg hsig => ?_
  obtain ⟨ts, t'⟩ := sg
  rw [ty.eq_def] at ht; simp only [hsig, Option.map_some, Option.some.injEq] at ht; subst ht
  have e1 : c.fns = W.fns := by rw [← hs.w]; rfl
  have e2 : c.sigs = W.sigs := by rw [← hs.w]; rfl
  refine (all_does hr hs hl hd).bind fun xs vs s₁ σ₁ h1 hx sx => ?_
  obtain ⟨hs₁, hl₁⟩ := hs.step hl h1
  obtain ⟨h3, v, h4, h5⟩ := hM.call _ _ _ _ _ _ _ hk (e1 ▸ hg) (e2 ▸ hsig) sx
  have hn : g ∈ W.reserved := by
    simp only [Tree.W.reserved, List.mem_append]; exact .inl (.inr (List.mem_map_of_mem (f := (·.2)) (Table.mem (e1 ▸ hg))))
  refine .pure (fun σ' hm => ?_) h5
  have hy := ((hs₁.more (hm.less hl₁)).unbound hn)
  refine ev_call (hx _ hm).dots (hx _ hm) (h4.imp fun n h m hm' => ?_)
  simp only [callId, hy, h3, ite_true, sx.held, Option.bind_some]; exact h m hm'
theorem host_does (hM : World W K M) (hr : Good W K M r) (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) {f u es} (ht : ty c (.host (.var f) u es) = some t)
    (hw : DEv K ρ (.host (.var f) u es) w) : Gets M (exForm r c sure t (.host (.var f) u es)) s σ (Same W t w) := by
  cases hw with | host hf hd hh hrep =>
  unfold exForm; dsimp only
  split; · exact .none
  rename_i hu
  refine .of fun p hv => ?_
  obtain ⟨y, τ⟩ := p
  have hv' : ty c (.var f) = some τ := by rw [ty.eq_def]; simp only [hv, Option.map_some, narrow_eq hs.noOpt]
  rw [ty.eq_def] at ht; simp only [hv', Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at ht; subst ht
  cases hf with | var hf =>
  obtain ⟨v0, a, b⟩ := hs.vars _ _ _ _ hv (by simpa using hu) hf
  cases b with | fn =>
  refine (all_does hr hs hl hd).bind fun xs vs s₁ σ₁ h1 hx sx => ?_
  obtain ⟨hs₁, hl₁⟩ := hs.step hl h1
  obtain ⟨v, h3, h4⟩ := hM.host _ _ _ _ _ hh sx
  have hc : Has M s₁ σ₁ (.call (.id y) xs) v := fun σ' hm => by
    have hy := a
    rw [← h1.more.lookup (hl _ (hs.used _ _ _ hv).1), ← hm.lookup (hl₁ _ (hs.used _ _ _ hv).1)] at hy
    refine ev_call (hx _ hm).dots (hx _ hm) ⟨0, fun m _ => ?_⟩
    simp only [callId, hy, sx.held, Option.bind_some]; exact h3
  dsimp only at h4 ⊢
  generalize (Ty.fn _ _).uncurry.2 = t' at h4 ⊢
  split
  · obtain ⟨z, rfl, rfl⟩ := same_str h4
    exact .pure (has_rt hs₁ hl₁ hM (by decide) (by decide) (.cons hc .nil) (by simp [Model.rt])) h4
  · obtain ⟨n, hn, rfl, rfl⟩ := same_chr h4
    exact .pure (has_rt hs₁ hl₁ hM (by decide) (by decide) (.cons hc .nil) (by simp [Model.rt, hn])) h4
  · exact .pure hc h4

/-! ## Truth -/

theorem and_does (hq : ∀ c t e, Quiet (r c false t e)) (hr : Good W K M r) (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) {a b} (hw : DEv K ρ (.and a b) w) :
    Gets M (do let x ← r c sure boolTy a; let y ← r (c.learn true a) false boolTy b; pure (.bin "&&" x y)) s σ (Same W boolTy w) := by
  have go : ∀ {ja}, DEv K ρ a (.bool ja) → (ja = true → DEv K ρ b w) → (ja = false → w = .bool false) →
      Gets M (do let x ← r c sure boolTy a; let y ← r (c.learn true a) false boolTy b; pure (.bin "&&" x y)) s σ (Same W boolTy w) := fun {ja} ha hb hf =>
    (hr _ _ _ _ _ _ _ _ hs hl ha).bind fun x v s₁ σ₁ h1 hx sx => by
      obtain ⟨hs₁, hl₁⟩ := hs.step hl h1
      obtain ⟨_, e, rfl⟩ := same_boolTy hs.ok sx; cases e
      cases ja with
      | true =>
        refine (hr _ _ _ _ _ _ _ _ (learn_ok hs₁ ha) (by rw [learn_rest.2.1]; exact hl₁) (hb rfl)).bind fun y v' s₂ σ₂ h2 hy sy => ?_
        exact .pure (fun _ hm => ev_and ((hx.step h2) _ hm) (fun _ => hy _ hm) nofun) sy
      | false =>
        intro z s' e
        obtain ⟨y, s₂, e1, e⟩ := bind_eq.1 e
        obtain ⟨rfl, rfl⟩ := pure_eq.1 e
        cases hq _ _ _ _ _ _ e1
        exact ⟨σ₁, .bool false, .refl _ _, fun _ hm => ev_and (hx _ hm) nofun fun _ => rfl, by rw [hf rfl]; exact .bool⟩
  cases hw with
  | andF h => exact go h nofun fun _ => rfl
  | andT h h' => exact go h (fun _ => h') nofun
theorem or_does (hq : ∀ c t e, Quiet (r c false t e)) (hr : Good W K M r) (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) {a b} (hw : DEv K ρ (.or a b) w) :
    Gets M (do let x ← r c sure boolTy a; let y ← r (c.learn false a) false boolTy b; pure (.bin "||" x y)) s σ (Same W boolTy w) := by
  have go : ∀ {ja}, DEv K ρ a (.bool ja) → (ja = false → DEv K ρ b w) → (ja = true → w = .bool true) →
      Gets M (do let x ← r c sure boolTy a; let y ← r (c.learn false a) false boolTy b; pure (.bin "||" x y)) s σ (Same W boolTy w) := fun {ja} ha hb hf =>
    (hr _ _ _ _ _ _ _ _ hs hl ha).bind fun x v s₁ σ₁ h1 hx sx => by
      obtain ⟨hs₁, hl₁⟩ := hs.step hl h1
      obtain ⟨_, e, rfl⟩ := same_boolTy hs.ok sx; cases e
      cases ja with
      | false =>
        refine (hr _ _ _ _ _ _ _ _ (learn_ok hs₁ ha) (by rw [learn_rest.2.1]; exact hl₁) (hb rfl)).bind fun y v' s₂ σ₂ h2 hy sy => ?_
        exact .pure (fun _ hm => ev_or ((hx.step h2) _ hm) (fun _ => hy _ hm) nofun) sy
      | true =>
        intro z s' e
        obtain ⟨y, s₂, e1, e⟩ := bind_eq.1 e
        obtain ⟨rfl, rfl⟩ := pure_eq.1 e
        cases hq _ _ _ _ _ _ e1
        exact ⟨σ₁, .bool true, .refl _ _, fun _ hm => ev_or (hx _ hm) nofun fun _ => rfl, by rw [hf rfl]; exact .bool⟩
  cases hw with
  | orT h => exact go h nofun fun _ => rfl
  | orF h h' => exact go h (fun _ => h') nofun

/-- `v' m v`, or `v s v'`, is the opposite of what `o` says of `v` and `v'`. -/
def Flips (m : String) (o : Op) (t : Ty) : Prop :=
  ∀ {W : Tree.W} {j j' b v v'}, Same W t j v → Same W t j' v' → gop o [j, j'] = some (.bool b) → method v' m [v] = some (.bool !b)
def Differs (o : Op) (t : Ty) : Prop :=
  ∀ {W : Tree.W} {j j' b v v'}, Same W t j v → Same W t j' v' → gop o [j, j'] = some (.bool b) → binop "!=" v v' = some (.bool !b)
theorem flip_does (hr : Good W K M r) (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) {m o a b x} (ho : Flips m o t) (hw : DEv K ρ (.prim o [a, b]) (.bool x)) :
    Gets M (calls r c sure m t b a) s σ (· = .bool !x) := by
  obtain ⟨_, hd, hop⟩ := prim_inv hw
  obtain ⟨_, _, rfl, d1, d2⟩ := des2 hd
  exact two_does hr hs hl d2 d1 fun x y v v' s' σ' _ _ hx hy sx sy => ⟨_, has_method hx (.cons hy .nil) (ho sy sx hop), rfl⟩
theorem differ_does (hr : Good W K M r) (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) {o a b x} (ho : Differs o t) (hw : DEv K ρ (.prim o [a, b]) (.bool x)) :
    Gets M (arith r c sure "!=" t a b) s σ (· = .bool !x) := by
  obtain ⟨_, hd, hop⟩ := prim_inv hw
  obtain ⟨_, _, rfl, d1, d2⟩ := des2 hd
  exact two_does hr hs hl d1 d2 fun x y v v' s' σ' _ _ hx hy sx sy => ⟨_, has_bin (by simp) hx hy (ho sx sy hop), rfl⟩
section
omit [JHost]
theorem not_lt' {a b : Nat} : decide (b ≤ a) = !decide (a < b) := by rw [← decide_not]; exact decide_eq_decide.2 (by omega)
theorem not_le' {a b : Nat} : decide (b < a) = !decide (a ≤ b) := by rw [← decide_not]; exact decide_eq_decide.2 (by omega)
theorem not_ltI {a b : Int} : decide (b ≤ a) = !decide (a < b) := by rw [← decide_not]; exact decide_eq_decide.2 (by omega)
theorem not_leI {a b : Int} : decide (b < a) = !decide (a ≤ b) := by rw [← decide_not]; exact decide_eq_decide.2 (by omega)
theorem no_natLt : Flips "Le" .natLt .nat := by
  intro W j j' x v v' h1 h2 ho
  obtain ⟨a, rfl, rfl⟩ := same_nat h1; obtain ⟨b, rfl, rfl⟩ := same_nat h2
  simp only [gop, natLt_eq] at ho; cases ho; rw [← not_lt']; simp [method]
theorem no_natLe : Flips "Lt" .natLe .nat := by
  intro W j j' x v v' h1 h2 ho
  obtain ⟨a, rfl, rfl⟩ := same_nat h1; obtain ⟨b, rfl, rfl⟩ := same_nat h2
  simp only [gop, natLe_eq] at ho; cases ho; rw [← not_le']; simp [method]
theorem no_intLt : Flips "Le" .intLt .int := by
  intro W j j' x v v' h1 h2 ho
  obtain ⟨a, rfl, rfl⟩ := same_int h1; obtain ⟨b, rfl, rfl⟩ := same_int h2
  simp only [gop, intLt_eq] at ho; cases ho; rw [← not_ltI]; simp [method]
theorem no_intLe : Flips "Lt" .intLe .int := by
  intro W j j' x v v' h1 h2 ho
  obtain ⟨a, rfl, rfl⟩ := same_int h1; obtain ⟨b, rfl, rfl⟩ := same_int h2
  simp only [gop, intLe_eq] at ho; cases ho; rw [← not_leI]; simp [method]
theorem no_natEq : Differs .natEq .nat := by
  intro W j j' x v v' h1 h2 ho
  obtain ⟨a, rfl, rfl⟩ := same_nat h1; obtain ⟨b, rfl, rfl⟩ := same_nat h2
  simp only [gop, natEq_eq] at ho; cases ho; simp [binop, like, plainEq]
theorem no_intEq : Differs .intEq .int := by
  intro W j j' x v v' h1 h2 ho
  obtain ⟨a, rfl, rfl⟩ := same_int h1; obtain ⟨b, rfl, rfl⟩ := same_int h2
  simp only [gop, intEq_eq] at ho; cases ho; simp [binop, like, plainEq]
theorem no_strEq : Differs .strEq .str := by
  intro W j j' x v v' h1 h2 ho
  obtain ⟨a, rfl, rfl⟩ := same_str h1; obtain ⟨b, rfl, rfl⟩ := same_str h2
  simp only [gop] at ho; cases ho; simp [binop, like, plainEq]
end
theorem not_does (hM : World W K M) (hr : Good W K M r) (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken) {b} (hw : DEv K ρ e (.bool b)) :
    Gets M (exNot r c sure e) s σ (· = .bool !b) := by
  unfold exNot; split
  · generalize hj : J.bool b = j at hw
    cases hw with | isNull hw => cases hj; simpa using null_does (no := true) hr hs hl hw
  · simpa using tag_does (no := true) hr hs hl hw
  · simpa using is_does (no := true) hr hs hl hw
  · simpa using cmp_does (no := true) hM hr hs hl hw
  · exact differ_does hr hs hl no_natEq hw
  · exact differ_does hr hs hl no_intEq hw
  · exact differ_does hr hs hl no_strEq hw
  · exact flip_does hr hs hl no_natLt hw
  · exact flip_does hr hs hl no_intLt hw
  · exact flip_does hr hs hl no_natLe hw
  · exact flip_does hr hs hl no_intLe hw
  · refine one_does (q := .un "!") hr hs hl hw fun x v s₁ σ₁ _ _ hx sx => ?_
    obtain ⟨_, e, rfl⟩ := same_boolTy hs.ok sx; cases e
    exact ⟨_, fun _ hm => ev_un (by simp) (hx _ hm) (by simp [unop]), rfl⟩

/-! ## What may not be worked out needs nothing before it -/

section
omit [JHost]
theorem Quiet.all {f : Ty → JE → G X} (h : ∀ t e, Quiet (f t e)) : ∀ {ts es}, Quiet (all f ts es)
  | [], [] => .pure _
  | t :: ts, e :: es => .bind (h t e) fun _ => .bind (Quiet.all h) fun _ => .pure _
  | [], _ :: _ | _ :: _, [] => .none
/-- Goes through what a tree's writer does, with what is known of its parts. -/
macro "quiet" "[" ls:term,* "]" : tactic => `(tactic| repeat' first
    | with_reducible exact Quiet.pure _ | with_reducible exact Quiet.of _ | with_reducible exact Quiet.none
    | with_reducible refine Quiet.bind ?_ fun _ => ?_ | with_reducible refine Quiet.all fun _ _ => ?_
    $[| with_reducible apply $ls]* | split)
variable (hq : ∀ c t e, Quiet (r c false t e))
include hq
theorem quiet_on (e) : Quiet (on r c false e) := by unfold on; quiet [hq]
theorem quiet_operand (e) : Quiet (operand r c false e) := by have q1 := quiet_on (c := c) hq; unfold operand; quiet [hq, q1]
theorem quiet_num (t b e) : Quiet (exNum r c false t b e) := by unfold exNum; quiet [hq]
theorem quiet_cmp (o no a b) : Quiet (exCmp r c false o no a b) := by have q1 := quiet_num (c := c) hq; unfold exCmp; quiet [hq, q1]
theorem quiet_null (e no) : Quiet (exNull r c false e no) := by have q1 := quiet_operand (c := c) hq; unfold exNull; quiet [hq, q1]
omit hq in
theorem quiet_str (t k) : Quiet (exStr c t k) := by unfold exStr; quiet []
theorem quiet_fields (ts es) : Quiet (exFields r c false ts es) := by unfold exFields; quiet [hq]
theorem quiet_obj (t fs es) : Quiet (exObj r c false t fs es) := by
  have q1 := quiet_fields (c := c) hq
  unfold exObj; simp only [Bool.false_eq_true, ite_false]; quiet [hq, q1]
theorem quiet_tuple (t es) : Quiet (exTuple r c false t es) := by unfold exTuple; quiet [hq]
theorem quiet_mem (e f) : Quiet (exMem r c false e f) := by have q1 := quiet_operand (c := c) hq; unfold exMem; quiet [hq, q1]
theorem quiet_idx (e i) : Quiet (exIdx r c false e i) := by have q1 := quiet_operand (c := c) hq; unfold exIdx; quiet [hq, q1]
theorem quiet_tag (e k no) : Quiet (exTag r c false e k no) := by unfold exTag; quiet [hq]
theorem quiet_is (e k no) : Quiet (exIs r c false e k no) := by have q1 := @quiet_str c; unfold exIs; quiet [hq, q1]
theorem quiet_arith (o t a b) : Quiet (arith r c false o t a b) := by unfold arith; quiet [hq]
theorem quiet_calls (o t a b) : Quiet (calls r c false o t a b) := by unfold calls; quiet [hq]
theorem quiet_not (e) : Quiet (exNot r c false e) := by
  have q1 := quiet_null (c := c) hq; have q2 := quiet_tag (c := c) hq; have q3 := quiet_is (c := c) hq; have q4 := quiet_cmp (c := c) hq
  have q5 := quiet_arith (c := c) hq; have q6 := quiet_calls (c := c) hq
  unfold exNot; quiet [hq, q1, q2, q3, q4, q5, q6]
theorem quiet_op (t o es) : Quiet (exOp r c false t o es) := by
  have q1 := quiet_on (c := c) hq; have q2 := quiet_arith (c := c) hq; have q3 := quiet_calls (c := c) hq
  have h1 : ∀ w o a b, Quiet (exWrap r c false w o a b) := by intros; unfold exWrap; quiet [hq, q1, q2, q3]
  have h2 : ∀ w e, Quiet (exOfNat r c false w e) := by intros; unfold exOfNat; quiet [hq, q1, q2, q3]
  have h3 : ∀ w e, Quiet (exBy r c false w e) := by intros; unfold exBy; quiet [hq, q1, q2, q3]
  have h4 : ∀ w a b, Quiet (exShr r c false w a b) := by intros; unfold exShr; quiet [hq, q1, q2, q3, h3]
  have h5 : ∀ e, Quiet (exIndex r c false e) := by intros; unfold exIndex; quiet [hq, q1, q2, q3]
  unfold exOp; dsimp only; quiet [hq, q1, q2, q3, h1, h2, h3, h4, h5]
theorem quiet_form (t e) : Quiet (exForm r c false t e) := by
  have q1 := @quiet_str c; have q2 := quiet_obj (c := c) hq; have q3 := quiet_tuple (c := c) hq; have q4 := quiet_mem (c := c) hq; have q5 := quiet_idx (c := c) hq
  have q6 := quiet_null (c := c) hq; have q7 := quiet_tag (c := c) hq; have q8 := quiet_is (c := c) hq; have q9 := quiet_cmp (c := c) hq
  have q10 := quiet_not (c := c) hq; have q11 := quiet_op (c := c) hq
  unfold exForm; quiet [hq, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11]
end
omit [JHost] in
theorem ex_quiet : ∀ n c t e, Quiet (ex n c false t e)
  | 0, _, _, _ => .none
  | n + 1, c, t, e => by unfold ex; split; exact quiet_form (ex_quiet n) t e; exact .none

/-! ## All of them -/

theorem form_does (hq : ∀ c t e, Quiet (r c false t e)) (hM : World W K M) (hr : Good W K M r) (hs : State W c ρ σ) (hl : ∀ y ∈ c.taken, y ∈ s.taken)
    (ht : loose e = true ∨ ty c e = some t) (hw : DEv K ρ e w) : Gets M (exForm r c sure t e) s σ (Same W t w) := by
  have hty : loose e = false → ty c e = some t := fun h => by rcases ht with h' | h'; rw [h] at h'; cases h'; exact h'
  -- a test
  have bl : ∀ {p : G X} {b}, w = .bool b → t = boolTy → Gets M p s σ (· = .bool b) → Gets M p s σ (Same W t w) := by
    rintro p b rfl rfl h; exact h.imp fun v e => e ▸ .bool
  unfold exForm; split
  · split; · exact .none
    rename_i x hu
    refine fun z s' e' => ?_
    obtain ⟨e1, rfl⟩ := of_eq.1 e'
    obtain ⟨⟨y, t'⟩, hv, rfl⟩ := Option.map_eq_some_iff.1 e1
    have := hty rfl; rw [ty.eq_def] at this; simp only [hv, Option.map_some, narrow_eq hs.noOpt, Option.some.injEq] at this; subst this
    cases hw with | var hw =>
    obtain ⟨v, a, b⟩ := hs.vars _ _ _ _ hv (by simpa using hu) hw
    exact ⟨σ, v, .refl _ _, fun _ hm => ev_var (by rw [hm.lookup (hl _ (hs.used _ _ _ hv).1)]; exact a) b.held, b⟩
  · split; · exact .none
    rename_i i hi
    have := hty rfl; rw [ty.eq_def] at this; simp only [ite_true, Option.some.injEq] at this; subst this
    cases hw; exact .pure (nat_does hM hs hl (by omega)) .nat
  · have := hty rfl; rw [ty.eq_def] at this; simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at this; subst this
    cases hw; exact .pure (int_does hM hs hl) .int
  · split
    · rename_i hv
      have := hty rfl; rw [ty.eq_def] at this; simp only [Option.some.injEq] at this; subst this
      cases hw; exact .pure (rune_does hs hl hM (by unfold Nat.isValidChar at hv; omega)) (.chr hv)
    · exact .none
  · cases hw; exact str_does hs hl
  · rename_i b
    have := hty rfl; rw [ty.eq_def] at this; simp only [Option.some.injEq] at this; subst this
    cases hw; exact .pure (has_bool hs hl b) .bool
  · cases hw
    refine .of fun d hd => ?_
    rw [hs.data] at hd
    split; · exact .none
    rename_i hsh; simp at hsh
    split
    · rename_i hk
      exact .pure (fun _ _ => ev_obj (vs := []) evl_nil rfl (by simp [make])) (.noChars hd (eq_of_beq hk))
    · rename_i hk
      refine .pure (has_name hs hl (lits (by simp)) (v := .nil) (by simp [global])) ?_
      rcases (W.fine hs.ok hd).shape.1 hsh with h | h | h | h
      · exact .none hd h
      · exact .nil hd h
      · exact .leaf hd h
      · rw [h] at hk; exact absurd rfl hk
  · exact obj_does hM hr hs hl hw
  · exact tuple_does hM hr hs hl hw
  · exact mem_does hr hs hl (hty rfl) hw
  · exact idx_does hr hs hl (hty rfl) hw
  · have := hty rfl; rw [ty.eq_def] at this; simp only [Option.some.injEq] at this
    cases hw with | isNull hw => exact bl rfl this.symm (by simpa using null_does (no := false) hr hs hl hw)
  · have := hty rfl; rw [ty.eq_def] at this; simp only [Option.some.injEq] at this
    have hw' := hw
    cases hw' with | eqs => exact bl rfl this.symm (by simpa using tag_does (no := false) hr hs hl hw)
  · have := hty rfl; rw [ty.eq_def] at this; simp only [Option.some.injEq] at this
    have hw' := hw
    cases hw' with | eqs => exact bl rfl this.symm (by simpa using is_does (no := false) hr hs hl hw)
  · have := hty rfl; rw [ty.eq_def] at this; simp only [Option.some.injEq] at this
    have hw' := hw
    cases hw' with | ncmp => exact bl rfl this.symm (by simpa using cmp_does (no := false) hM hr hs hl hw)
  · have := hty rfl; rw [ty.eq_def] at this; simp only [Option.some.injEq] at this
    cases hw with | not hw => exact bl rfl this.symm (not_does hM hr hs hl hw)
  · have := hty rfl; rw [ty.eq_def] at this; simp only [Option.some.injEq] at this; subst this
    exact and_does hq hr hs hl hw
  · have := hty rfl; rw [ty.eq_def] at this; simp only [Option.some.injEq] at this; subst this
    exact or_does hq hr hs hl hw
  · exact call_does hM hr hs hl (hty rfl) hw
  · have := host_does (sure := sure) hM hr hs hl (hty rfl) hw
    unfold exForm at this; exact this
  · exact .none
  · exact .none
  · exact .none
  · exact op_does hM hr hs hl ht hw

/-- An expression's Go gives what the expression gives, after the statements that it needs. -/
theorem ex_does (hM : World W K M) : ∀ n, Good W K M (ex n)
  | 0 => fun _ _ _ _ _ _ _ _ _ _ _ => .none
  | n + 1 => fun c sure t e s ρ σ w hs hl hw => by
    unfold ex; split
    · rename_i ht; simp only [Bool.or_eq_true, decide_eq_true_eq] at ht
      exact form_does (ex_quiet n) hM (ex_does hM n) hs hl ht hw
    · exact .none

end Leanto.Backend.Go.Tree
