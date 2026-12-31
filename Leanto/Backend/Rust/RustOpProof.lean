import Leanto.Backend.Rust.RustDataProof
import Leanto.Backend.Typed.OpsProof
/-!
# Operations of text, characters, machine numbers, lists and arrays

Each function of the runtime gives, on values that are the same, what the proved tree's operation gives.
-/
namespace Leanto.Backend.Rust.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Leanto.Backend.Tree
open Read Model
open Correctness.Runtime.Rust (Z.ofNat_spec Z.toNat_spec)
attribute [local instance] rustLang rustOps

section
variable {W : W} {t : Ty} {d : Data} {w : J} {v : Val} {c : Cx}

/-! ## Values by their types -/

/-- Values of one type. -/
abbrev Alls (W : Tree.W) := Backend.Tree.Alls (SameL W)

/-! ## Lists -/

/-- A list of `u`, as the lists of both sides. -/
theorem same_elems (hc : c.w = W) (hW : W.ok = true) {u} (hu : elemOf c t = some u) (h : Same W t w v) :
    ∃ js vs, w.list? = some js ∧ v = .list vs ∧ Alls W u js vs := by
  obtain ⟨d, n, k, hd, hc', hk⟩ := elem_of hc hW hu
  exact list_each hW hd (hk.resolve_right fun h => (W.fine hW hd).noChars h.1) hc' h
theorem elems_same (hc : c.w = W) (hW : W.ok = true) {u js vs} (hu : elemOf c t = some u) (h : Alls W u js vs) : Same W t (jlist js) (.list vs) := by
  obtain ⟨d, n, k, hd, hc', hk⟩ := elem_of hc hW hu
  exact list_of hd (hk.resolve_right fun h => (W.fine hW hd).noChars h.1) hc' h

theorem each_chars : ∀ cs : List Char, Alls W .char (cs.map fun c => .num c.toNat) (cs.map fun c => .chr c.toNat)
  | [] => .nil
  | c :: cs => .cons (.chr (valid_char c)) (each_chars cs)
theorem chars_each {js vs} (h : Alls W .char js vs) : ∃ ns, J.nums? js = some ns ∧ ns.all (fun n => decide n.isValidChar) = true ∧ chars vs = some (ns.map Char.ofNat) :=
  Alls.ind (P := fun js vs => ∃ ns, J.nums? js = some ns ∧ ns.all (fun n => decide n.isValidChar) = true ∧ chars vs = some (ns.map Char.ofNat))
    ⟨[], rfl, rfl, rfl⟩ (fun h _ ⟨ns, a, b, e⟩ => by
      obtain ⟨n, hn, rfl, rfl⟩ := same_chr h
      exact ⟨n :: ns, by simp [J.nums?, a], by simp [hn] at b ⊢; exact b, by simp [chars, hn, e]⟩) h

/-! ## The runtime's functions -/

theorem rt_strLt {ws vs} (h : SameL W [.str, .str] ws vs) (ho : rsop .strLt ws = some w) : ∃ v, Model.rt "str_lt" vs = some v ∧ Same W boolTy w v := by
  obtain ⟨_, _, _, _, rfl, rfl, h1, h⟩ := one_args h
  obtain ⟨_, _, _, _, rfl, rfl, h2, h⟩ := one_args h
  obtain ⟨rfl, rfl⟩ := no_args h
  obtain ⟨a, rfl, rfl⟩ := same_str h1
  obtain ⟨b, rfl, rfl⟩ := same_str h2
  simp only [rsop, Option.some.injEq] at ho; subst ho
  refine ⟨_, by simp only [Model.rt, ite_true]; rfl, ?_⟩
  rw [Go.runeLt_eq, show decide (a.toList < b.toList) = decide (a < b) from decide_eq_decide.mpr String.toList_lt_toList_iff]; exact .bool
theorem rt_chars (hc : c.w = W) (hW : W.ok = true) (hu : elemOf c t = some .char) {ws vs} (h : SameL W [.str] ws vs) (ho : rsop .strChars ws = some w) :
    ∃ v, Model.rt "chars" vs = some v ∧ Same W t w v := by
  obtain ⟨_, _, _, _, rfl, rfl, h1, h⟩ := one_args h
  obtain ⟨rfl, rfl⟩ := no_args h
  obtain ⟨a, rfl, rfl⟩ := same_str h1
  simp only [rsop, Option.some.injEq] at ho; subst ho
  exact ⟨_, by simp only [Model.rt, ite_true], elems_same hc hW hu (each_chars _)⟩
theorem rt_string (hc : c.w = W) (hW : W.ok = true) (hu : elemOf c t = some .char) {ws vs} (h : SameL W [t] ws vs) (ho : rsop .strOfChars ws = some w) :
    ∃ v, Model.rt "string" vs = some v ∧ Same W .str w v := by
  obtain ⟨_, _, _, _, rfl, rfl, h1, h⟩ := one_args h
  obtain ⟨rfl, rfl⟩ := no_args h
  obtain ⟨js, vs, a, rfl, b⟩ := same_elems hc hW hu h1
  obtain ⟨ns, e1, e2, e3⟩ := chars_each b
  simp only [rsop, a, e1, e2, Option.bind_eq_bind, Option.bind_some, ite_true, Option.some.injEq] at ho; subst ho
  exact ⟨_, by simp only [Model.rt, ite_true, e3]; rfl, .str⟩
theorem rt_charOf {ws vs} (h : SameL W [.nat] ws vs) (ho : rsop .charOfNat ws = some w) : ∃ v, Model.rt "char_of_nat" vs = some v ∧ Same W .char w v := by
  obtain ⟨_, _, _, _, rfl, rfl, h1, h⟩ := one_args h
  obtain ⟨rfl, rfl⟩ := no_args h
  obtain ⟨a, rfl, rfl⟩ := same_nat h1
  simp only [rsop, Option.some.injEq] at ho; subst ho
  refine ⟨_, by simp only [Model.rt, ite_true]; rfl, ?_⟩
  rw [← ofNat_eq]; exact .chr (valid_char _)
theorem rt_array (hc : c.w = W) (hW : W.ok = true) {u} (hu : elemOf c t = some u) {ws vs} (h : SameL W [t] ws vs) (ho : rsop .arrOfList ws = some w) :
    ∃ v, Model.rt "array" vs = some v ∧ Same W (.arr u) w v := by
  obtain ⟨_, _, _, _, rfl, rfl, h1, h⟩ := one_args h
  obtain ⟨rfl, rfl⟩ := no_args h
  obtain ⟨js, vs, a, rfl, b⟩ := same_elems hc hW hu h1
  simp only [rsop, a, Option.map_some, Option.some.injEq] at ho; subst ho
  exact ⟨_, by simp [Model.rt], .arr b⟩
theorem rt_listOf (hc : c.w = W) (hW : W.ok = true) {u} (hu : elemOf c t = some u) {ws vs} (h : SameL W [.arr u] ws vs) (ho : rsop .arrToList ws = some w) :
    ∃ v, Model.rt "list_of" vs = some v ∧ Same W t w v := by
  obtain ⟨_, _, _, _, rfl, rfl, h1, h⟩ := one_args h
  obtain ⟨rfl, rfl⟩ := no_args h
  obtain ⟨js, vs, rfl, rfl, b⟩ := same_arr h1
  simp only [rsop, Option.some.injEq] at ho; subst ho
  exact ⟨_, by simp only [Model.rt, ite_true], elems_same hc hW hu b⟩
theorem rt_reverse (hc : c.w = W) (hW : W.ok = true) {u} (hu : elemOf c t = some u) {ws vs} (h : SameL W [t, t] ws vs) (ho : rsop .listRevAppend ws = some w) :
    ∃ v, Model.rt "reverse_onto" vs = some v ∧ Same W t w v := by
  obtain ⟨_, _, _, _, rfl, rfl, h1, h⟩ := one_args h
  obtain ⟨_, _, _, _, rfl, rfl, h2, h⟩ := one_args h
  obtain ⟨rfl, rfl⟩ := no_args h
  obtain ⟨js, vs, a, rfl, b⟩ := same_elems hc hW hu h1
  obtain ⟨js', vs', a', rfl, b'⟩ := same_elems hc hW hu h2
  simp only [rsop, a, a', Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at ho; subst ho
  exact ⟨_, by simp only [Model.rt, ite_true], elems_same hc hW hu (b.reverse.append b')⟩
theorem rt_reverse1 (hc : c.w = W) (hW : W.ok = true) {u} (hu : elemOf c t = some u) {j vs} (h : SameL W [t] [j] vs) (ho : rsop .listRevAppend [j, .null] = some w) :
    ∃ v, Model.rt "reverse" vs = some v ∧ Same W t w v := by
  obtain ⟨_, _, _, _, e, rfl, h1, h⟩ := one_args h
  obtain ⟨rfl, rfl⟩ := no_args h
  cases e
  obtain ⟨js, vs, a, rfl, b⟩ := same_elems hc hW hu h1
  simp only [rsop, a, J.list?, Option.bind_eq_bind, Option.bind_some, Option.some.injEq, List.append_nil] at ho; subst ho
  exact ⟨_, by simp [Model.rt], elems_same hc hW hu b.reverse⟩
theorem rt_append {u} {ws vs} (h : SameL W [.arr u, .arr u] ws vs) (ho : rsop .arrAppend ws = some w) : ∃ v, Model.rt "append" vs = some v ∧ Same W (.arr u) w v := by
  obtain ⟨_, _, _, _, rfl, rfl, h1, h⟩ := one_args h
  obtain ⟨_, _, _, _, rfl, rfl, h2, h⟩ := one_args h
  obtain ⟨rfl, rfl⟩ := no_args h
  obtain ⟨js, vs, rfl, rfl, b⟩ := same_arr h1
  obtain ⟨js', vs', rfl, rfl, b'⟩ := same_arr h2
  simp only [rsop, Option.some.injEq] at ho; subst ho
  exact ⟨.arr _, by simp only [Model.rt, ite_true], .arr (b.append b')⟩
theorem rt_slice {u} {ws vs} (h : SameL W [.arr u, .nat, .nat] ws vs) (ho : rsop .arrSlice ws = some w) : ∃ v, Model.rt "slice" vs = some v ∧ Same W (.arr u) w v := by
  obtain ⟨_, _, _, _, rfl, rfl, h1, h⟩ := one_args h
  obtain ⟨_, _, _, _, rfl, rfl, h2, h⟩ := one_args h
  obtain ⟨_, _, _, _, rfl, rfl, h3, h⟩ := one_args h
  obtain ⟨rfl, rfl⟩ := no_args h
  obtain ⟨js, vs, rfl, rfl, b⟩ := same_arr h1
  obtain ⟨i, rfl, rfl⟩ := same_nat h2
  obtain ⟨k, rfl, rfl⟩ := same_nat h3
  simp only [rsop, Option.some.injEq, (natOf_spec _).2] at ho; subst ho
  exact ⟨.arr _, by simp only [Model.rt, ite_true], .arr ((b.drop _).take _)⟩
theorem rt_push {u} {j a vs} (h : SameL W [u, .arr u] [j, a] vs) (ho : rsop .arrPush [a, j] = some w) : ∃ v, Model.rt "push" vs = some v ∧ Same W (.arr u) w v := by
  obtain ⟨_, _, v, _, e, rfl, h1, h⟩ := one_args h; cases e
  obtain ⟨_, _, _, _, e, rfl, h2, h⟩ := one_args h; cases e
  obtain ⟨_, rfl⟩ := no_args h
  obtain ⟨js, vs, rfl, rfl, b⟩ := same_arr h2
  simp only [rsop, Option.some.injEq] at ho; subst ho
  exact ⟨.arr (vs ++ [v]), by cases v <;> simp [Model.rt], .arr (b.append (.cons h1 .nil))⟩
theorem rt_set {u} {i j a vs} (h : SameL W [.nat, u, .arr u] [i, j, a] vs) (ho : rsop .arrSet [a, i, j] = some w) : ∃ v, Model.rt "set" vs = some v ∧ Same W (.arr u) w v := by
  obtain ⟨_, _, _, _, e, rfl, h1, h⟩ := one_args h; cases e
  obtain ⟨_, _, v, _, e, rfl, h2, h⟩ := one_args h; cases e
  obtain ⟨_, _, _, _, e, rfl, h3, h⟩ := one_args h; cases e
  obtain ⟨_, rfl⟩ := no_args h
  obtain ⟨n, rfl, rfl⟩ := same_nat h1
  obtain ⟨js, vs, rfl, rfl, b⟩ := same_arr h3
  simp only [rsop, (natOf_spec _).2] at ho; split at ho <;> cases ho
  rename_i hn
  exact ⟨.arr (vs.set n v), by have := b.length; simp [Model.rt]; omega, .arr (b.set h2 n)⟩
end

/-! ## Each operation's tree -/

variable [JHost] {W : W} {K : Calls} {M : Module} {r : Rec} {c : Cx} {ρ : JEnv} {σ : Model.Env} {t : Ty} {w : J}

omit [JHost] in
private theorem rust_all_eq (r' : Ty → JE → Option RE) : ∀ ts es, all r' ts es = Typed.Eff.opt.all r' ts es
  | [], [] => rfl
  | _ :: ts, _ :: es => by simp only [all, Typed.Eff.all, rust_all_eq r' ts es]; rfl
  | [], _ :: _ | _ :: _, [] => rfl

theorem rt_does1 {r' : Ty → JE → Option RE} (hr : rustSem.Good1 W K M c r') (hs : State W c ρ σ)
    {f ts es ws x} {Q : Val → Prop}
    (h : (do some (rt f (← all r' ts es))) = some x) (hd : DEvs K ρ es ws)
    (hf : ∀ vs, SameL W ts ws vs → ∃ v, Model.rt f vs = some v ∧ Q v) :
    ∃ v, Evals M σ x v ∧ Q v := by
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨xs, hx, rfl⟩ := h
  rw [rust_all_eq] at hx
  obtain ⟨vs, h1, h2⟩ := rustSem.all_does hr (s := ()) hs trivial hd xs hx
  obtain ⟨v, h3, h4⟩ := hf vs h2
  refine ⟨v, ev_static h1 ?_, h4⟩
  match vs with
  | [] | _ :: _ :: _ => simpa [static] using h3
  | [v'] =>
    simp only [static]; by_cases e1 : f = "from"
    · subst e1; unfold Model.rt at h3; revert h3; split <;> simp
    · by_cases e2 : f = "lit"
      · subst e2; unfold Model.rt at h3; revert h3; split <;> simp
      · simpa [e1, e2] using h3

theorem fn_does1 {r' : Ty → JE → Option RE} (hr : rustSem.Good1 W K M c r') (hs : State W c ρ σ)
    {f ts es o x} (h : (do some (rt f (← all r' ts es))) = some x)
    (hf : ∀ {ws vs w}, SameL W ts ws vs → rsop o ws = some w → ∃ v, Model.rt f vs = some v ∧ Same W t w v) :
    Does W K M ρ σ t (.prim o es) x := fun w hw => by
  obtain ⟨_, hd, hop⟩ := Typed.prim_inv hw
  exact rt_does1 hr hs h hd fun vs hv => hf hv hop

/-! ### Machine numbers -/

/-- `x` is the number `w` of `k` bits. -/
theorem u_does1 {r' : Ty → JE → Option RE} (hr : rustSem.Good1 W K M c r') (hs : State W c ρ σ) {k e x} (h : r' (.u k) e = some x) (he : DEv K ρ e w) :
    ∃ n, n < 2 ^ k ∧ w = .num n ∧ Evals M σ x (.u k n) := by
  obtain ⟨v, hv, hw⟩ := hr (.u k) e () ρ σ w hs trivial he x h
  obtain ⟨n, hn, rfl, rfl⟩ := same_u hw
  exact ⟨n, hn, rfl, hv⟩

theorem wide_does1 {r' : Ty → JE → Option RE} (hr : rustSem.Good1 W K M c r') (hs : State W c ρ σ) {k e x} (hk : ToJS.width k = true)
    (h : exWide1 r' k e = some x) (he : DEv K ρ e w) :
    ∃ n, n < 2 ^ k ∧ w = .num n ∧ Evals M σ x (.u k n) := by
  unfold exWide1 at h; split at h
  · split at h <;> cases h
    rename_i e; subst e
    exact ⟨_, Nat.mod_lt _ (Nat.two_pow_pos _), Typed.lit_num (L := rustOps) (fun _ _ => rfl) (fun _ _ => rfl) hk he, ev_uint (Nat.mod_lt _ (Nat.two_pow_pos _))⟩
  · exact u_does1 hr hs h he

theorem u_ops1 {r' : Ty → JE → Option RE} (hr : rustSem.Good1 W K M c r') (hs : State W c ρ σ) {k a b m x o} {f : Nat → Nat → Nat} (hk : ToJS.width k = true)
    (h : (do some (.method (← exWide1 r' k a) m [← r' (.u k) b])) = some x)
    (ho : ∀ i j, i < 2 ^ k → j < 2 ^ k → rsop o [.num i, .num j] = some (.num (f i j)) ∧ f i j < 2 ^ k ∧ method (.u k i) m [.u k j] = some (.u k (f i j))) :
    Does W K M ρ σ (.u k) (.prim o [a, b]) x := by
  intro w hw
  obtain ⟨_, hd, hop⟩ := Typed.prim_inv hw
  obtain ⟨_, _, rfl, d1, d2⟩ := Typed.des2 hd
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨x, h1, y, h2, rfl⟩ := h
  obtain ⟨i, hi, rfl, e1⟩ := wide_does1 hr hs hk h1 d1
  obtain ⟨j, hj, rfl, e2⟩ := u_does1 hr hs h2 d2
  obtain ⟨a1, a2, a3⟩ := ho i j hi hj
  change rsop o _ = some w at hop
  rw [a1] at hop; cases hop
  exact ⟨_, ev_method e1 (evl_one e2) a3, .u a2⟩

omit [JHost] in
theorem like_u {k n m : Nat} (hk : k ≠ 0) (h : n < 2 ^ k) : like (.u k m) (.lit n) = some (.u k n) := by
  simp only [like, hk, ite_false]; rw [ite_eq_left]; rfl
  refine ⟨by omega, ?_⟩; exact_mod_cast h

omit [JHost] in
theorem cast_ev {k n : Nat} {x v} (hk : ToJS.width k = true) (hv : v = .chr n ∨ ∃ k', v = .u k' n) (h : Evals M σ x v) :
    Evals M σ (.cast x ("u" ++ toString k)) (.u k (n % 2 ^ k)) := by
  refine ev_cast h ?_
  have : Model.width ("u" ++ toString k) = some k := by rcases width_is hk with rfl | rfl | rfl | rfl <;> decide
  rcases hv with rfl | ⟨k', rfl⟩ <;> simp only [Model.cast, this, Option.bind_eq_bind, Option.bind_some]

omit [JHost] in
theorem toNat_ev {k n : Nat} {x} (_hn : n < 2 ^ 64) (h : Evals M σ x (.u k n)) : Evals M σ (call ["Nat", "from"] [x]) (.nat n) :=
  ev_static (evl_one h) (by simp [static])

/-! ### Numbers, text and arrays -/

theorem strEq_does1 {r' : Ty → JE → Option RE} (hr : rustSem.Good1 W K M c r') (hs : State W c ρ σ) {no a b x} (h : strEq1 r' no a b = some x) (hw : DEv K ρ (.prim .strEq [a, b]) w) :
    ∃ t, w = .bool t ∧ Evals M σ x (.bool (t != no)) := by
  obtain ⟨_, hd, hop⟩ := Typed.prim_inv hw
  obtain ⟨_, _, rfl, d1, d2⟩ := Typed.des2 hd
  unfold strEq1 at h; split at h
  · simp only [ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, h1, rfl⟩ := h
    obtain ⟨v, e1, hw'⟩ := hr .str a () ρ σ _ hs trivial d1 x h1
    obtain ⟨m, rfl, rfl⟩ := same_str hw'
    cases d2; cases hop
    refine ⟨_, rfl, orNot_ev (ev_method e1 evl_nil ?_)⟩
    have : m.isEmpty = decide (m = "") := by rw [Bool.eq_iff_iff]; simp
    simp [method, this]
  · simp only [Bool.false_eq_true, ite_false, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, h1, y, h2, rfl⟩ := h
    obtain ⟨v, e1, hw'⟩ := hr .str a () ρ σ _ hs trivial d1 x h1
    obtain ⟨m, rfl, rfl⟩ := same_str hw'
    obtain ⟨v, e2, hw'⟩ := hr .str b () ρ σ _ hs trivial d2 y h2
    obtain ⟨n, rfl, rfl⟩ := same_str hw'
    cases hop
    refine ⟨_, rfl, ev_bin (by cases no <;> simp) e1 e2 ?_⟩
    cases no <;> simp [binop, like, plainEq]

theorem strEq_does (hr : Good W K M r) (hs : State W c ρ σ) {no a b x} (h : strEq r c no a b = some x) (hw : DEv K ρ (.prim .strEq [a, b]) w) :
    ∃ t, w = .bool t ∧ Evals M σ x (.bool (t != no)) :=
  strEq_does1 (good_to_good1 hr) hs h hw

theorem arrGet_does1 {r' : Ty → JE → Option RE} (hr : rustSem.Good1 W K M c r') (hs : State W c ρ σ) {a i u x} (hu : (ty c a).bind arrOf = some u)
    (h : (do
      let i ← match i with | .big i _ => (if i < 2 ^ 64 then some (num i.toNat) else none) | i => do some (rt "index" [← r' .nat i])
      let t ← ty c a
      if (arrOf t).isSome then some (.index (← r' t a) i) else none) = some x) : Does W K M ρ σ u (.prim .arrGet [a, i]) x := by
  intro w hw
  obtain ⟨_, hd, hop⟩ := Typed.prim_inv hw
  obtain ⟨_, j, rfl, d1, d2⟩ := Typed.des2 hd
  simp only [Option.bind_eq_some_iff] at hu
  obtain ⟨t, ht, ha⟩ := hu
  cases Typed.arr_type ha
  have h : ∃ y, (match i with | .big i _ => (if i < 2 ^ 64 then some (num i.toNat) else none) | i => do some (rt "index" [← r' .nat i])) = some y ∧
      ∃ x', r' (.arr u) a = some x' ∧ some (RE.index x' y) = some x := by
    split at h <;> (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, ht, Option.some.injEq, exists_eq_left', arrOf, Option.isSome_some, ite_true] at h ⊢; try exact h)
    obtain ⟨y, hy, x', h1, h2⟩ := h
    exact ⟨_, ⟨y, hy, rfl⟩, x', h1, h2⟩
  obtain ⟨y, hi, x, h1, e⟩ := h; cases e
  obtain ⟨v, e1, hw'⟩ := hr (.arr u) a () ρ σ _ hs trivial d1 x h1
  obtain ⟨js, vs, rfl, rfl, b⟩ := same_arr hw'
  have key : ∃ n k, j = .rnat (natOf n) ∧ Evals M σ y k ∧ like (.u 0 0) k = some (.u 0 n) := by
    split at hi
    · rename_i i nat
      split at hi <;> cases hi
      cases d2; cases nat
      · cases hop
      · exact ⟨i.toNat, _, rfl, ev_int, by simp only [like, ite_true]; rw [ite_eq_left (by omega)]; simp; try omega⟩
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hi
      obtain ⟨y, h2, rfl⟩ := hi
      obtain ⟨v, e2, hw'⟩ := hr .nat i () ρ σ _ hs trivial d2 y h2
      obtain ⟨n, rfl, rfl⟩ := same_nat hw'
      exact ⟨n, .u 0 n, rfl, ev_static (evl_one e2) (by simp [static, Model.rt]), by simp [like]⟩
  obtain ⟨n, k, rfl, e2, hk⟩ := key
  replace hop : js[(natOf n).val]? = some w := hop
  rw [(natOf_spec n).2] at hop
  obtain ⟨v, hv, h3⟩ := b.get hop
  exact ⟨v, ev_index e1 e2 ⟨n, hk, hv⟩, h3⟩

/-! ### `Typed.OpLaws` for Rust -/

theorem rustOpLaws :
    @Typed.OpLaws Typed.Eff.opt Val (List String) (List (String × String)) RE _ rustModSpec rustSem rustOpWr
      (fun k m v => v = .u k m ∨ v = .lit m) rustLang rustOps _ W K M where
  jnat_eq _ := rfl
  jint_eq _ := rfl
  u_eq _ _ := rfl
  uOfNat_int_none _ _ := rfl
  uToNat_val k n w _ hop := by
    simp only [Lang.op, rsop] at hop; split at hop <;> cases hop
    rename_i h64; exact ⟨h64, by rw [small_nat h64]; rfl⟩
  charToNat_val n w _ hop := by
    simp only [Lang.op, rsop] at hop; split at hop <;> cases hop
    rename_i h64; exact ⟨h64, by rw [small_nat h64]; rfl⟩
  natBin_ok := fun {c r s ρ σ o t a b w} hr hs _ hres hw x hx => by
    cases o <;> simp only [Typed.natBinRes] at hres <;> try cases hres
    · exact arith_does1 hr hs (.inl rfl) (by simp) is_natAdd hx hw
    · exact arith_does1 hr hs (.inl rfl) (by simp) is_natSub hx hw
    · exact arith_does1 hr hs (.inl rfl) (by simp) is_natMul hx hw
    · exact arith_does1 hr hs (.inl rfl) (by simp) is_natDiv hx hw
    · exact arith_does1 hr hs (.inl rfl) (by simp) is_natMod hx hw
    · exact arith_does1 hr hs (.inl rfl) (by simp) is_natLt hx hw
    · exact arith_does1 hr hs (.inl rfl) (by simp) is_natLe hx hw
    · exact arith_does1 hr hs (.inl rfl) (by simp) is_natEq hx hw
  intBin_ok := fun {c r s ρ σ o t a b w} hr hs _ hres hw x hx => by
    cases o <;> simp only [Typed.intBinRes] at hres <;> try cases hres
    · exact arith_does1 hr hs (.inr rfl) (by simp) is_intAdd hx hw
    · exact arith_does1 hr hs (.inr rfl) (by simp) is_intSub hx hw
    · exact arith_does1 hr hs (.inr rfl) (by simp) is_intMul hx hw
    · exact arith_does1 hr hs (.inr rfl) (by simp) is_intDiv hx hw
    · exact arith_does1 hr hs (.inr rfl) (by simp) is_intMod hx hw
    · exact arith_does1 hr hs (.inr rfl) (by simp) is_intLt hx hw
    · exact arith_does1 hr hs (.inr rfl) (by simp) is_intLe hx hw
    · exact arith_does1 hr hs (.inr rfl) (by simp) is_intEq hx hw
  strEq_ok hr hs _ hw := fun x hx => by
    obtain ⟨b, rfl, h1⟩ := strEq_does1 hr hs hx hw
    exact ⟨_, h1, by cases b <;> exact .bool⟩
  strLt_ok hr hs _ hw := fun x hx => fn_does1 hr hs hx rt_strLt _ hw
  strAppend_ok _ _ hx hy := ev_bin (by simp) hx hy rfl
  intOfNat_ok hr hs _ hw := fun x hx => by
    dsimp only [rustOpWr] at hx
    split at hx
    · rename_i i nat
      split at hx <;> try cases hx
      rename_i h0
      obtain ⟨_, hd, hop⟩ := Typed.prim_inv hw
      obtain ⟨_, rfl, d1⟩ := Typed.des1 hd
      cases d1; cases nat
      · cases hop
      · replace hop : some (J.rint (Correctness.Runtime.Rust.Z.ofNat (natOf i.toNat))) = some _ := hop
        cases hop
        have := Z.ofNat_spec (natOf_spec i.toNat).1
        rw [(natOf_spec _).2, Int.toNat_of_nonneg h0] at this
        rw [int_uniq this]
        exact hr .int (.big i false) () _ _ _ hs trivial .big x hx
    · obtain ⟨_, hd, hop⟩ := Typed.prim_inv hw
      obtain ⟨_, rfl, d1⟩ := Typed.des1 hd
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hx
      obtain ⟨x1, h1, rfl⟩ := hx
      obtain ⟨v, e1, hw'⟩ := hr .nat _ () _ _ _ hs trivial d1 x1 h1
      obtain ⟨n, rfl, rfl⟩ := same_nat hw'
      cases hop
      have := Z.ofNat_spec (natOf_spec n).1
      rw [(natOf_spec n).2] at this
      exact ⟨.int n, ev_static (evl_one e1) (by simp [static]), by rw [int_uniq this]; exact .int⟩
  intToNat_ok _ _ hx := ev_method hx evl_nil (by simp [method])
  uLit_ok _ _ _ hn := ev_uint hn
  uCastU_ok _ _ hk hn hx := by
    dsimp only [rustOpWr]; split
    · rename_i e; have e := eq_of_beq e; subst e
      rwa [Nat.mod_eq_of_lt hn]
    · exact cast_ev hk (.inr ⟨_, rfl⟩) hx
  uCastChar_ok := fun {c s ρ σ k n x} _ _ hk hv hx => by
    dsimp only [Held.chr, Held.u, rustOpWr] at hx ⊢
    have h32 : n < 2 ^ 32 := by unfold Nat.isValidChar at hv; omega
    have e2 : Evals M σ (.cast x "u32") (.u 32 n) := by
      have := cast_ev (k := 32) (by decide) (.inl rfl) hx; rwa [Nat.mod_eq_of_lt h32] at this
    split
    · rename_i e; have e := eq_of_beq e; subst e
      rwa [Nat.mod_eq_of_lt h32]
    · exact cast_ev hk (.inr ⟨_, rfl⟩) e2
  uFromNat_ok _ _ hk hx := by
    refine ev_method hx evl_nil ?_
    rcases width_is hk with rfl | rfl | rfl | rfl
    · rw [show "to_u" ++ toString 8 ++ "_wrapping" = "to_u8_wrapping" by decide]; simp [method, wrapping]
    · rw [show "to_u" ++ toString 16 ++ "_wrapping" = "to_u16_wrapping" by decide]; simp [method, wrapping]
    · rw [show "to_u" ++ toString 32 ++ "_wrapping" = "to_u32_wrapping" by decide]; simp [method, wrapping]
    · rw [show "to_u" ++ toString 64 ++ "_wrapping" = "to_u64_wrapping" by decide]; simp [method, wrapping]
  uToNat_ok _ _ _ _ h64 hx := by
    dsimp only [rustOpWr]; split
    · exact toNat_ev h64 hx
    · have := cast_ev (k := 64) (by decide) (.inr ⟨_, rfl⟩) hx
      rw [Nat.mod_eq_of_lt h64] at this
      exact toNat_ev h64 this
  charToNat_ok _ _ _ h64 hx := by
    have := cast_ev (k := 64) (by decide) (.inl rfl) hx
    rw [Nat.mod_eq_of_lt h64] at this
    exact toNat_ev h64 this
  uBin_ok := fun {c r s ρ σ k o a b w} hr hs _ ho hw x hx => by
    rcases ho with rfl | rfl | rfl | rfl
    · dsimp only [rustOpWr] at hx; split at hx <;> try cases hx
      rename_i hk
      exact u_ops1 (k := k) (f := fun i j => (i + j) % 2 ^ k) hr hs hk hx (fun i j _ _ => ⟨rfl, Typed.mod_lt', by simp [method, like]⟩) w hw
    · dsimp only [rustOpWr] at hx; split at hx <;> try cases hx
      rename_i hk
      exact u_ops1 (k := k) (f := fun i j => (((i : Int) - j) % 2 ^ k).toNat) hr hs hk hx
        (fun i j _ hj => ⟨rfl, by rw [sub_mod hj, Int.toNat_natCast]; exact Typed.mod_lt', by simp [method, like]⟩) w hw
    · dsimp only [rustOpWr] at hx; split at hx <;> try cases hx
      rename_i hk
      exact u_ops1 (k := k) (f := fun i j => i * j % 2 ^ k) hr hs hk hx (fun i j _ _ => ⟨rfl, Typed.mod_lt', by simp [method, like]⟩) w hw
    · dsimp only [rustOpWr] at hx
      obtain ⟨_, hd, hop⟩ := Typed.prim_inv hw
      obtain ⟨_, _, rfl, d1, d2⟩ := Typed.des2 hd
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hx
      obtain ⟨x1, h1, y1, h2, rfl⟩ := hx
      obtain ⟨i, hi, rfl, e1⟩ := u_does1 hr hs h1 d1
      obtain ⟨j, hj, rfl, e2⟩ := u_does1 hr hs h2 d2
      cases hop
      exact ⟨_, ev_bin (by simp) e1 e2 (by simp [binop, like]), .u (Nat.xor_lt_two_pow hi hj)⟩
  shrLeft_ok hr hs _ hk d1 := fun x hx => by
    obtain ⟨n, hn, rfl, ev⟩ := wide_does1 hr hs hk hx d1
    exact ⟨_, ev, .u hn⟩
  shrLit_ok _ _ _ _ := ⟨_, ev_int, .inr rfl⟩
  shrMask_ok _ _ hk _ hy := by
    dsimp only [Held.u, rustOpWr] at hy ⊢
    have h0 := (width_le hk).1
    exact ⟨_, ev_bin (by simp) hy ev_int (by unfold binop; rw [like_u (by omega) (Typed.small_width hk (by omega)).2]; simp [like, mask hk]), .inl rfl⟩
  shrJoin_ok _ _ hk _ hm hx hy hsh := by
    dsimp only [Held.u, rustOpWr] at hx hy ⊢
    have h0 := (width_le hk).1
    refine ev_bin (by simp) hx hy ?_
    rcases hsh with rfl | rfl
    · simp [binop, like, hm]
    · unfold binop; rw [like_u (by omega) (Typed.small_width hk hm).2]; simp [like, hm]
  strChars_ok hr hs _ hw := fun x hx => by
    dsimp only [rustOpWr] at hx; split at hx <;> try cases hx
    rename_i hu; exact fn_does1 hr hs hx (rt_chars hs.w hs.ok hu) _ hw
  strOfChars_ok hr hs _ hw := fun x hx => by
    dsimp only [rustOpWr] at hx; split at hx <;> try cases hx
    rename_i hu; exact fn_does1 hr hs hx (rt_string hs.w hs.ok hu) _ hw
  natRepr_ok _ _ hx := ev_method hx evl_nil (by simp [method])
  charOfNat_ok _ _ hx := ev_static (evl_one hx) (by simp [static, Model.rt])
  arrEmpty_ok _ _ := ev_static evl_nil (by simp [static])
  arrSize_ok _ _ hx := ev_method hx evl_nil (by simp [method])
  arrGet_ok hr hs _ hu hw := fun x hx => arrGet_does1 hr hs hu hx _ hw
  arrSet_ok hr hs _ hw := fun x hx => by
    dsimp only [rustOpWr] at hx; split at hx <;> try cases hx
    obtain ⟨_, hd, hop⟩ := Typed.prim_inv hw
    obtain ⟨_, _, _, rfl, d1, d2, d3⟩ := Typed.des3 hd
    exact rt_does1 hr hs hx (.cons d2 (.cons d3 (.cons d1 .nil))) fun vs hv => rt_set hv hop
  arrPush_ok hr hs _ hw := fun x hx => by
    dsimp only [rustOpWr] at hx; split at hx <;> try cases hx
    obtain ⟨_, hd, hop⟩ := Typed.prim_inv hw
    obtain ⟨_, _, rfl, d1, d2⟩ := Typed.des2 hd
    exact rt_does1 hr hs hx (.cons d2 (.cons d1 .nil)) fun vs hv => rt_push hv hop
  arrAppend_ok hr hs _ hw := fun x hx => fn_does1 hr hs hx rt_append _ hw
  arrSlice_ok hr hs _ hw := fun x hx => fn_does1 hr hs hx rt_slice _ hw
  arrOfList_ok hr hs _ hu hw := fun x hx => fn_does1 hr hs hx (rt_array hs.w hs.ok hu) _ hw
  arrToList_ok hr hs _ hu hw := fun x hx => fn_does1 hr hs hx (rt_listOf hs.w hs.ok hu) _ hw
  listRev_ok hr hs _ hu hw := fun x hx => by
    obtain ⟨_, hd, hop⟩ := Typed.prim_inv hw
    obtain ⟨_, _, rfl, d1, d2⟩ := Typed.des2 hd; cases d2
    exact rt_does1 hr hs hx (.cons d1 .nil) fun vs hv => rt_reverse1 hs.w hs.ok hu hv hop
  listRevOnto_ok hr hs _ hu hw := fun x hx => fn_does1 hr hs hx (rt_reverse hs.w hs.ok hu) _ hw

theorem op_does (hr : Good W K M r) (hs : State W c ρ σ) {o es x} (ht : loose (.prim o es) = true ∨ ty c (.prim o es) = some t)
    (h : exOp r c t o es = some x) : Does W K M ρ σ t (.prim o es) x := fun w hw =>
  @Typed.op_does Typed.Eff.opt Val (List String) (List (String × String)) RE _ rustModSpec rustSem rustOpWr (fun k m v => v = .u k m ∨ v = .lit m) rustLang rustOps _
    W K M c (r c) ρ σ () rustOpLaws (good_to_good1 hr) hs trivial t o es w ht hw x h

end Leanto.Backend.Rust.Tree
