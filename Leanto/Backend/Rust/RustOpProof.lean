import Leanto.Backend.Rust.RustDataProof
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
attribute [local instance] rustLang

section
variable {W : W} {t : Ty} {d : Data} {w : J} {v : Val} {c : Cx}

/-! ## Values by their types -/

theorem same_chr (h : Same W .char w v) : ∃ n : Nat, n.isValidChar ∧ w = .num n ∧ v = .chr n := by
  cases h with | chr h => exact ⟨_, h, rfl, rfl⟩ | _ => simp_all [Tree.W.data]
theorem same_u {k} (h : Same W (.u k) w v) : ∃ n, n < 2 ^ k ∧ w = .num n ∧ v = .u k n := by
  cases h with | u h => exact ⟨_, h, rfl, rfl⟩ | _ => simp_all [Tree.W.data]
/-- Values of one type. -/
def Each (W : Tree.W) (u : Ty) (js : List J) (vs : List Val) : Prop := SameL W (List.replicate js.length u) js vs
theorem same_arr {u} (h : Same W (.arr u) w v) : ∃ js vs, w = .arr js ∧ v = .arr vs ∧ Each W u js vs := by
  cases h with | arr h => exact ⟨_, _, rfl, rfl, h⟩ | _ => simp_all [Tree.W.data]
theorem Each.nil {u} : Each W u [] [] := SameL.nil
theorem Each.cons {u j js v vs} (h : Same W u j v) (hs : Each W u js vs) : Each W u (j :: js) (v :: vs) := SameL.cons h hs
theorem Each.ind {u} {P : List J → List Val → Prop} (h0 : P [] []) (h1 : ∀ {j js v vs}, Same W u j v → Each W u js vs → P js vs → P (j :: js) (v :: vs)) :
    ∀ {js vs}, Each W u js vs → P js vs
  | [], _, h => by cases h; exact h0
  | _ :: _, _, h => by cases h with | cons a b => exact h1 a b (Each.ind h0 h1 b)
theorem Each.length {u js vs} (h : Each W u js vs) : js.length = vs.length := (SameL.length h).2
theorem Each.append {u js vs js' vs'} (h : Each W u js vs) (h' : Each W u js' vs') : Each W u (js ++ js') (vs ++ vs') :=
  Each.ind (P := fun js vs => Each W u (js ++ js') (vs ++ vs')) h' (fun a _ b => .cons a b) h
theorem Each.reverse {u js vs} (h : Each W u js vs) : Each W u js.reverse vs.reverse :=
  Each.ind (P := fun js vs => Each W u js.reverse vs.reverse) .nil (fun a _ b => by
    rw [List.reverse_cons, List.reverse_cons]; exact b.append (.cons a .nil)) h
theorem Each.drop {u} : ∀ {js vs} (n : Nat), Each W u js vs → Each W u (js.drop n) (vs.drop n)
  | _, _, 0, h => h
  | [], _, _ + 1, h => by cases h; exact .nil
  | _ :: _, _, n + 1, h => by cases h with | cons a b => exact Each.drop n b
theorem Each.take {u} : ∀ {js vs} (n : Nat), Each W u js vs → Each W u (js.take n) (vs.take n)
  | _, _, 0, _ => .nil
  | [], _, _ + 1, h => by cases h; exact .nil
  | _ :: _, _, n + 1, h => by cases h with | cons a b => exact .cons a (Each.take n b)
theorem Each.set {u j v} (hj : Same W u j v) : ∀ {js vs} (n : Nat), Each W u js vs → Each W u (js.set n j) (vs.set n v)
  | [], _, _, h => by cases h; exact .nil
  | _ :: _, _, 0, h => by cases h with | cons a b => exact .cons hj b
  | _ :: _, _, n + 1, h => by cases h with | cons a b => exact .cons a (Each.set hj n b)
theorem Each.get {u js vs} (h : Each W u js vs) {i : Nat} {j} (hi : js[i]? = some j) : ∃ v, vs[i]? = some v ∧ Same W u j v := by
  have hl := (List.getElem?_eq_some_iff.1 hi).1
  obtain ⟨j', v, h1, h2, h3⟩ := sameL_get h (i := i) (t := u) (by simp [hl])
  rw [hi] at h1; cases h1; exact ⟨v, h2, h3⟩

/-! ## Lists -/

/-- What a list's type is. -/
theorem elem_of (hc : c.w = W) (hW : W.ok = true) {u} (h : elemOf c t = some u) :
    ∃ d n k, W.data t = some d ∧ d.kind = .list ∧ d.ctors = [n, (k, [("head", u), ("tail", t)])] := by
  have hd : c.data t = W.data t := by rw [← hc]; cases t <;> rfl
  simp only [Backend.Tree.elemOf, Option.bind_eq_bind, Option.bind_eq_some_iff, hd] at h
  obtain ⟨d, hd, h⟩ := h
  split at h <;> try cases h
  rename_i hk
  have hk : d.kind = .list := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hk
    exact hk.resolve_right (W.fine hW hd).noChars
  obtain ⟨n, k, u', hc'⟩ := (W.fine hW hd).list hk
  rw [hc'] at h; simp at h; subst h
  exact ⟨d, _, k, hd, hk, hc'⟩
theorem list_of {d n k u js vs} (hd : W.data t = some d) (hk : d.kind = .list) (hc : d.ctors = [n, (k, [("head", u), ("tail", t)])])
    (h : Each W u js vs) : Same W t (jlist js) (.list vs) :=
  Each.ind (P := fun js vs => Same W t (jlist js) (.list vs)) (.nil hd hk) (fun a _ b => .cons hd hk hc a b) h
theorem list_each (hW : W.ok = true) {d n k u} (hd : W.data t = some d) (hk : d.kind = .list) (hc : d.ctors = [n, (k, [("head", u), ("tail", t)])]) :
    ∀ {vs w}, Same W t w (.list vs) → ∃ js, w.list? = some js ∧ Each W u js vs
  | [], _, h => by
    rcases same_list hW h hd hk with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, e, _⟩
    · exact ⟨[], rfl, .nil⟩
    · cases e
  | _ :: vs, _, h => by
    rcases same_list hW h hd hk with ⟨_, e⟩ | ⟨_, _, _, _, _, _, _, hc', rfl, e, h1, h2⟩
    · cases e
    · cases e; rw [hc] at hc'; simp at hc'; obtain ⟨_, _, rfl⟩ := hc'
      obtain ⟨js, a, b⟩ := list_each hW hd hk hc h2
      exact ⟨_, by simp [J.list?, a], .cons h1 b⟩
/-- A list of `u`, as the lists of both sides. -/
theorem same_elems (hc : c.w = W) (hW : W.ok = true) {u} (hu : elemOf c t = some u) (h : Same W t w v) :
    ∃ js vs, w.list? = some js ∧ v = .list vs ∧ Each W u js vs := by
  obtain ⟨d, n, k, hd, hk, hc'⟩ := elem_of hc hW hu
  have : ∃ vs, v = .list vs := by rcases same_list hW h hd hk with ⟨_, e⟩ | ⟨_, _, _, _, _, _, _, _, _, e, _⟩ <;> exact ⟨_, e⟩
  obtain ⟨vs, rfl⟩ := this
  obtain ⟨js, a, b⟩ := list_each hW hd hk hc' h
  exact ⟨js, vs, a, rfl, b⟩
theorem elems_same (hc : c.w = W) (hW : W.ok = true) {u js vs} (hu : elemOf c t = some u) (h : Each W u js vs) : Same W t (jlist js) (.list vs) := by
  obtain ⟨d, n, k, hd, hk, hc'⟩ := elem_of hc hW hu
  exact list_of hd hk hc' h

theorem each_chars : ∀ cs : List Char, Each W .char (cs.map fun c => .num c.toNat) (cs.map fun c => .chr c.toNat)
  | [] => .nil
  | c :: cs => .cons (.chr (valid_char c)) (each_chars cs)
theorem chars_each {js vs} (h : Each W .char js vs) : ∃ ns, J.nums? js = some ns ∧ ns.all (fun n => decide n.isValidChar) = true ∧ chars vs = some (ns.map Char.ofNat) :=
  Each.ind (P := fun js vs => ∃ ns, J.nums? js = some ns ∧ ns.all (fun n => decide n.isValidChar) = true ∧ chars vs = some (ns.map Char.ofNat))
    ⟨[], rfl, rfl, rfl⟩ (fun h _ ⟨ns, a, b, e⟩ => by
      obtain ⟨n, hn, rfl, rfl⟩ := same_chr h
      exact ⟨n :: ns, by simp [J.nums?, a], by simp [hn] at b ⊢; exact b, by simp [chars, hn, e]⟩) h

/-! ## The runtime's functions -/

theorem one_args {ts ws vs t} (h : SameL W (t :: ts) ws vs) : ∃ j js v vs', ws = j :: js ∧ vs = v :: vs' ∧ Same W t j v ∧ SameL W ts js vs' := by
  cases h with | cons a b => exact ⟨_, _, _, _, rfl, rfl, a, b⟩
theorem no_args {ws vs} (h : SameL W [] ws vs) : ws = [] ∧ vs = [] := by cases h; exact ⟨rfl, rfl⟩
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
  exact ⟨_, by simp only [Model.rt, ite_true], .arr (b.append b')⟩
theorem rt_slice {u} {ws vs} (h : SameL W [.arr u, .nat, .nat] ws vs) (ho : rsop .arrSlice ws = some w) : ∃ v, Model.rt "slice" vs = some v ∧ Same W (.arr u) w v := by
  obtain ⟨_, _, _, _, rfl, rfl, h1, h⟩ := one_args h
  obtain ⟨_, _, _, _, rfl, rfl, h2, h⟩ := one_args h
  obtain ⟨_, _, _, _, rfl, rfl, h3, h⟩ := one_args h
  obtain ⟨rfl, rfl⟩ := no_args h
  obtain ⟨js, vs, rfl, rfl, b⟩ := same_arr h1
  obtain ⟨i, rfl, rfl⟩ := same_nat h2
  obtain ⟨k, rfl, rfl⟩ := same_nat h3
  simp only [rsop, Option.some.injEq, (natOf_spec _).2] at ho; subst ho
  exact ⟨_, by simp only [Model.rt, ite_true], .arr ((b.drop _).take _)⟩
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

theorem prim_inv {o es} (h : DEv K ρ (.prim o es) w) : ∃ ws, DEvs K ρ es ws ∧ rsop o ws = some w := by
  cases h with | prim h ho => exact ⟨_, h, ho⟩
theorem des1 {a ws} (h : DEvs K ρ [a] ws) : ∃ j, ws = [j] ∧ DEv K ρ a j := by
  cases h with | cons h1 h => cases h; exact ⟨_, rfl, h1⟩
theorem des2 {a b ws} (h : DEvs K ρ [a, b] ws) : ∃ j j', ws = [j, j'] ∧ DEv K ρ a j ∧ DEv K ρ b j' := by
  cases h with | cons h1 h => obtain ⟨_, rfl, h2⟩ := des1 h; exact ⟨_, _, rfl, h1, h2⟩
theorem des3 {a b d ws} (h : DEvs K ρ [a, b, d] ws) : ∃ j j' j2, ws = [j, j', j2] ∧ DEv K ρ a j ∧ DEv K ρ b j' ∧ DEv K ρ d j2 := by
  cases h with | cons h1 h => obtain ⟨_, _, rfl, h2, h3⟩ := des2 h; exact ⟨_, _, _, rfl, h1, h2, h3⟩

/-! ### Machine numbers -/

/-- `x` is the number `w` of `k` bits. -/
theorem u_does (hr : Good W K M r) (hs : State W c ρ σ) {k e x} (h : r c (.u k) e = some x) (he : DEv K ρ e w) :
    ∃ n, n < 2 ^ k ∧ w = .num n ∧ Evals M σ x (.u k n) := by
  obtain ⟨v, hv, hw⟩ := hr _ _ _ _ _ _ hs h _ he
  obtain ⟨n, hn, rfl, rfl⟩ := same_u hw
  exact ⟨n, hn, rfl, hv⟩
omit [JHost] in
theorem width_is {k} (h : ToJS.width k = true) : k = 8 ∨ k = 16 ∨ k = 32 ∨ k = 64 := by simp [ToJS.width] at h; omega
theorem lit_num {k i nat} (hk : ToJS.width k = true) (h : DEv K ρ (.prim (.uOfNat k) [.big i nat]) w) : w = .num (i.toNat % 2 ^ k) := by
  obtain ⟨_, hd, ho⟩ := prim_inv h
  obtain ⟨_, rfl, h1⟩ := des1 hd
  cases h1; cases nat
  · cases ho
  · replace ho : some (J.num ((natOf i.toNat).toU64Wrapping % 2 ^ k)) = some w := ho
    cases ho; rw [low_mod (width_le hk).2]
theorem wide_does (hr : Good W K M r) (hs : State W c ρ σ) {k e x} (hk : ToJS.width k = true) (h : exWide r c k e = some x) (he : DEv K ρ e w) :
    ∃ n, n < 2 ^ k ∧ w = .num n ∧ Evals M σ x (.u k n) := by
  unfold exWide at h; split at h
  · split at h <;> cases h
    rename_i e; subst e
    exact ⟨_, Nat.mod_lt _ (Nat.two_pow_pos _), lit_num hk he, ev_uint (Nat.mod_lt _ (Nat.two_pow_pos _))⟩
  · exact u_does hr hs h he
theorem u_ops (hr : Good W K M r) (hs : State W c ρ σ) {k a b m x o} {f : Nat → Nat → Nat} (hk : ToJS.width k = true)
    (h : (do some (.method (← exWide r c k a) m [← r c (.u k) b])) = some x)
    (ho : ∀ i j, i < 2 ^ k → j < 2 ^ k → rsop o [.num i, .num j] = some (.num (f i j)) ∧ f i j < 2 ^ k ∧ method (.u k i) m [.u k j] = some (.u k (f i j))) :
    Does W K M ρ σ (.u k) (.prim o [a, b]) x := by
  intro w hw
  obtain ⟨_, hd, hop⟩ := prim_inv hw
  obtain ⟨_, _, rfl, d1, d2⟩ := des2 hd
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨x, h1, y, h2, rfl⟩ := h
  obtain ⟨i, hi, rfl, e1⟩ := wide_does hr hs hk h1 d1
  obtain ⟨j, hj, rfl, e2⟩ := u_does hr hs h2 d2
  obtain ⟨a1, a2, a3⟩ := ho i j hi hj
  rw [a1] at hop; cases hop
  exact ⟨_, ev_method e1 (evl_one e2) a3, .u a2⟩
omit [JHost] in
theorem mod_lt' {a k : Nat} : a % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos _)
theorem uAdd_does (hr : Good W K M r) (hs : State W c ρ σ) {k a b x} (hk : ToJS.width k = true)
    (h : (do some (.method (← exWide r c k a) "wrapping_add" [← r c (.u k) b])) = some x) : Does W K M ρ σ (.u k) (.prim (.uAdd k) [a, b]) x :=
  u_ops hr hs hk h fun i j _ _ => ⟨rfl, mod_lt', by simp [method, like]⟩
theorem uMul_does (hr : Good W K M r) (hs : State W c ρ σ) {k a b x} (hk : ToJS.width k = true)
    (h : (do some (.method (← exWide r c k a) "wrapping_mul" [← r c (.u k) b])) = some x) : Does W K M ρ σ (.u k) (.prim (.uMul k) [a, b]) x :=
  u_ops hr hs hk h fun i j _ _ => ⟨rfl, mod_lt', by simp [method, like]⟩
theorem uSub_does (hr : Good W K M r) (hs : State W c ρ σ) {k a b x} (hk : ToJS.width k = true)
    (h : (do some (.method (← exWide r c k a) "wrapping_sub" [← r c (.u k) b])) = some x) : Does W K M ρ σ (.u k) (.prim (.uSub k) [a, b]) x :=
  u_ops (f := fun i j => (((i : Int) - j) % 2 ^ k).toNat) hr hs hk h fun i j _ hj =>
    ⟨rfl, by rw [sub_mod hj, Int.toNat_natCast]; exact mod_lt', by simp [method, like]⟩
theorem uXor_does (hr : Good W K M r) (hs : State W c ρ σ) {k a b x}
    (h : (do some (.bin "^" (← r c (.u k) a) (← r c (.u k) b))) = some x) : Does W K M ρ σ (.u k) (.prim (.uXor k) [a, b]) x := by
  intro w hw
  obtain ⟨_, hd, hop⟩ := prim_inv hw
  obtain ⟨_, _, rfl, d1, d2⟩ := des2 hd
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨x, h1, y, h2, rfl⟩ := h
  obtain ⟨i, hi, rfl, e1⟩ := u_does hr hs h1 d1
  obtain ⟨j, hj, rfl, e2⟩ := u_does hr hs h2 d2
  cases hop
  exact ⟨_, ev_bin (by simp) e1 e2 (by simp [binop, like]), .u (Nat.xor_lt_two_pow hi hj)⟩
omit [JHost] in
theorem mask {k n : Nat} (hk : ToJS.width k = true) : n &&& (k - 1) = n % k := by
  rcases width_is hk with rfl | rfl | rfl | rfl
  · exact Nat.and_two_pow_sub_one_eq_mod n 3
  · exact Nat.and_two_pow_sub_one_eq_mod n 4
  · exact Nat.and_two_pow_sub_one_eq_mod n 5
  · exact Nat.and_two_pow_sub_one_eq_mod n 6
omit [JHost] in
theorem small_width {k n : Nat} (hk : ToJS.width k = true) (h : n < k) : n < 2 ^ 64 ∧ n < 2 ^ k := by
  rcases width_is hk with rfl | rfl | rfl | rfl <;> omega
omit [JHost] in
theorem like_u {k n m : Nat} (hk : k ≠ 0) (h : n < 2 ^ k) : like (.u k m) (.lit n) = some (.u k n) := by
  simp only [like, hk, ite_false]; rw [ite_eq_left]; rfl
  refine ⟨by omega, ?_⟩; exact_mod_cast h
theorem uShr_does (hr : Good W K M r) (hs : State W c ρ σ) {k a b x} (hk : ToJS.width k = true)
    (h : (do some (.bin ">>" (← exWide r c k a) (← exBy r c k b))) = some x) : Does W K M ρ σ (.u k) (.prim (.uShr k) [a, b]) x := by
  intro w hw
  obtain ⟨_, hd, hop⟩ := prim_inv hw
  obtain ⟨_, _, rfl, d1, d2⟩ := des2 hd
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨x, h1, y, h2, rfl⟩ := h
  obtain ⟨i, hi, rfl, e1⟩ := wide_does hr hs hk h1 d1
  have h0 := (width_le hk).1
  unfold exBy at h2; split at h2
  · rename_i k' n nat
    split at h2 <;> cases h2
    rename_i e; subst e
    have := lit_num hk d2; subst this
    cases hop
    have hl := Nat.mod_lt (n.toNat % 2 ^ k') h0
    refine ⟨_, ev_bin (by simp) e1 ev_int ?_, .u (shr_lt _ hi)⟩
    unfold binop; rw [like_u (by omega) (small_width hk hl).2]; simp [like, hl]
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h2
    obtain ⟨y, h2, rfl⟩ := h2
    obtain ⟨j, hj, rfl, e2⟩ := u_does hr hs h2 d2
    cases hop
    have hl := Nat.mod_lt j h0
    have e3 : Evals M σ (.bin "&" y (num (k - 1))) (.u k (j % k)) := by
      refine ev_bin (by simp) e2 ev_int ?_
      unfold binop; rw [like_u (by omega) (small_width hk (by omega)).2]; simp [like, mask hk]
    refine ⟨_, ev_bin (by simp) e1 e3 ?_, .u (shr_lt _ hi)⟩
    simp [binop, like, hl]

omit [JHost] in
theorem cast_ev {k n : Nat} {x v} (hk : ToJS.width k = true) (hv : v = .chr n ∨ ∃ k', v = .u k' n) (h : Evals M σ x v) :
    Evals M σ (.cast x ("u" ++ toString k)) (.u k (n % 2 ^ k)) := by
  refine ev_cast h ?_
  have : Model.width ("u" ++ toString k) = some k := by rcases width_is hk with rfl | rfl | rfl | rfl <;> decide
  rcases hv with rfl | ⟨k', rfl⟩ <;> simp only [Model.cast, this, Option.bind_eq_bind, Option.bind_some]
theorem uOfNat_does (hr : Good W K M r) (hs : State W c ρ σ) {k a x} (hk : ToJS.width k = true) (h : exOfNat r c k a = some x) :
    Does W K M ρ σ (.u k) (.prim (.uOfNat k) [a]) x := by
  intro w hw
  unfold exOfNat at h; split at h
  · cases h; cases lit_num hk hw
    exact ⟨_, ev_uint mod_lt', .u mod_lt'⟩
  · rename_i k' e
    obtain ⟨_, hd, hop⟩ := prim_inv hw
    obtain ⟨_, rfl, d1⟩ := des1 hd
    obtain ⟨_, hd, hop'⟩ := prim_inv d1
    obtain ⟨_, rfl, d2⟩ := des1 hd
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, h1, rfl⟩ := h
    obtain ⟨n, hn, rfl, e1⟩ := u_does hr hs h1 d2
    simp only [rsop] at hop'; split at hop' <;> cases hop'
    rename_i h64
    rw [small_nat h64] at hop
    cases hop; rw [low_mod (width_le hk).2]
    split
    · rename_i e; have e := eq_of_beq e; subst e
      rw [Nat.mod_eq_of_lt hn]; exact ⟨_, e1, .u hn⟩
    · exact ⟨_, cast_ev hk (.inr ⟨_, rfl⟩) e1, .u mod_lt'⟩
  · rename_i e
    obtain ⟨_, hd, hop⟩ := prim_inv hw
    obtain ⟨_, rfl, d1⟩ := des1 hd
    obtain ⟨_, hd, hop'⟩ := prim_inv d1
    obtain ⟨_, rfl, d2⟩ := des1 hd
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, h1, rfl⟩ := h
    obtain ⟨v, e1, hw'⟩ := hr _ _ _ _ _ _ hs h1 _ d2
    obtain ⟨n, hv, rfl, rfl⟩ := same_chr hw'
    simp only [rsop] at hop'; split at hop' <;> cases hop'
    rename_i h64
    rw [small_nat h64] at hop
    cases hop; rw [low_mod (width_le hk).2]
    have h32 : n < 2 ^ 32 := by unfold Nat.isValidChar at hv; omega
    have e2 : Evals M σ (.cast x "u32") (.u 32 n) := by
      have := cast_ev (k := 32) (by decide) (.inl rfl) e1; rwa [Nat.mod_eq_of_lt h32] at this
    split
    · rename_i e; have e := eq_of_beq e; subst e
      rw [Nat.mod_eq_of_lt h32]; exact ⟨_, e2, .u h32⟩
    · exact ⟨_, cast_ev hk (.inr ⟨_, rfl⟩) e2, .u mod_lt'⟩
  · obtain ⟨_, hd, hop⟩ := prim_inv hw
    obtain ⟨_, rfl, d1⟩ := des1 hd
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, h1, rfl⟩ := h
    obtain ⟨v, e1, hw'⟩ := hr _ _ _ _ _ _ hs h1 _ d1
    obtain ⟨n, rfl, rfl⟩ := same_nat hw'
    cases hop; rw [low_mod (width_le hk).2]
    refine ⟨_, ev_method e1 evl_nil ?_, .u mod_lt'⟩
    rcases width_is hk with rfl | rfl | rfl | rfl
    · rw [show "to_u" ++ toString 8 ++ "_wrapping" = "to_u8_wrapping" by decide]; simp [method, wrapping]
    · rw [show "to_u" ++ toString 16 ++ "_wrapping" = "to_u16_wrapping" by decide]; simp [method, wrapping]
    · rw [show "to_u" ++ toString 32 ++ "_wrapping" = "to_u32_wrapping" by decide]; simp [method, wrapping]
    · rw [show "to_u" ++ toString 64 ++ "_wrapping" = "to_u64_wrapping" by decide]; simp [method, wrapping]
omit [JHost] in
theorem toNat_ev {k n : Nat} {x} (_hn : n < 2 ^ 64) (h : Evals M σ x (.u k n)) : Evals M σ (call ["Nat", "from"] [x]) (.nat n) :=
  ev_static (evl_one h) (by simp [static])
theorem uToNat_does (hr : Good W K M r) (hs : State W c ρ σ) {k a x} (_hk : ToJS.width k = true)
    (h : (do let x ← r c (.u k) a; some (call ["Nat", "from"] [if k == 64 then x else .cast x "u64"])) = some x) :
    Does W K M ρ σ .nat (.prim (.uToNat k) [a]) x := by
  intro w hw
  obtain ⟨_, hd, hop⟩ := prim_inv hw
  obtain ⟨_, rfl, d1⟩ := des1 hd
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨x, h1, rfl⟩ := h
  obtain ⟨n, hn, rfl, e1⟩ := u_does hr hs h1 d1
  simp only [rsop] at hop; split at hop <;> cases hop
  rename_i h64
  rw [small_nat h64]
  split
  · exact ⟨_, toNat_ev h64 e1, .nat⟩
  · have := cast_ev (k := 64) (by decide) (.inr ⟨_, rfl⟩) e1
    rw [Nat.mod_eq_of_lt h64] at this
    exact ⟨_, toNat_ev h64 this, .nat⟩
theorem charToNat_does (hr : Good W K M r) (hs : State W c ρ σ) {a x}
    (h : (do some (call ["Nat", "from"] [.cast (← r c .char a) "u64"])) = some x) : Does W K M ρ σ .nat (.prim .charToNat [a]) x := by
  intro w hw
  obtain ⟨_, hd, hop⟩ := prim_inv hw
  obtain ⟨_, rfl, d1⟩ := des1 hd
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨x, h1, rfl⟩ := h
  obtain ⟨v, e1, hw'⟩ := hr _ _ _ _ _ _ hs h1 _ d1
  obtain ⟨n, hv, rfl, rfl⟩ := same_chr hw'
  simp only [rsop] at hop; split at hop <;> cases hop
  rename_i h64
  rw [small_nat h64]
  have := cast_ev (k := 64) (by decide) (.inl rfl) e1
  rw [Nat.mod_eq_of_lt h64] at this
  exact ⟨_, toNat_ev h64 this, .nat⟩

/-! ### Numbers and text -/

theorem intOfNat_does (hr : Good W K M r) (hs : State W c ρ σ) {a x} (h : (do some (call ["Int", "from"] [← r c .nat a])) = some x) :
    Does W K M ρ σ .int (.prim .intOfNat [a]) x := by
  intro w hw
  obtain ⟨_, hd, hop⟩ := prim_inv hw
  obtain ⟨_, rfl, d1⟩ := des1 hd
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨x, h1, rfl⟩ := h
  obtain ⟨v, e1, hw'⟩ := hr _ _ _ _ _ _ hs h1 _ d1
  obtain ⟨n, rfl, rfl⟩ := same_nat hw'
  cases hop
  have := Z.ofNat_spec (natOf_spec n).1
  rw [(natOf_spec n).2] at this
  exact ⟨.int n, ev_static (evl_one e1) (by simp [static]), by rw [int_uniq this]; exact .int⟩
theorem intOfLit_does (hr : Good W K M r) (hs : State W c ρ σ) {i nat x} (h0 : 0 ≤ i) (h : r c .int (.big i false) = some x) :
    Does W K M ρ σ .int (.prim .intOfNat [.big i nat]) x := by
  intro w hw
  obtain ⟨_, hd, hop⟩ := prim_inv hw
  obtain ⟨_, rfl, d1⟩ := des1 hd
  cases d1; cases nat
  · cases hop
  · replace hop : some (J.rint (Correctness.Runtime.Rust.Z.ofNat (natOf i.toNat))) = some w := hop
    cases hop
    have := Z.ofNat_spec (natOf_spec i.toNat).1
    rw [(natOf_spec _).2, Int.toNat_of_nonneg h0] at this
    rw [int_uniq this]
    exact hr _ _ _ _ _ _ hs h _ .big
theorem intToNat_does (hr : Good W K M r) (hs : State W c ρ σ) {a x} (h : (do some (.method (← r c .int a) "to_nat" [])) = some x) :
    Does W K M ρ σ .nat (.prim .intToNat [a]) x := by
  intro w hw
  obtain ⟨_, hd, hop⟩ := prim_inv hw
  obtain ⟨_, rfl, d1⟩ := des1 hd
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨x, h1, rfl⟩ := h
  obtain ⟨v, e1, hw'⟩ := hr _ _ _ _ _ _ hs h1 _ d1
  obtain ⟨n, rfl, rfl⟩ := same_int hw'
  cases hop
  have := Z.toNat_spec (intOf_spec n).1
  rw [(intOf_spec n).2] at this
  exact ⟨.nat n.toNat, ev_method e1 evl_nil (by simp [method]), by rw [nat_uniq this]; exact .nat⟩
theorem natRepr_does (hr : Good W K M r) (hs : State W c ρ σ) {a x} (h : (do some (.method (← r c .nat a) "to_string" [])) = some x) :
    Does W K M ρ σ .str (.prim .natRepr [a]) x := by
  intro w hw
  obtain ⟨_, hd, hop⟩ := prim_inv hw
  obtain ⟨_, rfl, d1⟩ := des1 hd
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨x, h1, rfl⟩ := h
  obtain ⟨v, e1, hw'⟩ := hr _ _ _ _ _ _ hs h1 _ d1
  obtain ⟨n, rfl, rfl⟩ := same_nat hw'
  cases hop; rw [(natOf_spec n).2]
  exact ⟨_, ev_method e1 evl_nil (by simp [method]), .str⟩
theorem strEq_does (hr : Good W K M r) (hs : State W c ρ σ) {no a b x} (h : strEq r c no a b = some x) (hw : DEv K ρ (.prim .strEq [a, b]) w) :
    ∃ t, w = .bool t ∧ Evals M σ x (.bool (t != no)) := by
  obtain ⟨_, hd, hop⟩ := prim_inv hw
  obtain ⟨_, _, rfl, d1, d2⟩ := des2 hd
  unfold strEq at h; split at h
  · simp only [ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, h1, rfl⟩ := h
    obtain ⟨v, e1, hw'⟩ := hr _ _ _ _ _ _ hs h1 _ d1
    obtain ⟨m, rfl, rfl⟩ := same_str hw'
    cases d2; cases hop
    refine ⟨_, rfl, orNot_ev (ev_method e1 evl_nil ?_)⟩
    have : m.isEmpty = decide (m = "") := by rw [Bool.eq_iff_iff]; simp
    simp [method, this]
  · simp only [Bool.false_eq_true, ite_false, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, h1, y, h2, rfl⟩ := h
    obtain ⟨v, e1, hw'⟩ := hr _ _ _ _ _ _ hs h1 _ d1
    obtain ⟨m, rfl, rfl⟩ := same_str hw'
    obtain ⟨v, e2, hw'⟩ := hr _ _ _ _ _ _ hs h2 _ d2
    obtain ⟨n, rfl, rfl⟩ := same_str hw'
    cases hop
    refine ⟨_, rfl, ev_bin (by cases no <;> simp) e1 e2 ?_⟩
    cases no <;> simp [binop, like, plainEq]

/-! ### Arrays -/

omit [JHost] in
theorem arr_type {a u} (h : arrOf a = some u) : a = .arr u := by unfold arrOf at h; split at h <;> cases h; rfl
theorem arrEmpty_does {u v} : Does W K M ρ σ (.arr u) (.prim (.arrEmpty v) []) (call ["rt", "Array", "new"] []) := by
  intro w hw
  obtain ⟨_, hd, hop⟩ := prim_inv hw
  cases hd; cases hop
  exact ⟨.arr [], ev_static evl_nil (by simp [static]), .arr .nil⟩
theorem arrSize_does (hr : Good W K M r) (hs : State W c ρ σ) {a x}
    (h : (do let t ← ty c a; if (arrOf t).isSome then some (.method (← r c t a) "size" []) else none) = some x) : Does W K M ρ σ .nat (.prim .arrSize [a]) x := by
  intro w hw
  obtain ⟨_, hd, hop⟩ := prim_inv hw
  obtain ⟨_, rfl, d1⟩ := des1 hd
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨t, _, h⟩ := h
  split at h <;> try cases h
  rename_i ha; obtain ⟨u, ha⟩ := Option.isSome_iff_exists.1 ha
  cases arr_type ha
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨x, h1, rfl⟩ := h
  obtain ⟨v, e1, hw'⟩ := hr _ _ _ _ _ _ hs h1 _ d1
  obtain ⟨js, vs, rfl, rfl, b⟩ := same_arr hw'
  cases hop; rw [b.length]
  exact ⟨_, ev_method e1 evl_nil (by simp [method]), .nat⟩
theorem arrGet_does (hr : Good W K M r) (hs : State W c ρ σ) {a i u x} (hu : (ty c a).bind arrOf = some u)
    (h : (do
      let i ← match i with | .big i _ => (if i < 2 ^ 64 then some (num i.toNat) else none) | i => do some (rt "index" [← r c .nat i])
      let t ← ty c a
      if (arrOf t).isSome then some (.index (← r c t a) i) else none) = some x) : Does W K M ρ σ u (.prim .arrGet [a, i]) x := by
  intro w hw
  obtain ⟨_, hd, hop⟩ := prim_inv hw
  obtain ⟨_, j, rfl, d1, d2⟩ := des2 hd
  simp only [Option.bind_eq_some_iff] at hu
  obtain ⟨t, ht, ha⟩ := hu
  cases arr_type ha
  have h : ∃ y, (match i with | .big i _ => (if i < 2 ^ 64 then some (num i.toNat) else none) | i => do some (rt "index" [← r c .nat i])) = some y ∧
      ∃ x', r c (.arr u) a = some x' ∧ some (RE.index x' y) = some x := by
    split at h <;> (simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, ht, Option.some.injEq, exists_eq_left', arrOf, Option.isSome_some, ite_true] at h ⊢; try exact h)
    obtain ⟨y, hy, x', h1, h2⟩ := h
    exact ⟨_, ⟨y, hy, rfl⟩, x', h1, h2⟩
  obtain ⟨y, hi, x, h1, e⟩ := h; cases e
  obtain ⟨v, e1, hw'⟩ := hr _ _ _ _ _ _ hs h1 _ d1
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
      obtain ⟨v, e2, hw'⟩ := hr _ _ _ _ _ _ hs h2 _ d2
      obtain ⟨n, rfl, rfl⟩ := same_nat hw'
      exact ⟨n, .u 0 n, rfl, ev_static (evl_one e2) (by simp [static, Model.rt]), by simp [like]⟩
  obtain ⟨n, k, rfl, e2, hk⟩ := key
  replace hop : js[(natOf n).val]? = some w := hop
  rw [(natOf_spec n).2] at hop
  obtain ⟨v, hv, h3⟩ := b.get hop
  exact ⟨v, ev_index e1 e2 ⟨n, hk, hv⟩, h3⟩

/-! ### Any operation -/

/-- A function of the runtime that takes the operation's own arguments. -/
theorem fn_does (hr : Good W K M r) (hs : State W c ρ σ) {f ts es o x} (h : (do some (rt f (← all (r c) ts es))) = some x)
    (hf : ∀ {ws vs w}, SameL W ts ws vs → rsop o ws = some w → ∃ v, Model.rt f vs = some v ∧ Same W t w v) : Does W K M ρ σ t (.prim o es) x := by
  intro w hw
  obtain ⟨_, hd, hop⟩ := prim_inv hw
  exact rt_does hr hs h hd fun vs hv => hf hv hop
omit [JHost] in
theorem arr_of_some {t} (h : (arrOf t).isSome = true) : ∃ u, t = .arr u := by
  obtain ⟨u, h⟩ := Option.isSome_iff_exists.1 h; exact ⟨u, arr_type h⟩
theorem op_as {o es s t' t x} {a b : JE} (he : es = [a, b]) (hr : Good W K M r) (hs : State W c ρ σ) (ht : t' = .nat ∨ t' = .int) (hs' : s ≠ "&&" ∧ s ≠ "||")
    (ho : OpIs s o (Same W t)) (h : arith r c s t' a b = some x) : Does W K M ρ σ t (.prim o es) x := by
  subst he; exact fun w hw => arith_does hr hs ht hs' ho h hw

theorem op_does (hr : Good W K M r) (hs : State W c ρ σ) {o es x} (ht : loose (.prim o es) = true ∨ ty c (.prim o es) = some t)
    (h : exOp r c t o es = some x) : Does W K M ρ σ t (.prim o es) x := by
  have hc := hs.w; have hW := hs.ok
  unfold exOp at h
  split at h
  all_goals try (rw [ty.eq_def] at ht; simp only [loose, Bool.false_eq_true, false_or, Option.some.injEq] at ht; subst ht)
  all_goals try first
    | exact op_as rfl hr hs (.inl rfl) (by simp) is_natAdd h | exact op_as rfl hr hs (.inr rfl) (by simp) is_intAdd h
    | exact op_as rfl hr hs (.inl rfl) (by simp) is_natMul h | exact op_as rfl hr hs (.inr rfl) (by simp) is_intMul h
    | exact op_as rfl hr hs (.inl rfl) (by simp) is_natSub h | exact op_as rfl hr hs (.inr rfl) (by simp) is_intSub h
    | exact op_as rfl hr hs (.inl rfl) (by simp) is_natDiv h | exact op_as rfl hr hs (.inr rfl) (by simp) is_intDiv h
    | exact op_as rfl hr hs (.inl rfl) (by simp) is_natMod h | exact op_as rfl hr hs (.inr rfl) (by simp) is_intMod h
    | exact op_as rfl hr hs (.inl rfl) (by simp) is_natLt h | exact op_as rfl hr hs (.inr rfl) (by simp) is_intLt h
    | exact op_as rfl hr hs (.inl rfl) (by simp) is_natLe h | exact op_as rfl hr hs (.inr rfl) (by simp) is_intLe h
    | exact op_as rfl hr hs (.inl rfl) (by simp) is_natEq h | exact op_as rfl hr hs (.inr rfl) (by simp) is_intEq h
  · intro w hw; obtain ⟨b, rfl, h1⟩ := strEq_does hr hs h hw; exact ⟨_, h1, by cases b <;> exact .bool⟩
  · exact fn_does hr hs h rt_strLt
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, h1, y, h2, rfl⟩ := h; exact append_does hr hs h1 h2
  · split at h <;> try cases h
    rename_i h0; exact intOfLit_does hr hs h0 h
  · exact intOfNat_does hr hs h
  · exact charToNat_does hr hs h
  · by_cases hk : ToJS.width ‹Nat› = true
    · refine uToNat_does hr hs hk ?_
      simp only [hk, ite_true, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨y, h1, h2⟩ := h; refine ⟨y, h1, ?_⟩
      split at h2 <;> rename_i e <;> simpa only [e, ite_true, ite_false, Bool.false_eq_true] using h2
    · simp [hk] at h
  · exact intToNat_does hr hs h
  · split at h <;> try cases h
    rename_i hk; exact uOfNat_does hr hs hk h
  · split at h <;> try cases h
    rename_i hk; exact uAdd_does hr hs hk h
  · split at h <;> try cases h
    rename_i hk; exact uSub_does hr hs hk h
  · split at h <;> try cases h
    rename_i hk; exact uMul_does hr hs hk h
  · exact uXor_does hr hs h
  · split at h <;> try cases h
    rename_i hk; exact uShr_does hr hs hk h
  · split at h <;> try cases h
    rename_i hu; exact fn_does hr hs h (rt_chars hc hW hu)
  · split at h <;> try cases h
    rename_i hu; exact fn_does hr hs h (rt_string hc hW hu)
  · exact natRepr_does hr hs h
  · exact fn_does hr hs h rt_charOf
  · cases h; exact arrEmpty_does
  · exact arrSize_does hr hs h
  · exact arrGet_does hr hs (by simpa [loose, ty.eq_def c (.prim ..)] using ht) h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, h⟩ := h; cases arr_type hu
    intro w hw
    obtain ⟨_, hd, hop⟩ := prim_inv hw
    obtain ⟨_, _, _, rfl, d1, d2, d3⟩ := des3 hd
    exact rt_does hr hs (by simpa only [Option.bind_eq_bind, Option.bind_eq_some_iff] using h) (.cons d2 (.cons d3 (.cons d1 .nil))) fun vs hv => rt_set hv hop
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, h⟩ := h; cases arr_type hu
    intro w hw
    obtain ⟨_, hd, hop⟩ := prim_inv hw
    obtain ⟨_, _, rfl, d1, d2⟩ := des2 hd
    exact rt_does hr hs (by simpa only [Option.bind_eq_bind, Option.bind_eq_some_iff] using h) (.cons d2 (.cons d1 .nil)) fun vs hv => rt_push hv hop
  · split at h <;> try cases h
    rename_i hu; obtain ⟨u, rfl⟩ := arr_of_some hu
    exact fn_does hr hs h rt_append
  · split at h <;> try cases h
    rename_i hu; obtain ⟨u, rfl⟩ := arr_of_some hu
    exact fn_does hr hs h rt_slice
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, h⟩ := h; cases arr_type hu
    split at h <;> try cases h
    rename_i hu; exact fn_does hr hs (by simpa only [Option.bind_eq_bind, Option.bind_eq_some_iff] using h) (rt_array hc hW hu)
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, h⟩ := h
    exact fn_does (ts := [.arr u]) hr hs (by simpa only [Option.bind_eq_bind, Option.bind_eq_some_iff] using h) (rt_listOf hc hW hu)
  · split at h <;> try cases h
    rename_i hu
    obtain ⟨u, hu⟩ : ∃ u, elemOf c t = some u := by cases h : elemOf c t; simp [h] at hu; exact ⟨_, rfl⟩
    split at h
    · intro w hw
      obtain ⟨_, hd, hop⟩ := prim_inv hw
      obtain ⟨_, _, rfl, d1, d2⟩ := des2 hd
      cases d2
      exact rt_does hr hs h (.cons d1 .nil) fun vs hv => rt_reverse1 hc hW hu hv hop
    · exact fn_does hr hs h (rt_reverse hc hW hu)
  · cases h

end Leanto.Backend.Rust.Tree
