import Leanto.Backend.TypeScript.TSTree
import Leanto.Backend.TypeScript.RuntimeProof
/-!
# Values and operations: the JavaScript tree's and TypeScript's

`Same`: a value of the model of JavaScript trees (Leanto/Verification/JS.lean) as the model of TypeScript has it.
`op_same`: an operation gives the same in both, where TypeScript runs rt.ts's own code.
-/
namespace Leanto.Backend.TypeScript
open Leanto.Core Leanto.Verification Correctness.Runtime

mutual
inductive Same : J → Val → Prop where
  | big {i} : Same (.big i) (.big i)
  | num {n : Nat} : n < 4294967296 → Same (.num n) (.num n)
  | bool {b} : Same (.bool b) (.bool b)
  | null : Same .null .null
  | undef : Same .undef .undef
  | str {s : String} : Same (.str s) (.str (TSString.enc s.toList))
  | obj {fs gs} : SameF fs gs → Same (.obj fs) (.obj gs)
  | arr {xs ys} : SameAll xs ys → Same (.arr xs) (.arr ys)
  | fn {k τ} : Same (.fn k τ) (.fn k)
inductive SameAll : List J → List Val → Prop where
  | nil : SameAll [] []
  | cons {w ws v vs} : Same w v → SameAll ws vs → SameAll (w :: ws) (v :: vs)
/-- The same names, with the same values: fields or variables. -/
inductive SameF : List (String × J) → List (String × Val) → Prop where
  | nil : SameF [] []
  | cons {x w v ρ ρ'} : Same w v → SameF ρ ρ' → SameF ((x, w) :: ρ) ((x, v) :: ρ')
end

theorem Same.num_inv {n v} (h : Same (.num n) v) : n < 4294967296 ∧ v = .num n := by cases h; exact ⟨by assumption, rfl⟩
theorem SameF.lookup {ρ ρ' x w} (h : SameF ρ ρ') (hx : ρ.lookup x = some w) : ∃ v, ρ'.lookup x = some v ∧ Same w v := by
  induction ρ generalizing ρ' with
  | nil => simp at hx
  | cons p ρ ih =>
    cases h with | cons hs h =>
    simp only [List.lookup] at hx ⊢
    split at hx
    · cases hx; exact ⟨_, rfl, hs⟩
    · exact ih h hx
theorem SameF.length {ρ ρ'} (h : SameF ρ ρ') : ρ.length = ρ'.length := by
  induction ρ generalizing ρ' with
  | nil => cases h; rfl
  | cons p ρ ih => cases h with | cons _ h => simp [ih h]
theorem SameF.names {ρ ρ'} (h : SameF ρ ρ') : ρ.map (·.1) = ρ'.map (·.1) := by
  induction ρ generalizing ρ' with
  | nil => cases h; rfl
  | cons p ρ ih => cases h with | cons _ h => simp [ih h]
theorem SameF.drop {ρ ρ'} (h : SameF ρ ρ') : ∀ n, SameF (ρ.drop n) (ρ'.drop n) := by
  induction ρ generalizing ρ' with
  | nil => cases h; intro n; simp; exact .nil
  | cons p ρ ih => cases h with | cons s h => intro n; cases n with | zero => exact .cons s h | succ n => exact ih h n
theorem SameF.set {ρ ρ'} (h : SameF ρ ρ') (x) {w v} (s : Same w v) : SameF (JEnv.set ρ x w) (Env.set ρ' x v) := by
  induction ρ generalizing ρ' with
  | nil => cases h; exact .nil
  | cons p ρ ih => cases h with | cons s' h =>
    unfold JEnv.set Env.set; split
    · exact .cons s h
    · exact .cons s' (ih h)
theorem SameF.zip {ws vs} (h : SameAll ws vs) : ∀ fs : List String, SameF (fs.zip ws) (fs.zip vs) := by
  induction ws generalizing vs with
  | nil => cases h; intro fs; simp; exact .nil
  | cons w ws ih => cases h with | cons s h => intro fs; cases fs with | nil => exact .nil | cons f fs => exact .cons s (ih h fs)
theorem SameAll.length {ws vs} (h : SameAll ws vs) : ws.length = vs.length := by
  induction ws generalizing vs with
  | nil => cases h; rfl
  | cons p ρ ih => cases h with | cons _ h => simp [ih h]
theorem SameAll.get {xs ys} (h : SameAll xs ys) : ∀ {i : Nat} {w}, xs[i]? = some w → ∃ v, ys[i]? = some v ∧ Same w v := by
  induction xs generalizing ys with
  | nil => intro i w hi; simp at hi
  | cons x xs ih =>
    cases h with | cons s h =>
    intro i w hi
    cases i with
    | zero => simp at hi; subst hi; exact ⟨_, rfl, s⟩
    | succ i => simpa using ih h (by simpa using hi)
theorem SameAll.append {xs ys xs' ys'} (h : SameAll xs ys) (h' : SameAll xs' ys') : SameAll (xs ++ xs') (ys ++ ys') := by
  induction xs generalizing ys with
  | nil => cases h; exact h'
  | cons x xs ih => cases h with | cons s h => exact .cons s (ih h)
theorem SameAll.reverse {xs ys} (h : SameAll xs ys) : SameAll xs.reverse ys.reverse := by
  induction xs generalizing ys with
  | nil => cases h; exact .nil
  | cons x xs ih => cases h with | cons s h => simp only [List.reverse_cons]; exact (ih h).append (.cons s .nil)
theorem SameAll.drop {xs ys} (h : SameAll xs ys) : ∀ n, SameAll (xs.drop n) (ys.drop n) := by
  induction xs generalizing ys with
  | nil => cases h; intro n; simp; exact .nil
  | cons x xs ih => cases h with | cons s h => intro n; cases n with | zero => exact .cons s h | succ n => exact ih h n
theorem SameAll.take {xs ys} (h : SameAll xs ys) : ∀ n, SameAll (xs.take n) (ys.take n) := by
  induction xs generalizing ys with
  | nil => cases h; intro n; simp; exact .nil
  | cons x xs ih => cases h with | cons s h => intro n; cases n with | zero => exact .nil | succ n => exact .cons s (ih h n)
theorem SameAll.set {xs ys w v} (h : SameAll xs ys) (s : Same w v) : ∀ n, SameAll (xs.set n w) (ys.set n v) := by
  induction xs generalizing ys with
  | nil => cases h; intro n; simp; exact .nil
  | cons x xs ih => cases h with | cons s' h => intro n; cases n with | zero => exact .cons s h | succ n => exact .cons s' (ih h n)

/-! ## Lists, numbers and strings -/

theorem same_jlist {xs vs} (h : SameAll xs vs) : Same (jlist xs) (vlist vs) := by
  induction xs generalizing vs with
  | nil => cases h; exact .null
  | cons x xs ih => cases h with | cons s h => exact .obj (.cons s (.cons (ih h) .nil))
theorem list_same : ∀ {l : J} {v xs}, Same l v → l.list? = some xs → ∃ vs, SameAll xs vs ∧ v = vlist vs := by
  intro l
  induction l using J.list?.induct with
  | case1 => intro v xs s h; cases s; simp only [J.list?, Option.some.injEq] at h; subst h; exact ⟨[], .nil, rfl⟩
  | case2 h t ih =>
    intro v xs s hx
    simp only [J.list?, Option.map_eq_some_iff] at hx
    obtain ⟨ys, hy, rfl⟩ := hx
    cases s with | obj s => cases s with | cons s1 s => cases s with | cons s2 s =>
    cases s
    obtain ⟨vs, a, rfl⟩ := ih s2 hy
    exact ⟨_ :: vs, .cons s1 a, rfl⟩
  | case3 l h1 h2 =>
    intro v xs s hx
    unfold J.list? at hx
    split at hx
    · exact absurd rfl h1
    · exact absurd rfl (h2 _ _)
    · cases hx
theorem nums_same : ∀ {xs : List J} {ns vs}, J.nums? xs = some ns → SameAll xs vs → vs = ns.map fun n : Nat => .num n := by
  intro xs
  induction xs with
  | nil => intro ns vs h s; cases s; simp only [J.nums?, Option.some.injEq] at h; subst h; rfl
  | cons x xs ih =>
    intro ns vs h s
    cases s with | cons s1 s =>
    cases x <;> simp only [J.nums?, Option.map_eq_some_iff, reduceCtorEq] at h
    obtain ⟨ms, hm, rfl⟩ := h
    cases s1; rw [ih hm s]; rfl
theorem same_nums {ns : List Nat} (h : ∀ n ∈ ns, n < 4294967296) : SameAll (ns.map .num) (ns.map fun n : Nat => .num n) := by
  induction ns with
  | nil => exact .nil
  | cons n ns ih => exact .cons (.num (h n (by simp))) (ih fun m hm => h m (by simp [hm]))

theorem enc_inj {a b : List Char} (h : TSString.enc a = TSString.enc b) : a = b := by
  have := congrArg TSString.decodeCP h
  rw [units_chars, units_chars] at this
  exact (List.map_inj_right fun x y => TSString.char_eq_of_toNat x y).1 this
theorem enc_eq (a b : String) : decide (TSString.enc a.toList = TSString.enc b.toList) = decide (a = b) := by
  rw [decide_eq_decide]
  exact ⟨fun h => String.toList_inj.1 (enc_inj h), fun h => by rw [h]⟩
theorem enc_append (a b : List Char) : TSString.enc (a ++ b) = TSString.enc a ++ TSString.enc b := by simp [TSString.enc]
theorem enc_ascii {l : List Char} (h : ∀ c ∈ l, c.toNat < 0x10000) : TSString.enc l = l.map (·.toNat) := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [TSString.enc_cons, ih fun d hd => h d (by simp [hd])]
    simp only [TSString.encCP, show c.val.toNat < 0x10000 from h c (by simp), ite_true]; rfl
theorem digits_eq (n : Nat) : digits n = TSString.enc (Nat.repr n).toList := by
  rw [show (Nat.repr n).toList = Nat.toDigits 10 n by simp [Nat.repr], enc_ascii]
  · rfl
  · intro c hc
    have := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
    simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at this
    have h2 : c.val.toNat ≤ '9'.val.toNat := UInt32.le_iff_toNat_le.1 this.2
    have h3 : '9'.val.toNat = 57 := rfl
    show c.val.toNat < _
    omega

/-! ## Operations -/

/-- The operations that are proved: all but those that read and write JSON. (There are four widths.) -/
def okOp : Op → Bool
  | .jsonTokens | .jsonQuote => false
  | .uOfNat w | .uToNat w | .uAdd w | .uSub w | .uMul w | .uXor w | .uShr w => w == 8 || w == 16 || w == 32 || w == 64
  | _ => true

/-- A module that imports rt.ts, and has no function that is named as one of the language's. -/
structure Rt (M : Module) : Prop where
  rt : M.rt = rt
  free : ∀ g ∈ globals, find M.own g = none
/-- `rt` and the language's names are no variables. -/
def Plain (ρ : Env) : Prop := ∀ x ∈ "rt" :: globals, ρ.lookup x = none

section
variable {M : Module} {ρ : Env}
theorem callee_rt {f} (h : Plain ρ) : callee M ρ (.mem (.id "rt") f) = .rt f := by
  simp only [callee, h "rt" (by simp), ite_true]
theorem callee_global {f} (hM : Rt M) (h : Plain ρ) (hf : f ∈ globals) : callee M ρ (.id f) = .global f := by
  simp only [callee, h f (by simp [hf]), hM.free f hf, Option.isSome_none, Bool.false_eq_true, ite_false]
/-- What has a value is no module, so `a.f()` is a method's call. -/
theorem callee_method {a v f} (h : Evals M ρ a v) : callee M ρ (.mem a f) = .method a f := by
  cases a <;> try rfl
  rename_i x
  have : ∃ v, ρ.lookup x = some v := by
    obtain ⟨n, h⟩ := h
    have := h 1
    rw [show 1 + n = n + 1 by omega] at this
    simp only [eval] at this
    cases hx : ρ.lookup x with
    | some v => exact ⟨v, rfl⟩
    | none => rw [hx] at this; rcases this with h | h <;> cases h
  obtain ⟨v, hx⟩ := this
  simp only [callee, hx]
theorem ev_rts {f es vs w} (hM : Rt M) (hp : Plain ρ) (h : EvalsAll M ρ es vs) (hc : Calls (rtModule M.host) f vs w) :
    Evals M ρ (.call (.mem (.id "rt") f) es) w := ev_rt (callee_rt hp) h (by rw [hM.rt]; exact hc)

/-- What `Number(i)` gives. -/
def numberOf (i : Int) : Val := if safe i then .num i else .far
theorem ev_number {a} {i : Int} (hM : Rt M) (hp : Plain ρ) (h : Evals M ρ a (.big i)) (hi : 0 ≤ i) : Evals M ρ (.call (.id "Number") [a]) (numberOf i) :=
  ev_global (callee_global hM hp (by decide)) (evs_cons h evs_nil) (gives_eq (by
    unfold numberOf; simp only [global, ite_true]
    by_cases hs : safe i = true
    · rw [ite_eq_left hs, ite_eq_left hs]
    · rw [ite_eq_right hs, ite_eq_right hs]; exact ite_eq_left (by safely)))
theorem ev_bigint {a} {i : Int} (hM : Rt M) (hp : Plain ρ) (h : Evals M ρ a (.num i)) : Evals M ρ (.call (.id "BigInt") [a]) (.big i) :=
  ev_global (callee_global hM hp (by decide)) (evs_cons h evs_nil) (gives_eq rfl)
theorem element_big {xs : List Val} {i : Int} {v} (hi : 0 ≤ i) (h : xs[i.toNat]? = some v) : (element (.arr xs) (numberOf i)).Gives v := by
  have hl := (List.getElem?_eq_some_iff.1 h).1
  unfold numberOf
  by_cases hs : safe i = true
  · rw [ite_eq_left hs]; simp only [element]; split
    · simp only [h]; exact gives_ok
    · exact .inr rfl
  · rw [ite_eq_right hs]; simp only [element]; exact .inr (ite_eq_right (by safely))
theorem bound_big {n : Nat} {i : Int} (hi : 0 ≤ i) (hn : n ≤ maxLen) : bound n (numberOf i) = some (min i.toNat n) := by
  unfold numberOf
  by_cases hs : safe i = true
  · rw [ite_eq_left hs]; simp only [bound, hi, ite_true]
  · rw [ite_eq_right hs]; simp only [bound]; congr 1; safely
theorem slice_big (xs : List Val) {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (method (.arr xs) "slice" [numberOf a, numberOf b]).Gives (.arr ((xs.drop a.toNat).take (b.toNat - a.toNat))) := by
  simp only [method, ite_true]
  split
  · rename_i hn
    rw [bound_big ha hn, bound_big hb hn]
    refine gives_eq (congrArg _ (congrArg _ ?_))
    by_cases h : a.toNat ≤ xs.length
    · rw [Nat.min_eq_left h]
      by_cases h' : b.toNat ≤ xs.length
      · rw [Nat.min_eq_left h']
      · rw [Nat.min_eq_right (by omega), List.take_of_length_le (by simp), List.take_of_length_le (by simp; omega)]
    · rw [List.drop_of_length_le (show xs.length ≤ min a.toNat xs.length by omega), List.drop_of_length_le (show xs.length ≤ a.toNat by omega)]; simp
  · exact .inr rfl

/-- `es` are written as `xs`, and give `ws`. -/
inductive Args (M : Module) (ρ : Env) : List X → List J → Prop where
  | nil : Args M ρ [] []
  | cons {x w v xs ws} : Same w v → Evals M ρ x v → Args M ρ xs ws → Args M ρ (x :: xs) (w :: ws)
theorem Args.all {xs ws} (h : Args M ρ xs ws) : ∃ vs, SameAll ws vs ∧ EvalsAll M ρ xs vs := by
  induction h with
  | nil => exact ⟨[], .nil, evs_nil⟩
  | cons hs he _ ih => obtain ⟨vs, h1, h2⟩ := ih; exact ⟨_, .cons hs h1, evs_cons he h2⟩
theorem Args.one {xs a} (h : Args M ρ xs [a]) : ∃ x v, xs = [x] ∧ Same a v ∧ Evals M ρ x v := by
  cases h with | cons s h r => cases r; exact ⟨_, _, rfl, s, h⟩
theorem Args.two {xs a b} (h : Args M ρ xs [a, b]) : ∃ x y v u, xs = [x, y] ∧ Same a v ∧ Same b u ∧ Evals M ρ x v ∧ Evals M ρ y u := by
  cases h with | cons s h r => obtain ⟨y, u, rfl, s', h'⟩ := r.one; exact ⟨_, _, _, _, rfl, s, s', h, h'⟩
theorem Args.three {xs a b c} (h : Args M ρ xs [a, b, c]) :
    ∃ x y z v u t, xs = [x, y, z] ∧ Same a v ∧ Same b u ∧ Same c t ∧ Evals M ρ x v ∧ Evals M ρ y u ∧ Evals M ρ z t := by
  cases h with | cons s h r => obtain ⟨y, z, u, t, rfl, s1, s2, h1, h2⟩ := r.two; exact ⟨_, _, _, _, _, _, rfl, s, s1, s2, h, h1, h2⟩

theorem not_lt (a b : Int) : decide (b ≤ a) = !decide (a < b) := by rw [← decide_not]; simp [Int.not_lt]
theorem not_le (a b : Int) : decide (b < a) = !decide (a ≤ b) := by rw [← decide_not]; simp [Int.not_le]
/-- An operator gives the opposite of what its opposite gives. -/
macro "opposite" : tactic => `(tactic| first
  | (simp [binop, strictEq, Res.bind, Cmp.run]; done) | (simp [binop, strictEq, Res.bind, Cmp.run]; omega)
  | (simp only [binop, strictEq, Res.bind, Cmp.run]; simp; rw [Bool.eq_iff_iff]; simp; done)
  | (simp only [binop, strictEq, Res.bind, Cmp.run]; simp; rw [Bool.eq_iff_iff]; simp; omega))

/-- What an operation gives, as it is written, and that `negate` gives the opposite. -/
def Gives1 (M : Module) (ρ : Env) (o : Op) (es : List JE) (xs : List X) (w : J) : Prop :=
  ∃ v, Same w v ∧ Evals M ρ (opX o xs) v ∧ ∀ b, w = .bool b → Evals M ρ (negate (.prim o es) (opX o xs)) (.bool !b)
theorem Gives1.plain {o es xs w v} (hn : ∀ x, negate (.prim o es) x = .not x) (s : Same w v) (h : Evals M ρ (opX o xs) v) : Gives1 M ρ o es xs w :=
  ⟨v, s, h, fun b hb => by subst hb; cases s; rw [hn]; exact ev_not h⟩
/-- What the arguments of an operation are, from its having a value. -/
macro "args " hw:ident : tactic => `(tactic| (unfold jop at $hw:ident; split at $hw:ident <;>
  first | contradiction | exact ⟨_, rfl⟩ | exact ⟨_, _, rfl⟩ | exact ⟨_, _, _, rfl⟩ | exact rfl | exact .inl ⟨_, _, rfl⟩ | exact .inr ⟨_, _, rfl⟩ | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, rfl⟩))

theorem calls_same_eq {f vs v w} {M' : Module} (h : Calls M' f vs v) (e : v = w) : Calls M' f vs w := e ▸ h

set_option maxHeartbeats 2000000 in
theorem op_same {o xs ws w es} (hM : Rt M) (hp : Plain ρ) (ho : okOp o = true) (ha : Args M ρ xs ws)
    (hl : es.length = xs.length) (hw : jop o ws = some w) : Gives1 M ρ o es xs w := by
  have rt1 : ∀ {f x v w}, Evals M ρ x v → Calls (rtModule M.host) f [v] w → Evals M ρ (.call (.mem (.id "rt") f) [x]) w :=
    fun h hc => ev_rts hM hp (evs_cons h evs_nil) hc
  have rt2 : ∀ {f x y v u w}, Evals M ρ x v → Evals M ρ y u → Calls (rtModule M.host) f [v, u] w → Evals M ρ (.call (.mem (.id "rt") f) [x, y]) w :=
    fun h h' hc => ev_rts hM hp (evs_cons h (evs_cons h' evs_nil)) hc
  cases o
  case jsonTokens | jsonQuote => simp only [okOp, Bool.false_eq_true] at ho
  case natAdd | intAdd | natMul | intMul | intSub | natSub | natDiv | natMod | intDiv | intMod | natLt | intLt | natLe | intLe | natEq | intEq =>
    obtain ⟨a, b, rfl⟩ : ∃ a b, ws = [.big a, .big b] := by args hw
    obtain ⟨x, y, _, _, rfl, s1, s2, hx, hy⟩ := ha.two
    cases s1; cases s2
    match es, hl with
    | [e1, e2], _ =>
    simp only [jop, Option.some.injEq] at hw; subst hw
    first
      | exact ⟨_, .big, ev_op hx hy (by simp [binop]) (by decide) (by decide), nofun⟩
      | exact ⟨_, .big, rt2 hx hy (natSub_rt a b), nofun⟩
      | exact ⟨_, .big, rt2 hx hy (natDiv_rt a b), nofun⟩
      | exact ⟨_, .big, rt2 hx hy (natMod_rt a b), nofun⟩
      | exact ⟨_, .big, rt2 hx hy (intDiv_rt a b), nofun⟩
      | exact ⟨_, .big, rt2 hx hy (intMod_rt a b), nofun⟩
      | refine ⟨_, .bool, ev_op hx hy (by opposite) (by decide) (by decide), fun c hc => ?_⟩
        cases hc
        exact ev_op hx hy (by opposite) (by decide) (by decide)
  case intOfNat =>
    obtain ⟨a, rfl⟩ : ∃ a, ws = [.big a] := by args hw
    obtain ⟨x, _, rfl, s, hx⟩ := ha.one; cases s
    simp only [jop, Option.some.injEq] at hw; subst hw
    exact ⟨_, .big, hx, nofun⟩
  case intToNat =>
    obtain ⟨a, rfl⟩ : ∃ a, ws = [.big a] := by args hw
    obtain ⟨x, _, rfl, s, hx⟩ := ha.one; cases s
    simp only [jop, Option.some.injEq] at hw; subst hw
    exact ⟨_, .big, rt1 hx (intToNat_rt a), nofun⟩
  case natRepr =>
    obtain ⟨a, rfl⟩ : ∃ a, ws = [.big a] := by args hw
    obtain ⟨x, _, rfl, s, hx⟩ := ha.one; cases s
    simp only [jop, Option.ite_none_right_eq_some, Option.some.injEq] at hw; obtain ⟨h0, rfl⟩ := hw
    refine ⟨_, .str, ev_method (callee_method hx) hx evs_nil (gives_eq ?_), nofun⟩
    simp only [method, h0, and_self, ite_true, digits_eq]
  case charOfNat =>
    obtain ⟨a, rfl⟩ : ∃ a, ws = [.big a] := by args hw
    obtain ⟨x, _, rfl, s, hx⟩ := ha.one; cases s
    simp only [jop, Option.ite_none_right_eq_some, Option.some.injEq] at hw; obtain ⟨h0, rfl⟩ := hw
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    refine ⟨_, .num (by split <;> omega), rt1 hx (calls_same_eq (charOfNat_rt n) ?_), nofun⟩
    simp only [Int.toNat_natCast]
  case charToNat =>
    obtain ⟨a, rfl⟩ : ∃ a, ws = [.num a] := by args hw
    obtain ⟨x, _, rfl, s, hx⟩ := ha.one; cases s
    simp only [jop, Option.some.injEq] at hw; subst hw
    exact ⟨_, .big, ev_bigint hM hp hx, nofun⟩
  case strEq =>
    obtain ⟨a, b, rfl⟩ : ∃ a b, ws = [.str a, .str b] := by args hw
    obtain ⟨x, y, _, _, rfl, s1, s2, hx, hy⟩ := ha.two
    cases s1; cases s2
    match es, hl with
    | [e1, e2], _ =>
    simp only [jop, Option.some.injEq] at hw; subst hw
    refine ⟨_, .bool, ev_op hx hy (by simp only [binop, strictEq, Res.bind, ite_true, enc_eq]) (by decide) (by decide), fun c hc => ?_⟩
    cases hc
    exact ev_op hx hy (by simp only [binop, strictEq, Res.bind, enc_eq]; rfl) (by decide) (by decide)
  case strLt =>
    obtain ⟨a, b, rfl⟩ : ∃ a b, ws = [.str a, .str b] := by args hw
    obtain ⟨x, y, _, _, rfl, s1, s2, hx, hy⟩ := ha.two
    cases s1; cases s2
    simp only [jop, Option.some.injEq] at hw; subst hw
    exact .plain (fun _ => by simp only [negate]) .bool (rt2 hx hy (strLt_rt _ _))
  case strAppend =>
    obtain ⟨a, b, rfl⟩ : ∃ a b, ws = [.str a, .str b] := by args hw
    obtain ⟨x, y, _, _, rfl, s1, s2, hx, hy⟩ := ha.two
    cases s1; cases s2
    simp only [jop, Option.some.injEq] at hw; subst hw
    refine ⟨_, .str, ev_op hx hy ?_ (by decide) (by decide), nofun⟩
    rw [String.toList_append, enc_append]; rfl
  case strChars =>
    obtain ⟨a, rfl⟩ : ∃ a, ws = [.str a] := by args hw
    obtain ⟨x, _, rfl, s, hx⟩ := ha.one; cases s
    simp only [jop, Option.some.injEq] at hw; subst hw
    refine .plain (fun _ => by simp only [negate]) (same_jlist (same_nums ?_)) (rt1 hx (calls_same_eq (strChars_rt a.toList) ?_))
    · intro n hn
      simp only [Leanto.Verification.units, units_chars, List.mem_map] at hn
      obtain ⟨c, _, rfl⟩ := hn
      have := TSString.char_valid c; omega
    · simp [Leanto.Verification.units, units_chars, Function.comp_def]
  case strOfChars =>
    obtain ⟨l, rfl⟩ : ∃ l, ws = [l] := by args hw
    obtain ⟨x, _, rfl, s, hx⟩ := ha.one
    simp only [jop, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at hw
    obtain ⟨xs, h1, ns, h2, h3, rfl⟩ := hw
    obtain ⟨vs, h4, rfl⟩ := list_same s h1
    rw [nums_same h2 h4] at hx
    refine ⟨_, .str, rt1 hx (calls_same_eq (strOfChars_rt ns fun n hn => ?_) ?_), nofun⟩
    · simpa using List.all_eq_true.1 h3 n hn
    · simp
  case arrEmpty =>
    obtain rfl : ws = [] := by args hw
    cases ha
    simp only [jop, Option.some.injEq] at hw; subst hw
    exact ⟨_, .arr .nil, ev_arr evs_nil, nofun⟩
  case arrSize =>
    obtain ⟨a, rfl⟩ : ∃ a, ws = [.arr a] := by args hw
    obtain ⟨x, _, rfl, s, hx⟩ := ha.one; cases s with | arr s =>
    simp only [jop, Option.some.injEq] at hw; subst hw
    refine ⟨_, .big, ev_bigint hM hp (ev_mem hx ?_), nofun⟩
    simp only [member, length, ite_true, s.length]; split; exact gives_ok; exact .inr rfl
  case arrGet =>
    obtain ⟨a, b, rfl⟩ : ∃ a b, ws = [.arr a, .big b] := by args hw
    obtain ⟨x, y, _, _, rfl, s1, s2, hx, hy⟩ := ha.two
    cases s1 with | arr s1 =>
    cases s2
    simp only [jop, Option.ite_none_right_eq_some] at hw; obtain ⟨h0, hw⟩ := hw
    obtain ⟨v, hv, s⟩ := s1.get hw
    exact .plain (fun _ => by simp only [negate]) s (ev_bang (ev_idx hx (ev_number hM hp hy h0) (element_big h0 hv)))
  case arrSet =>
    obtain ⟨a, b, c, rfl⟩ : ∃ a b c, ws = [.arr a, .big b, c] := by args hw
    obtain ⟨x, y, z, _, _, _, rfl, s1, s2, s3, hx, hy, hz⟩ := ha.three
    cases s1 with | arr s1 =>
    cases s2
    simp only [jop, Option.ite_none_right_eq_some, Option.some.injEq] at hw; obtain ⟨⟨h0, h1⟩, rfl⟩ := hw
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    exact ⟨_, .arr (s1.set s3 n), ev_rts hM hp (evs_cons hx (evs_cons hy (evs_cons hz evs_nil))) (arrSet_rt _ n _ (by rw [← s1.length]; exact h1)), nofun⟩
  case arrPush =>
    obtain ⟨a, b, rfl⟩ : ∃ a b, ws = [.arr a, b] := by args hw
    obtain ⟨x, y, _, _, rfl, s1, s2, hx, hy⟩ := ha.two
    cases s1 with | arr s1 =>
    simp only [jop, Option.some.injEq] at hw; subst hw
    exact ⟨_, .arr (s1.append (.cons s2 .nil)), ev_arr (evs_dots hx (evs_cons hy evs_nil)), nofun⟩
  case arrAppend =>
    obtain ⟨a, b, rfl⟩ : ∃ a b, ws = [.arr a, .arr b] := by args hw
    obtain ⟨x, y, _, _, rfl, s1, s2, hx, hy⟩ := ha.two
    cases s1 with | arr s1 => cases s2 with | arr s2 =>
    simp only [jop, Option.some.injEq] at hw; subst hw
    refine ⟨_, .arr (s1.append s2), ev_arr ?_, nofun⟩
    have := evs_dots hx (evs_dots hy evs_nil); rwa [List.append_nil] at this
  case arrSlice =>
    obtain ⟨a, b, c, rfl⟩ : ∃ a b c, ws = [.arr a, .big b, .big c] := by args hw
    obtain ⟨x, y, z, _, _, _, rfl, s1, s2, s3, hx, hy, hz⟩ := ha.three
    cases s1 with | arr s1 =>
    cases s2; cases s3
    simp only [jop, Option.ite_none_right_eq_some, Option.some.injEq] at hw; obtain ⟨⟨h0, h1⟩, rfl⟩ := hw
    exact ⟨_, .arr ((s1.drop _).take _), ev_method (callee_method hx) hx (evs_cons (ev_number hM hp hy h0) (evs_cons (ev_number hM hp hz h1) evs_nil))
      (slice_big _ h0 h1), nofun⟩
  case arrOfList =>
    obtain ⟨l, rfl⟩ : ∃ l, ws = [l] := by args hw
    obtain ⟨x, _, rfl, s, hx⟩ := ha.one
    simp only [jop, Option.map_eq_some_iff] at hw
    obtain ⟨xs, h1, rfl⟩ := hw
    obtain ⟨vs, h4, rfl⟩ := list_same s h1
    exact ⟨_, .arr h4, rt1 hx (arrOfList_rt vs), nofun⟩
  case arrToList =>
    obtain ⟨a, rfl⟩ : ∃ a, ws = [.arr a] := by args hw
    obtain ⟨x, _, rfl, s, hx⟩ := ha.one; cases s with | arr s =>
    simp only [jop, Option.some.injEq] at hw; subst hw
    exact .plain (fun _ => by simp only [negate]) (same_jlist s) (rt1 hx (arrToList_rt _))
  case listRevAppend =>
    obtain ⟨a, b, rfl⟩ : ∃ a b, ws = [a, b] := by args hw
    obtain ⟨x, y, _, _, rfl, s1, s2, hx, hy⟩ := ha.two
    simp only [jop, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hw
    obtain ⟨l, h1, k, h2, rfl⟩ := hw
    obtain ⟨vs, h3, rfl⟩ := list_same s1 h1
    obtain ⟨us, h4, rfl⟩ := list_same s2 h2
    exact .plain (fun _ => by simp only [negate]) (same_jlist (h3.reverse.append h4)) (rt2 hx hy (listRevAppend_rt vs us))
  case uOfNat w' =>
    obtain ⟨a, rfl⟩ : ∃ a, ws = [.big a] := by args hw
    obtain ⟨x, _, rfl, s, hx⟩ := ha.one; cases s
    simp only [okOp, Bool.or_eq_true, beq_iff_eq] at ho
    rcases ho with ((rfl | rfl) | rfl) | rfl <;> simp [jop] at hw <;> subst hw
    · exact ⟨_, .num (by omega), rt1 hx (calls_same_eq (uOfNat8_rt a) (by congr 1; omega)), nofun⟩
    · exact ⟨_, .num (by omega), rt1 hx (calls_same_eq (uOfNat16_rt a) (by congr 1; omega)), nofun⟩
    · exact ⟨_, .num (by omega), rt1 hx (calls_same_eq (uOfNat32_rt a) (by congr 1; omega)), nofun⟩
    · exact ⟨_, .big, rt1 hx (uOfNat64_rt a), nofun⟩
  case uToNat w' =>
    obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ : (∃ a, ws = [.num a]) ∨ ∃ a, ws = [.big a] := by args hw
    all_goals
      obtain ⟨x, _, rfl, s, hx⟩ := ha.one; cases s
      simp only [okOp, Bool.or_eq_true, beq_iff_eq] at ho
      rcases ho with ((rfl | rfl) | rfl) | rfl <;> simp [jop] at hw <;> subst hw
    · exact ⟨_, .big, ev_bigint hM hp hx, nofun⟩
    · exact ⟨_, .big, ev_bigint hM hp hx, nofun⟩
    · exact ⟨_, .big, ev_bigint hM hp hx, nofun⟩
    · exact ⟨_, .big, hx, nofun⟩
  case uAdd w' | uSub w' | uMul w' | uXor w' | uShr w' =>
    obtain ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩ : (∃ a b, ws = [.num a, .num b]) ∨ ∃ a b, ws = [.big a, .big b] := by args hw
    all_goals
      obtain ⟨x, y, _, _, rfl, s1, s2, hx, hy⟩ := ha.two
      first | (obtain ⟨a1, rfl⟩ := s1.num_inv; obtain ⟨a2, rfl⟩ := s2.num_inv) | (cases s1; cases s2)
      simp only [okOp, Bool.or_eq_true, beq_iff_eq] at ho
      rcases ho with ((rfl | rfl) | rfl) | rfl <;> simp [jop] at hw
    all_goals (try (split at hw <;> first | contradiction | skip))
    all_goals (first | (subst hw) | (obtain ⟨⟨h0, h1⟩, rfl⟩ := hw; obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0; obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h1))
    all_goals first
      | exact ⟨_, .big, rt2 hx hy (uAdd64_rt _ _), nofun⟩
      | exact ⟨_, .big, rt2 hx hy (uSub64_rt _ _), nofun⟩
      | exact ⟨_, .big, rt2 hx hy (uMul64_rt _ _), nofun⟩
      | exact ⟨_, .big, rt2 hx hy (uXor64_rt _ _), nofun⟩
      | exact ⟨_, .big, rt2 hx hy (uShr64_rt _ _), nofun⟩
      | exact ⟨_, .num (by omega), rt2 hx hy (calls_same_eq (uAdd8_rt a1 a2) (by congr 1; try omega)), nofun⟩
      | exact ⟨_, .num (by omega), rt2 hx hy (calls_same_eq (uAdd16_rt a1 a2) (by congr 1; try omega)), nofun⟩
      | exact ⟨_, .num (by omega), rt2 hx hy (calls_same_eq (uAdd32_rt a1 a2) (by congr 1; try omega)), nofun⟩
      | exact ⟨_, .num (by omega), rt2 hx hy (calls_same_eq (uSub8_rt a1 a2) (by congr 1; try omega)), nofun⟩
      | exact ⟨_, .num (by omega), rt2 hx hy (calls_same_eq (uSub16_rt a1 a2) (by congr 1; try omega)), nofun⟩
      | exact ⟨_, .num (by omega), rt2 hx hy (calls_same_eq (uSub32_rt a1 a2) (by congr 1; try omega)), nofun⟩
      | exact ⟨_, .num (by omega), rt2 hx hy (uMul8_rt _ _), nofun⟩
      | exact ⟨_, .num (by omega), rt2 hx hy (uMul16_rt _ _), nofun⟩
      | exact ⟨_, .num (by omega), rt2 hx hy (uMul32_rt _ _), nofun⟩
      | exact ⟨_, .num (Nat.xor_lt_two_pow (n := 32) a1 a2), rt2 hx hy (uXor8_rt a1 a2), nofun⟩
      | exact ⟨_, .num (Nat.xor_lt_two_pow (n := 32) a1 a2), rt2 hx hy (uXor16_rt a1 a2), nofun⟩
      | exact ⟨_, .num (Nat.xor_lt_two_pow (n := 32) a1 a2), rt2 hx hy (uXor32_rt a1 a2), nofun⟩
      | exact ⟨_, .num (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) a1), rt2 hx hy (uShr8_rt _ a1), nofun⟩
      | exact ⟨_, .num (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) a1), rt2 hx hy (uShr16_rt _ a1), nofun⟩
      | exact ⟨_, .num (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) a1), rt2 hx hy (uShr32_rt _ a1), nofun⟩
      | exact ⟨_, .big, rt2 hx hy (calls_same_eq (uShr64_rt n m) (by congr 1; rw [Int.max_eq_left h0]; rfl)), nofun⟩
end

end Leanto.Backend.TypeScript
