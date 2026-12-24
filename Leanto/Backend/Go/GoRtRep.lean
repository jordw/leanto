import Leanto.Backend.Go.GoRtCons
import Leanto.Backend.Go.GoRtList
import Leanto.Backend.Go.GoOpProof
/-!
# What the runtime's functions return, of the model's values

`Rep H t v w`: in the memory `H`, `w` is the value `v` of GoModel.lean, held as Go's type `t` holds it. A value may be held in many ways:
a list of characters in as many as there are ways to have made it.

`Yields f ts t vs v`: whatever memory there is and however it holds `vs`, the function `f`, as it was read from the files in rt/,
returns what holds `v`, and all that memory held it still holds. For each function that a generated file may call, that is proved here.
-/
namespace Leanto.Backend.Go.Rt
open RuntimeGo HostGo Leanto.Verification
open Model (Val)
set_option maxRecDepth 4000

/-- A type of what the runtime's functions take and return. `num64` and `int64` are of constants. -/
inductive T where | nat | int | u64 | num64 | int64 | str | bool | index | rune | chars | any | list | slice | runes | ptr | pair

/-- `w` is `v`, as `t` holds it in the memory `H`. -/
inductive Rep (H : Heap) : T → Val → V → Prop
  | nat {a : GoNat} : a.Ok → Rep H .nat (.nat a.val) (natV a)
  | int {a : GoInt} : a.Ok → Rep H .int (.int a.val) (intV a)
  | u64 {n : Nat} : n < 2 ^ 64 → Rep H .u64 (.u 64 n) (.i "uint64" n)
  | num64 {n : Nat} : n < 2 ^ 64 → Rep H .num64 (.lit n) (.i "uint64" n)
  | int64 {i : Int} : -(2 ^ 63) ≤ i → i < 2 ^ 63 → Rep H .int64 (.lit i) (.i "int64" i)
  | str {cs : List Char} : Rep H .str (.str (String.ofList cs)) (.s cs)
  | bool {b : Bool} : Rep H .bool (.bool b) (.b b)
  | index {n : Nat} : n < 2 ^ 63 → Rep H .index (.index n) (.i "int" n)
  | rune {c : Char} : Rep H .rune (.chr c.toNat) (.i "rune" c.toNat)
  | chars {cs : List Char} {w : V} : Chs H cs w → Rep H .chars (.chars (cs.map (·.toNat))) w
  /-- of a type parameter, whose values the runtime only moves -/
  | any {v : Val} : Rep H .any v (.any v)
  | list {xs : List Val} {w : V} : Lst H xs w → Rep H .list (Model.ofItems xs) w
  | slice {xs : List Val} {w : V} : Slc H xs w → Rep H .slice (.arr xs) w
  | runes {cs : List Char} {w : V} : Rns H cs w → Rep H .runes (.arr (cs.map fun c => .chr c.toNat)) w
  | ptr {a : Nat} {v : Val} : H[a]? = some (.any v) → Rep H .ptr (.ptr v) (.p a)
  | pair {a b : Val} : Rep H .pair (.data "rt.Pair" [("A", a), ("B", b)]) (.o "Pair" [("A", .any a), ("B", .any b)])
inductive Reps (H : Heap) : List T → List Val → List V → Prop
  | nil : Reps H [] [] []
  | cons {t v w ts vs ws} : Rep H t v w → Reps H ts vs ws → Reps H (t :: ts) (v :: vs) (w :: ws)

/-- All that `H` held, `H'` holds; and it is one that the runtime can go on with, if `H` was (`WF`). -/
def Keeps (H H' : Heap) : Prop := (WF H → WF H') ∧ ∀ t v w, Rep H t v w → Rep H' t v w
def Yields (f : String) (ts : List T) (t : T) (vs : List Val) (v : Val) : Prop := ∀ (H : Heap) (us : List V) (h : Nat → List V → Option V) (more : Nat → Nat) (alone : Bool), WF H → Reps H ts vs us →
  ∃ H' w, Keeps H H' ∧ Rep H' t v w ∧ ∃ k, ∀ n, k ≤ n → call n (rtMod h more alone) H f us = some ([w], H')

/-! ## Memory that grows holds what it held -/

variable {H H' : Heap}
theorem Grow.keeps_any (g : Grow H H') {a : Nat} {v : V} (n : ∀ k u n bf nx b, v ≠ xcell k u n bf nx b) (r : ∀ ds, v ≠ .room ds) (h : H[a]? = some v) : H'[a]? = some v := by
  obtain ⟨v', e, s⟩ := g.cells _ _ h
  cases s with
  | same => exact e
  | used => exact absurd rfl (n _ _ _ _ _ _)
  | room => exact absurd rfl (r _)
theorem Lst.grow (g : Grow H H') : ∀ {xs w}, Lst H xs w → Lst H' xs w
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (g.keeps_any (by intro k _ _ _ _ _ e; cases k <;> simp [xcell, Kind.name] at e) (by nofun) h) (t.grow g)
theorem Grow.len (g : Grow H H') : H.length ≤ H'.length := by
  by_cases l : H.length ≤ H'.length
  · exact l
  · obtain ⟨_, e, _⟩ := g.cells H'.length _ (List.getElem?_eq_getElem (by omega : H'.length < H.length))
    rw [List.getElem?_eq_none (Nat.le_refl _)] at e; cases e
theorem Slc.grow (g : Grow H H') {xs w} : Slc H xs w → Slc H' xs w := fun ⟨n, a, c, hw, l, b, q⟩ =>
  ⟨n, a, c, hw, l, Nat.le_trans b g.len, fun i hi => g.keeps_any (by intro k _ _ _ _ _ e; cases k <;> cases e) (by nofun) (q i hi)⟩
theorem Rns.grow (g : Grow H H') {cs w} : Rns H cs w → Rns H' cs w := fun ⟨a, c, hw, l, b, q⟩ => ⟨a, c, hw, l, Nat.le_trans b g.len, by
  apply List.ext_getElem? fun i => ?_
  by_cases hi : i < cs.length
  · have e := congrArg (·[i]?) q
    simp only [List.getElem?_take, hi, ite_true, List.getElem?_drop, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some] at e ⊢
    exact g.keeps_any (by intro k _ _ _ _ _ e; cases k <;> cases e) (by nofun) e
  · rw [List.getElem?_eq_none (by rw [List.length_take]; omega), List.getElem?_eq_none (by rw [List.length_map]; omega)]⟩
theorem Grow.keeps (g : Grow H H') : Keeps H H' := ⟨g.wf, fun t v w r => by
  cases r with
  | nat a => exact .nat a
  | int a => exact .int a
  | u64 a => exact .u64 a
  | num64 a => exact .num64 a
  | int64 a b => exact .int64 a b
  | str => exact .str
  | bool => exact .bool
  | index a => exact .index a
  | rune => exact .rune
  | chars l => exact .chars (l.grow g)
  | any => exact .any
  | list l => exact .list (l.grow g)
  | slice l => exact .slice (l.grow g)
  | runes l => exact .runes (l.grow g)
  | ptr h => exact .ptr (g.keeps_any (by intro k _ _ _ _ _ e; cases k <;> cases e) (by nofun) h)
  | pair => exact .pair⟩

/-! ## What is held is one value -/

theorem natV_inj {a b : GoNat} (e : natV a = natV b) : a = b := by
  obtain ⟨s, x⟩ := a; obtain ⟨t, y⟩ := b
  cases x <;> cases y <;> simp [natV] at e ⊢ <;> omega
theorem intV_val {a b : GoInt} (ha : a.Ok) (hb : b.Ok) (e : intV a = intV b) : a.val = b.val := by
  obtain ⟨s, x⟩ := a; obtain ⟨t, y⟩ := b
  cases x <;> cases y <;> simp [intV] at e <;> simp only [GoInt.Ok, GoInt.val, Option.getD_none, Option.getD_some] at ha hb ⊢
  · exact e
  · obtain ⟨e1, e2⟩ := e; subst e1
    rename_i m m'
    split at ha <;> split at hb <;> omega
theorem Lst.one : ∀ {xs ys w}, Lst H xs w → Lst H ys w → xs = ys
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons h t, .cons h' t' => by rw [h] at h'; cases h'; rw [t.one t']
theorem Slc.one {xs ys w} : Slc H xs w → Slc H ys w → xs = ys := fun ⟨_, a, c, e, _, _, q⟩ ⟨_, a', c', e', _, _, q'⟩ => by
  rw [e] at e'; injection e' with h1 l h3; subst h1
  exact List.ext_getElem l fun i h1 h2 => by exact V.any.inj (Option.some.inj ((q i h1).symm.trans (q' i h2)))
theorem rune_inj {c d : Char} (e : c.toNat = d.toNat) : c = d := by rw [← Char.ofNat_toNat c, e, Char.ofNat_toNat]
theorem Rns.one {cs ds w} : Rns H cs w → Rns H ds w → cs = ds := fun ⟨a, c, e, _, _, q⟩ ⟨a', c', e', _, _, q'⟩ => by
  rw [e] at e'; injection e' with h1 l h3; subst h1
  rw [l, q'] at q
  have := congrArg (List.mapM chr?) q
  rw [runes_chars, runes_chars] at this; exact (Option.some.inj this).symm
theorem At.one {nx t x t' x'} (a : At H nx (chv t x)) (b : At H nx (chv t' x')) : t = t' ∧ x = x' := by
  rcases a with ⟨c, rfl, h⟩ | ⟨c, _, _, _, _, _, rfl, h⟩ <;> rcases b with ⟨c', e, h'⟩ | ⟨c', _, _, _, _, _, e, h'⟩ <;> cases e <;> rw [h] at h' <;> cases h' <;> exact ⟨rfl, rfl⟩
theorem Chs.one {cs v} (l : Chs H cs v) : ∀ {ds}, Chs H ds v → cs = ds := by
  induction l with
  | plain => intro ds l'; generalize e : chv _ _ = v at l'; cases l' <;> cases e; rfl
  | last h t f =>
    intro ds l'; generalize e : chv _ _ = v at l'
    cases l' with
    | plain => cases e
    | last h' => cases e; rw [h] at h'; obtain ⟨_, _, _, _, _, rfl⟩ := xcell_inj (Option.some.inj h'); rfl
    | more h' _ _ a => cases e; rw [h] at h'; obtain ⟨_, _, _, _, rfl, _⟩ := xcell_inj (Option.some.inj h'); rcases a.load.2 with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
  | more h t f a r ih =>
    intro ds l'; generalize e : chv _ _ = v at l'
    cases l' with
    | plain => cases e
    | last h' => cases e; rw [h] at h'; obtain ⟨_, _, _, _, rfl, _⟩ := xcell_inj (Option.some.inj h'); rcases a.load.2 with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e
    | more h' _ _ a' r' =>
      cases e; rw [h] at h'; obtain ⟨_, _, _, _, rfl, rfl⟩ := xcell_inj (Option.some.inj h')
      obtain ⟨_, _, rfl⟩ := r.is; obtain ⟨_, _, rfl⟩ := r'.is
      obtain ⟨rfl, rfl⟩ := a.one a'
      rw [ih r']
theorem Rep.one {t v v' w} (a : Rep H t v w) (b : Rep H t v' w) : v = v' := by
  cases a with
  | nat => generalize e : natV _ = w at b; cases b; rw [natV_inj e]
  | int h => generalize e : intV _ = w at b; cases b with | int h' => rw [intV_val h h' e]
  | u64 => generalize e : V.i _ _ = w at b; cases b; cases e; rfl
  | num64 => generalize e : V.i _ _ = w at b; cases b; cases e; rfl
  | int64 => cases b; rfl
  | str => cases b; rfl
  | bool => cases b; rfl
  | index => generalize e : V.i _ _ = w at b; cases b; cases e; rfl
  | rune => generalize e : V.i _ _ = w at b; cases b; injection e with _ e; rw [Int.ofNat.inj e]
  | chars l => cases b with | chars l' => rw [l.one l']
  | any => cases b; rfl
  | list l => cases b with | list l' => rw [l.one l']
  | slice l => cases b with | slice l' => rw [l.one l']
  | runes l => cases b with | runes l' => rw [l.one l']
  | ptr h => cases b with | ptr h' => rw [h] at h'; cases h'; rfl
  | pair => cases b; rfl

/-! ## Each function -/

variable {h : Nat → List V → Option V} {more : Nat → Nat} {alone : Bool}
theorem of_gives {f us t v w} (g : Gives (rtMod h more alone) H f us w) (r : ∀ H', Rep H' t v w) :
    ∃ H' w, Keeps H H' ∧ Rep H' t v w ∧ ∃ k, ∀ n, k ≤ n → call n (rtMod h more alone) H f us = some ([w], H') :=
  let ⟨H', e, k, c⟩ := g; ⟨H', w, e.grow.keeps, r H', k, c⟩
theorem of_makes {f us t v P} (g : Makes (rtMod h more alone) H f us P) (r : ∀ H' w, Ext H H' → P H' w → Rep H' t v w) :
    ∃ H' w, Keeps H H' ∧ Rep H' t v w ∧ ∃ k, ∀ n, k ≤ n → call n (rtMod h more alone) H f us = some ([w], H') :=
  let ⟨H', w, e, p, k, c⟩ := g; ⟨H', w, e.grow.keeps, r H' w e p, k, c⟩
theorem of_at {f us t v w k} (c : ∀ n, k ≤ n → call n (rtMod h more alone) H f us = some ([w], H)) (r : Rep H t v w) :
    ∃ H' w, Keeps H H' ∧ Rep H' t v w ∧ ∃ k, ∀ n, k ≤ n → call n (rtMod h more alone) H f us = some ([w], H') := ⟨H, w, Grow.refl.keeps, r, k, c⟩
theorem Reps.one1 {t v ws} (r : Reps H [t] [v] ws) : ∃ w, ws = [w] ∧ Rep H t v w := by cases r with | cons a r => cases r; exact ⟨_, rfl, a⟩
theorem Reps.two {t u v v' ws} (r : Reps H [t, u] [v, v'] ws) : ∃ w w', ws = [w, w'] ∧ Rep H t v w ∧ Rep H u v' w' := by cases r with | cons a r => obtain ⟨w, rfl, b⟩ := r.one1; exact ⟨_, _, rfl, a, b⟩
theorem Reps.three {t u s v v' v'' ws} (r : Reps H [t, u, s] [v, v', v''] ws) : ∃ w w' w'', ws = [w, w', w''] ∧ Rep H t v w ∧ Rep H u v' w' ∧ Rep H s v'' w'' := by cases r with | cons a r => obtain ⟨w, w', rfl, b, c⟩ := r.two; exact ⟨_, _, _, rfl, a, b, c⟩
/-- `r` names what holds the arguments. -/
theorem ret1 {f t u v v'} (p : ∀ {H : Heap} {w h more alone}, WF H → Rep H t v w → ∃ H' w', Keeps H H' ∧ Rep H' u v' w' ∧ ∃ k, ∀ n, k ≤ n → call n (rtMod h more alone) H f [w] = some ([w'], H')) : Yields f [t] u [v] v' :=
  fun H us h more alone w r => by obtain ⟨_, rfl, a⟩ := r.one1; exact p w a
theorem ret2 {f t t' u v v' v''} (p : ∀ {H : Heap} {w w' h more alone}, WF H → Rep H t v w → Rep H t' v' w' → ∃ H' r, Keeps H H' ∧ Rep H' u v'' r ∧ ∃ k, ∀ n, k ≤ n → call n (rtMod h more alone) H f [w, w'] = some ([r], H')) : Yields f [t, t'] u [v, v'] v'' :=
  fun H us h more alone w r => by obtain ⟨_, _, rfl, a, b⟩ := r.two; exact p w a b
theorem ret3 {f t t' s u v v' x v''} (p : ∀ {H : Heap} {w w' y h more alone}, WF H → Rep H t v w → Rep H t' v' w' → Rep H s x y → ∃ H' r, Keeps H H' ∧ Rep H' u v'' r ∧ ∃ k, ∀ n, k ≤ n → call n (rtMod h more alone) H f [w, w', y] = some ([r], H')) : Yields f [t, t', s] u [v, v', x] v'' :=
  fun H us h more alone w r => by obtain ⟨_, _, _, rfl, a, b, c⟩ := r.three; exact p w a b c

/-- Of two numbers, `Nat.Add` and the like. -/
theorem nat2 {f : String} {g : GoNat → GoNat → GoNat} {o : Nat → Nat → Nat} (is : ∀ {h more alone} {H : Heap} {a b : GoNat}, a.Ok → b.Ok → Gives (rtMod h more alone) H f [natV a, natV b] (natV (g a b)))
    (ok : ∀ a b, a.Ok → b.Ok → (g a b).Ok ∧ (g a b).val = o a.val b.val) {n m : Nat} : Yields f [.nat, .nat] .nat [.nat n, .nat m] (.nat (o n m)) :=
  ret2 fun _ r s => by cases r with | nat ha => cases s with | nat hb => rw [← (ok _ _ ha hb).2]; exact of_gives (is ha hb) fun _ => .nat (ok _ _ ha hb).1
theorem int2 {f : String} {g : GoInt → GoInt → GoInt} {o : Int → Int → Int} (is : ∀ {h more alone} {H : Heap} {a b : GoInt}, a.Ok → b.Ok → Gives (rtMod h more alone) H f [intV a, intV b] (intV (g a b)))
    (ok : ∀ a b, a.Ok → b.Ok → (g a b).Ok ∧ (g a b).val = o a.val b.val) {n m : Int} : Yields f [.int, .int] .int [.int n, .int m] (.int (o n m)) :=
  ret2 fun _ r s => by cases r with | int ha => cases s with | int hb => rw [← (ok _ _ ha hb).2]; exact of_gives (is ha hb) fun _ => .int (ok _ _ ha hb).1
theorem natCmp_le {a b : GoNat} : natCmp a b ≤ 0 ↔ a.val ≤ b.val := by rw [natCmp_correct]; split <;> (try split) <;> omega
theorem intCmp_lt {a b : GoInt} : intCmp a b < 0 ↔ a.val < b.val := by rw [intCmp_correct]; split <;> (try split) <;> omega
theorem intCmp_le {a b : GoInt} : intCmp a b ≤ 0 ↔ a.val ≤ b.val := by rw [intCmp_correct]; split <;> (try split) <;> omega
theorem natLt_ret {n m : Nat} : Yields "Nat.Lt" [.nat, .nat] .bool [.nat n, .nat m] (.bool (decide (n < m))) := ret2 fun _ r s => by
  cases r with | nat ha => cases s with | nat hb => refine of_gives (natLt_is _ _) fun _ => ?_; rw [decide_eq_decide.2 (natCmp_lt_iff _ _)]; exact .bool
theorem natLe_ret {n m : Nat} : Yields "Nat.Le" [.nat, .nat] .bool [.nat n, .nat m] (.bool (decide (n ≤ m))) := ret2 fun _ r s => by
  cases r with | nat ha => cases s with | nat hb => refine of_gives (natLe_is _ _) fun _ => ?_; rw [decide_eq_decide.2 natCmp_le]; exact .bool
theorem intLt_ret {n m : Int} : Yields "Int.Lt" [.int, .int] .bool [.int n, .int m] (.bool (decide (n < m))) := ret2 fun _ r s => by
  cases r with | int ha => cases s with | int hb => refine of_gives (intLt_is ha hb) fun _ => ?_; rw [decide_eq_decide.2 intCmp_lt]; exact .bool
theorem intLe_ret {n m : Int} : Yields "Int.Le" [.int, .int] .bool [.int n, .int m] (.bool (decide (n ≤ m))) := ret2 fun _ r s => by
  cases r with | int ha => cases s with | int hb => refine of_gives (intLe_is ha hb) fun _ => ?_; rw [decide_eq_decide.2 intCmp_le]; exact .bool
theorem natToInt_ret {n : Nat} : Yields "Nat.ToInt" [.nat] .int [.nat n] (.int n) := ret1 fun _ r => by
  cases r with | nat ha => rw [← (natToInt_correct _ ha).2]; exact of_gives (natToInt_is ha) fun _ => .int (natToInt_correct _ ha).1
theorem intToNat_ret {n : Int} : Yields "Int.ToNat" [.int] .nat [.int n] (.nat n.toNat) := ret1 fun _ r => by
  cases r with | int ha => rw [← (intToNat_correct _ ha).2]; exact of_gives (intToNat_is ha) fun _ => .nat (intToNat_correct _ ha).1
theorem str_rep {s : String} : Rep H .str (.str s) (.s s.toList) := by have := Rep.str (H := H) (cs := s.toList); rwa [String.ofList_toList] at this
theorem natString_ret {n : Nat} : Yields "Nat.String" [.nat] .str [.nat n] (.str (Nat.repr n)) := ret1 fun _ r => by
  cases r with | nat ha => rw [← goNatString_spec ha]; exact of_gives (natString_is _ ha) fun _ => str_rep
theorem natLow64_ret {n : Nat} : Yields "Nat.Low64" [.nat] .u64 [.nat n] (.u 64 (n % 2 ^ 64)) := ret1 fun _ r => by
  cases r with | nat ha => rw [← natLow64_eq ha]; exact of_gives (natLow64_is _) fun _ => .u64 (by rw [natLow64_eq ha]; omega)
theorem natInt_ret {n : Nat} (hn : n < 2 ^ 63) : Yields "Nat.Int" [.nat] .index [.nat n] (.index n) := ret1 fun _ r => by
  cases r with
  | @nat a ha =>
    obtain ⟨s, x⟩ := a
    cases x with
    | none => exact of_gives (natInt_is _ rfl (by simp only [GoNat.val, Option.getD_none] at hn ⊢; omega)) fun _ => .index hn
    | some m => simp only [GoNat.Ok, GoNat.val, Option.getD_some] at ha hn; omega
theorem natOf_ret {n : Nat} : Yields "NatOf" [.u64] .nat [.u 64 n] (.nat n) := ret1 fun _ r => by cases r with | u64 a => exact of_gives natOf_is fun _ => .nat (a := ⟨n, none⟩) a
theorem natOf_ret' {i : Int} (hi : 0 ≤ i ∧ i < 2 ^ 64) : Yields "NatOf" [.num64] .nat [.lit i] (.nat i.toNat) := ret1 fun _ r => by
  cases r with | num64 a => rw [Int.toNat_natCast]; exact of_gives natOf_is fun _ => .nat (a := ⟨_, none⟩) a
theorem intOf_ret {i : Int} : Yields "IntOf" [.int64] .int [.lit i] (.int i) := ret1 fun _ r => by cases r with | int64 a b => exact of_gives intOf_is fun _ => .int (a := ⟨i, none⟩) ⟨a, b⟩
theorem of_rep {H : Heap} {x : GoNat} {m : Nat} (a : x.Ok ∧ x.val = m) : Rep H .nat (.nat m) (natV x) := a.2 ▸ .nat a.1
theorem owned_rep (H : Heap) (k : Nat) : Rep H .nat (.nat k) (natV (natOwned (k : Int))) := natOwned_nat k ▸ of_rep (natOf_spec k)
theorem natFromString_ret {s : String} {m : Nat} (hs : decimal s.toList = some m) (hz : s.toList.length < 1152921504606846976) : Yields "NatFromString" [.str] .nat [.str s] (.nat m) := ret1 fun _ r => by
  cases r with
  | str =>
    rw [String.toList_ofList] at hs hz
    exact of_gives (natFromString_is hs hz) fun H' => owned_rep H' m
theorem intFromString_ret {s : String} {m : Int} (hs : signed s.toList = some m) (hz : s.toList.length < 1152921504606846976) : Yields "IntFromString" [.str] .int [.str s] (.int m) := ret1 fun _ r => by
  cases r with
  | str =>
    rw [String.toList_ofList] at hs hz
    have o := intOwned_spec m
    exact of_gives (intFromString_is hs hz) fun H' => by have r := Rep.int (H := H') o.1; rw [o.2] at r; exact r
theorem code_is {n : GoNat} (hn : n.Ok) : goCharOfNat n = (Char.ofNat n.val).toNat := by
  have e := Model.Runtime.char_of_nat hn
  simp only [Model.rt, Model.Runtime.ofNat, ite_true, Option.some.injEq, Val.chr.injEq] at e; exact e.symm
theorem charOfNat_ret {n : Nat} : Yields "CharOfNat" [.nat] .rune [.nat n] (.chr (Char.ofNat n).toNat) := ret1 fun _ r => by
  cases r with | nat ha => have := charOfNat_is (h := by assumption) (more := by assumption) (alone := by assumption) (H := by assumption) (by assumption); rw [code_is ha] at this; exact of_gives this fun _ => .rune
theorem strLt_ret {a b : String} : Yields "StrLt" [.str, .str] .bool [.str a, .str b] (.bool (decide (a < b))) := ret2 fun _ r s => by
  cases r with | str => cases s with | str => refine of_makes strLt_is fun _ _ _ e => ?_; subst e; rw [← Slice.strLt_ok, String.toList_ofList, String.toList_ofList]; exact .bool

/-! ### Lists and slices -/

theorem cons_ret {x b : Val} : Yields "Cons" [.any, .list] .list [x, b] (Model.cons x b) := ret2 fun _ r s => by
  cases r with | any => cases s with | list l => exact of_makes (cons_is l) fun _ _ _ l' => .list l'
theorem some_ret {x : Val} : Yields "Some" [.any] .ptr [x] (.ptr x) := ret1 fun _ r => by
  cases r with | any => refine of_makes some_is fun _ _ _ e => ?_; obtain ⟨a, rfl, e⟩ := e; exact .ptr e
theorem same_ret {x : Val} : Yields "Same" [.any] .any [x] x := ret1 fun _ r => by cases r with | any => refine of_makes same_is fun _ _ _ e => ?_; subst e; exact .any
theorem pairOf_ret {x y : Val} : Yields "PairOf" [.any, .any] .pair [x, y] (.data "rt.Pair" [("A", x), ("B", y)]) := ret2 fun _ r s => by
  cases r with | any => cases s with | any => refine of_makes pairOf_is fun _ _ _ e => ?_; subst e; exact .pair
theorem len_ret {xs : List Val} : Yields "Len" [.slice] .nat [.arr xs] (.nat xs.length) := ret1 fun _ r => by
  cases r with | slice s => refine of_makes (len_is s) fun _ _ _ e => ?_; subst e; exact .nat (a := ⟨_, none⟩) (by have := s.1; simp only [GoNat.Ok]; omega)
theorem toList_ret {xs : List Val} : Yields "ToList" [.slice] .list [.arr xs] (Model.ofItems xs) := ret1 fun _ r => by cases r with | slice s => exact of_makes (toList_is s) fun _ _ _ l => .list l
theorem ofList_ret {v : Val} {xs : List Val} (e : Model.items v = some xs) (hz : xs.length < 1152921504606846976) : Yields "OfList" [.list] .slice [v] (.arr xs) := ret1 fun _ r => by
  cases r with | list l => rw [Tree.items_of] at e; cases e; exact of_makes (ofList_is l hz) fun _ _ _ s => .slice s
theorem reverse_ret {v : Val} {xs : List Val} (e : Model.items v = some xs) (hz : xs.length < 1152921504606846976) : Yields "Reverse" [.list] .list [v] (Model.ofItems xs.reverse) := ret1 fun _ r => by
  cases r with | list l => rw [Tree.items_of] at e; cases e; exact of_makes (reverse_is l hz) fun _ _ _ s => .list s
theorem reverseOnto_ret {v b : Val} {xs : List Val} (e : Model.items v = some xs) (hz : xs.length < 1152921504606846976) : Yields "ReverseOnto" [.list, .list] .list [v, b] (Model.ofItems xs.reverse b) := ret2 fun _ r s => by
  cases r with | list l => cases s with | @list ys _ l' => rw [Tree.items_of] at e; cases e; rw [show Model.ofItems xs.reverse (Model.ofItems ys) = Model.ofItems (xs.reverse ++ ys) by simp only [Model.ofItems, List.foldr_append]]; exact of_makes (reverseOnto_is l l' hz) fun _ _ _ s => .list s
theorem append_ret {xs ys : List Val} (hz : (xs ++ ys).length < 1152921504606846976) : Yields "Append" [.slice, .slice] .slice [.arr xs, .arr ys] (.arr (xs ++ ys)) := ret2 fun _ r s => by
  cases r with | slice l => cases s with | slice l' => exact of_makes (append_is l l' (by rwa [List.length_append] at hz)) fun _ _ _ s => .slice s
theorem push_ret {xs : List Val} {y : Val} (hz : (xs ++ [y]).length < 1152921504606846976) : Yields "Push" [.slice, .any] .slice [.arr xs, y] (.arr (xs ++ [y])) := ret2 fun _ r s => by
  cases r with | slice l => cases s with | any => exact of_makes (push_is l (by simpa using hz)) fun _ _ _ s => .slice s
theorem setAt_ret {xs : List Val} {i : Nat} {x : Val} (hi : i < xs.length) : Yields "SetAt" [.slice, .nat, .any] .slice [.arr xs, .nat i, x] (.arr (xs.set i x)) := ret3 fun _ r s q => by
  cases r with
  | slice l =>
    cases q with
    | any =>
      cases s with
      | @nat a ha =>
        obtain ⟨s, m⟩ := a
        have hz := l.1
        cases m with
        | none => exact of_makes (setAt_is l rfl hi) fun _ _ _ s => .slice s
        | some m => simp only [GoNat.Ok, GoNat.val, Option.getD_some] at ha hi; omega
theorem slice_ret {xs : List Val} {i j : Nat} : Yields "Slice" [.slice, .nat, .nat] .slice [.arr xs, .nat i, .nat j] (.arr ((xs.drop i).take (j - i))) := ret3 fun _ r s q => by
  cases r with
  | slice l => cases s with | nat ha => cases q with | nat hb => rw [← Slice.slice_ok (top := 1152921504606846976) (by omega) ha hb (Nat.le_of_lt l.1)]; exact of_makes (slice_is l) fun _ _ _ s => .slice s

/-! ### Characters -/

theorem size_le_len : ∀ cs : List Char, size cs ≤ 4 * cs.length
  | [] => Nat.le_refl _
  | c :: cs => by have := size_le_len cs; have := size_le (c := c); rw [size_cons, List.length_cons]; omega
theorem runes_inj {cs ds : List Char} (e : cs.map (·.toNat) = ds.map (·.toNat)) : cs = ds := List.map_inj_right (fun _ _ => rune_inj) |>.1 e
theorem strChars_ret {s : String} : Yields "StrChars" [.str] .chars [.str s] (.chars (s.toList.map (·.toNat))) := ret1 fun _ r => by cases r with | str => rw [String.toList_ofList]; exact of_at strChars_is (.chars .plain)
theorem hostStr_ret {s : String} : Yields "HostStr" [.str] .str [.str s] (.str s) := ret1 fun _ r => by cases r with | str => exact of_at hostStr_is .str
theorem hostChar_ret {n : Nat} : Yields "HostChar" [.rune] .rune [.chr n] (.chr n) := ret1 fun _ r => by cases r with | rune => exact of_at hostChar_is .rune
theorem isStr_ret {s : String} : Yields "IsStr" [.str] .bool [.str s] (.bool true) := ret1 fun _ r => by cases r with | str => exact of_at isStr_is .bool
theorem isChar_ret {n : Nat} : Yields "IsChar" [.rune] .bool [.chr n] (.bool true) := ret1 fun _ r => by cases r with | rune => exact of_at isChar_is .bool
theorem isEmpty_ret {cs : List Nat} : Yields "Chars.IsEmpty" [.chars] .bool [.chars cs] (.bool cs.isEmpty) := ret1 fun _ r => by
  cases r with | @chars ds _ l => refine of_at (isEmpty_is l) ?_; rw [show (ds.map (·.toNat)).isEmpty = decide (ds = []) by cases ds <;> rfl]; exact .bool
theorem head_ret {c : Nat} {cs : List Nat} (hz : 4 * (c :: cs).length < 1152921504606846976) : Yields "Chars.Head" [.chars] .rune [.chars (c :: cs)] (.chr c) := ret1 fun _ r => by
  generalize e : Val.chars (c :: cs) = v at r
  cases r with
  | @chars ds _ l =>
    cases ds with
    | nil => cases e
    | cons d ds => cases e; exact of_at (Head_is l fun t x hx => by subst hx; have := l.size_le; have := size_le_len (d :: ds); simp only [List.length_cons, List.length_map] at *; omega) .rune
theorem tail_ret {c : Nat} {cs : List Nat} (hz : 4 * (c :: cs).length < 1152921504606846976) : Yields "Chars.Tail" [.chars] .chars [.chars (c :: cs)] (.chars cs) := ret1 fun _ r => by
  generalize e : Val.chars (c :: cs) = v at r
  cases r with
  | @chars ds _ l =>
    cases ds with
    | nil => cases e
    | cons d ds => cases e; obtain ⟨v', l', c⟩ := Tail_is (h := by assumption) (more := by assumption) (alone := by assumption) l fun t x hx => by subst hx; have := l.size_le; have := size_le_len (d :: ds); simp only [List.length_cons, List.length_map] at *; omega
                   exact of_at c (.chars l')
theorem strOfChars_ret {cs : List Nat} {v : Val} (e : Model.text cs = some v) (hz : 4 * cs.length < 1152921504606846976) : Yields "StrOfChars" [.chars] .str [.chars cs] v := ret1 fun _ r => by
  cases r with
  | @chars ds _ l =>
    rw [Model.Runtime.text_of] at e; cases e
    obtain ⟨H', x, k, c⟩ := strOfChars_is (h := by assumption) (more := by assumption) (alone := by assumption) l (by have := size_le_len ds; rw [List.length_map] at hz; omega)
    exact ⟨H', _, x.grow.keeps, .str, k, c⟩
theorem reverseChars_ret {cs : List Nat} (hz : 4 * cs.length < 1152921504606846976) : Yields "ReverseChars" [.chars] .chars [.chars cs] (.chars cs.reverse) := ret1 fun w r => by
  cases r with | @chars ds _ l => rw [← List.map_reverse]; exact of_makes (ReverseChars_is w l (by have := size_le_len ds; rw [List.length_map] at hz; omega)) fun _ _ _ l => .chars l
theorem reverseCharsOnto_ret {cs es : List Nat} (hz : 4 * cs.length < 1152921504606846976) : Yields "ReverseCharsOnto" [.chars, .chars] .chars [.chars cs, .chars es] (.chars (cs.reverse ++ es)) := ret2 fun w r s => by
  cases r with | @chars ds _ l => cases s with | chars l' => rw [← List.map_reverse, ← List.map_append]; exact of_makes (ReverseCharsOnto_is w l l' (by have := size_le_len ds; rw [List.length_map] at hz; omega)) fun _ _ _ l => .chars l
theorem sliceOfChars_ret {cs : List Nat} (hz : 4 * cs.length < 1152921504606846976) : Yields "SliceOfChars" [.chars] .runes [.chars cs] (.arr (cs.map .chr)) := ret1 fun w r => by
  cases r with | @chars ds _ l => rw [List.map_map]; exact of_makes (sliceOfChars_is l (by have := size_le_len ds; rw [List.length_map] at hz; omega)) fun _ _ _ l => .runes l
theorem runes_val : ∀ {vs : List Val} {cs : List Nat}, Model.runes vs = some cs → vs = cs.map .chr
  | [], _, e => by cases e; rfl
  | v :: vs, cs, e => by
    cases v <;> simp only [Model.runes, reduceCtorEq] at e
    obtain ⟨es, h, rfl⟩ := Option.map_eq_some_iff.1 e
    rw [runes_val h]; rfl
theorem charsOf_ret {vs : List Val} {cs : List Nat} (e : Model.runes vs = some cs) : Yields "CharsOf" [.runes] .chars [.arr vs] (.chars cs) := ret1 fun _ r => by
  cases r with
  | @runes ds _ l =>
    have := runes_val e
    rw [show (ds.map fun c => Val.chr c.toNat) = (ds.map (·.toNat)).map .chr by rw [List.map_map]; rfl] at this
    rw [← List.map_inj_right (f := Val.chr) (fun _ _ e => Val.chr.inj e) |>.1 this]; exact of_makes (charsOf_is l) fun _ _ _ l => .chars l
theorem consChar_ret {c : Nat} {cs : List Nat} (hz : 4 * cs.length < 1152921504606846976) : Yields "ConsChar" [.rune, .chars] .chars [.chr c, .chars cs] (.chars (c :: cs)) := ret2 fun w r s => by
  cases r with
  | rune =>
    cases s with
    | @chars ds _ l =>
      obtain ⟨H', u, g, l', k, c⟩ := ConsChar_is (h := by assumption) (more := by assumption) (alone := by assumption) w l (by have := size_le_len ds; rw [List.length_map] at hz; omega)
      rw [← List.map_cons (f := Char.toNat)]; exact ⟨H', u, g.keeps, .chars l', k, c⟩

/-! ## Every value is held somewhere

`Yields` says something of a call whose arguments some memory holds. One does, whatever they are, if they are of the types and of a size
that Go has room for. -/

/-- `v` is a value of the type `t`. -/
def Of : T → Val → Prop
  | .nat, .nat _ | .int, .int _ | .str, .str _ | .bool, .bool _ | .any, _ | .ptr, .ptr _ => True
  | .u64, .u w n => w = 64 ∧ n < 2 ^ 64
  | .num64, .lit i => 0 ≤ i ∧ i < 2 ^ 64
  | .int64, .lit i => -(2 ^ 63) ≤ i ∧ i < 2 ^ 63
  | .index, .index n => n < 2 ^ 63
  | .rune, .chr n => ∃ c : Char, n = c.toNat
  | .chars, .chars cs => ∃ ds : List Char, cs = ds.map (·.toNat)
  | .list, v => ∃ xs, v = Model.ofItems xs
  | .slice, .arr xs => xs.length < 1152921504606846976
  | .runes, .arr xs => ∃ cs : List Char, xs = cs.map fun c => .chr c.toNat
  | .pair, v => ∃ a b, v = .data "rt.Pair" [("A", a), ("B", b)]
  | _, _ => False
theorem list_held : ∀ (xs : List Val) (H : Heap), ∃ H' w, Ext H H' ∧ Lst H' xs w
  | [], H => ⟨H, _, .refl, .nil⟩
  | x :: xs, H => by
    obtain ⟨H', w, e, l⟩ := list_held xs H
    have e' : Ext H' (H' ++ [.o "List" [("Head", .any x), ("Tail", w)]]) := ⟨_, rfl, rfl⟩
    exact ⟨_, _, e.trans e', .cons get0 (l.ext e')⟩
theorem is_held {t v} (o : Of t v) (H : Heap) : ∃ H' w, Ext H H' ∧ Rep H' t v w := by
  cases t <;> cases v <;> simp only [Of] at o
  case nat.nat n => exact ⟨H, _, .refl, of_rep (natOf_spec n)⟩
  case int.int i => exact ⟨H, intV (intOwned i), .refl, by have r := Rep.int (H := H) (intOwned_spec i).1; rw [(intOwned_spec i).2] at r; exact r⟩
  case u64.u w n => obtain ⟨rfl, o⟩ := o; exact ⟨H, _, .refl, .u64 o⟩
  case num64.lit i => obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le o.1; exact ⟨H, _, .refl, .num64 (by omega)⟩
  case int64.lit i => exact ⟨H, _, .refl, .int64 o.1 o.2⟩
  case str.str s => exact ⟨H, _, .refl, str_rep⟩
  case bool.bool b => exact ⟨H, _, .refl, .bool⟩
  case index.index n => exact ⟨H, _, .refl, .index o⟩
  case rune.chr n => obtain ⟨c, rfl⟩ := o; exact ⟨H, _, .refl, .rune⟩
  case chars.chars cs => obtain ⟨ds, rfl⟩ := o; exact ⟨H, _, .refl, .chars .plain⟩
  case ptr.ptr v => exact ⟨H ++ [.any v], _, ⟨_, rfl, rfl⟩, .ptr get0⟩
  case slice.arr xs => exact ⟨_, _, ext_tab fun _ => rfl, .slice (slc_full o (Nat.le_refl _))⟩
  case runes.arr xs =>
    obtain ⟨cs, rfl⟩ := o
    exact ⟨H ++ cs.map rune, _, ⟨_, rfl, by simp [rune, calm]⟩, .runes ⟨H.length, cs.length, rfl, Nat.le_refl _, by simp, by rw [List.drop_left]; exact List.take_of_length_le (by simp)⟩⟩
  all_goals first
    | exact ⟨H, _, .refl, .any⟩
    | (obtain ⟨xs, o⟩ := o; rw [o]; obtain ⟨H', w, e, l⟩ := list_held xs H; exact ⟨H', w, e, .list l⟩)
    | (obtain ⟨a, b, o⟩ := o; rw [o]; exact ⟨H, _, .refl, .pair⟩)
/-- The memory that a program starts with. -/
theorem wf_start : WF [xcell .ext (-1) 0 .nil .nil true] := by
  have only : ∀ (a : Nat) (v : V), ([xcell .ext (-1) 0 .nil .nil true] : Heap)[a]? = some v → calm v = true := by
    intro a v h; match a, h with | 0, h => cases h; rfl | _ + 1, h => cases h
  refine ⟨rfl, fun a v h c => ?_, fun a a' k k' u u' n n' r m m' nx nx' b b' h h' x y => ?_⟩
  · rw [only a v h] at c; cases c
  · exact absurd (calm_x.1 (only a _ x)) h
inductive Ofs : List T → List Val → Prop
  | nil : Ofs [] []
  | cons {t v ts vs} : Of t v → Ofs ts vs → Ofs (t :: ts) (v :: vs)
theorem Reps.keep {H H' ts vs us} (r : Reps H ts vs us) (k : Keeps H H') : Reps H' ts vs us := by
  induction r with
  | nil => exact .nil
  | cons a _ ih => exact .cons (k.2 _ _ _ a) ih
theorem all_held {ts vs} (o : Ofs ts vs) : ∃ H us, WF H ∧ Reps H ts vs us := by
  induction o with
  | nil => exact ⟨_, _, wf_start, .nil⟩
  | cons o _ ih =>
    obtain ⟨H, us, w, r⟩ := ih
    obtain ⟨H', u, e, a⟩ := is_held o H
    exact ⟨H', u :: us, e.grow.wf w, .cons a (r.keep e.grow.keeps)⟩
end Leanto.Backend.Go.Rt
