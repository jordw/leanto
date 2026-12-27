import Leanto.Backend.Go.GoState
/-!
# The operations

What GoTree.lean writes of each operation gives what the operation gives. First the runtime's functions, on values that are the same on
both sides; then the trees that call them.
-/
namespace Leanto.Backend.Go.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Tree
open RuntimeGo
open Check.Read Model
attribute [local instance] goLang

section
variable {W : W} {t : Ty} {d : Data} {w : J} {v : Val} {c : Cx}

/-! ## Values by their types -/

/-- Values of one type. -/
abbrev Alls (W : Tree.W) := Backend.Tree.Alls (SameL W)
/-! ## Lists -/

theorem chars_of {n k} (hd : W.data t = some d) (hk : d.kind = .chars) (hc : d.ctors = [n, (k, [("head", .char), ("tail", t)])]) :
    ∀ {cs l r}, (∀ a ∈ cs, Nat.isValidChar a) → Same W t l (.chars r) →
      Same W t ((cs.map J.num).foldr (fun h t => .obj [("head", h), ("tail", t)]) l) (.chars (cs ++ r))
  | [], _, _, _, h => h
  | a :: cs, _, _, hv, h => .chars hd hk hc (hv a (by simp)) (chars_of hd hk hc (fun b hb => hv b (by simp [hb])) h)
theorem chars_each (hW : W.ok = true) (hd : W.data t = some d) (hk : d.kind = .chars) : ∀ {cs w}, Same W t w (.chars cs) →
    w.list? = some (cs.map .num) ∧ ∀ a ∈ cs, Nat.isValidChar a
  | [], _, h => by
    rcases same_chars hW h hd hk with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, e, _⟩
    · exact ⟨rfl, by simp⟩
    · cases e
  | a :: cs, _, h => by
    rcases same_chars hW h hd hk with ⟨_, e⟩ | ⟨_, _, _, _, _, _, rfl, e, h1, h2⟩
    · cases e
    · cases e
      obtain ⟨e1, e2⟩ := chars_each hW hd hk h2
      refine ⟨by simp [J.list?, e1], fun b hb => ?_⟩
      rcases List.mem_cons.1 hb with rfl | hb
      · exact h1
      · exact e2 b hb
theorem is_chars (hW : W.ok = true) (h : Same W t w v) (hd : W.data t = some d) (hk : d.kind = .chars) : ∃ cs, v = .chars cs := by
  rcases same_chars hW h hd hk with ⟨_, e⟩ | ⟨_, _, _, _, _, _, _, e, _⟩ <;> exact ⟨_, e⟩
theorem nums_of : ∀ cs : List Nat, J.nums? (cs.map .num) = some cs
  | [] => rfl
  | c :: cs => by simp [J.nums?, nums_of cs]
theorem each_nums : ∀ {cs : List Nat}, (∀ a ∈ cs, Nat.isValidChar a) → Alls W .char (cs.map .num) (cs.map .chr)
  | [], _ => .nil
  | c :: cs, h => .cons (.chr (h c (by simp))) (each_nums fun a ha => h a (by simp [ha]))
theorem nums_each {js vs} (h : Alls W .char js vs) : ∃ cs : List Nat, js = cs.map .num ∧ vs = cs.map .chr ∧ ∀ a ∈ cs, Nat.isValidChar a :=
  Alls.ind (P := fun js vs => ∃ cs : List Nat, js = cs.map .num ∧ vs = cs.map .chr ∧ ∀ a ∈ cs, Nat.isValidChar a) ⟨[], rfl, rfl, by simp⟩
    (fun h _ ⟨cs, e1, e2, e3⟩ => by
      obtain ⟨n, hn, rfl, rfl⟩ := same_chr h
      refine ⟨n :: cs, by simp [e1], by simp [e2], fun a ha => ?_⟩
      rcases List.mem_cons.1 ha with rfl | ha
      · exact hn
      · exact e3 a ha) h
theorem runes_of : ∀ cs : List Nat, runes (cs.map .chr) = some cs
  | [] => rfl
  | c :: cs => by simp [runes, runes_of cs]

end

/-! ## The runtime's functions -/

section
variable {W : W} {t : Ty} {w : J} {c : Cx}
theorem rt_strLt {ws vs} (h : SameL W [.str, .str] ws vs) (ho : gop .strLt ws = some w) : ∃ v, Model.rt "StrLt" vs = some v ∧ Same W boolTy w v := by
  obtain ⟨_, _, _, _, rfl, rfl, h1, h⟩ := one_args h
  obtain ⟨_, _, _, _, rfl, rfl, h2, h⟩ := one_args h
  obtain ⟨rfl, rfl⟩ := no_args h
  obtain ⟨a, rfl, rfl⟩ := same_str h1
  obtain ⟨b, rfl, rfl⟩ := same_str h2
  simp only [gop, Option.some.injEq] at ho; subst ho
  refine ⟨.bool (decide (a < b)), by simp [Model.rt], ?_⟩
  rw [runeLt_eq, show decide (a.toList < b.toList) = decide (a < b) from decide_eq_decide.mpr String.toList_lt_toList_iff]; exact .bool
/-- The type of a list of characters. -/
def Chars (W : Tree.W) (t : Ty) : Prop := ∃ d, W.data t = some d ∧ d.kind = .chars
theorem chars_same (hW : W.ok = true) (ht : Chars W t) {cs} (h : ∀ a ∈ cs, Nat.isValidChar a) : Same W t (jlist (cs.map .num)) (.chars cs) := by
  obtain ⟨d, hd, hk⟩ := ht
  obtain ⟨n, k, hc⟩ := (W.fine hW hd).chars hk
  have := chars_of (r := []) hd hk hc h (.noChars hd hk)
  rwa [List.append_nil] at this
theorem same_chars_of (hW : W.ok = true) (ht : Chars W t) {v} (h : Same W t w v) : ∃ cs, v = .chars cs ∧ w.list? = some (cs.map .num) ∧ ∀ a ∈ cs, Nat.isValidChar a := by
  obtain ⟨d, hd, hk⟩ := ht
  obtain ⟨cs, rfl⟩ := is_chars hW h hd hk
  exact ⟨cs, rfl, chars_each hW hd hk h⟩
theorem rt_chars (hW : W.ok = true) (ht : Chars W t) {ws vs} (h : SameL W [.str] ws vs) (ho : gop .strChars ws = some w) :
    ∃ v, Model.rt "StrChars" vs = some v ∧ Same W t w v := by
  obtain ⟨_, _, _, _, rfl, rfl, h1, h⟩ := one_args h
  obtain ⟨rfl, rfl⟩ := no_args h
  obtain ⟨a, rfl, rfl⟩ := same_str h1
  simp only [gop, Option.some.injEq] at ho; subst ho
  refine ⟨.chars (a.toList.map (·.toNat)), by simp [Model.rt], ?_⟩
  have := chars_same (cs := a.toList.map (·.toNat)) hW ht (fun a ha => by obtain ⟨c, _, rfl⟩ := List.mem_map.1 ha; exact valid_char c)
  simpa [List.map_map, Function.comp_def] using this
theorem rt_string (hW : W.ok = true) (ht : Chars W t) {ws vs} (h : SameL W [t] ws vs) (ho : gop .strOfChars ws = some w) :
    ∃ v, Model.rt "StrOfChars" vs = some v ∧ Same W .str w v := by
  obtain ⟨_, _, _, _, rfl, rfl, h1, h⟩ := one_args h
  obtain ⟨rfl, rfl⟩ := no_args h
  obtain ⟨cs, rfl, a, b⟩ := same_chars_of hW ht h1
  have hv : (cs.all fun n => decide n.isValidChar) = true := by simpa using b
  simp only [gop, a, nums_of, hv, Option.bind_eq_bind, Option.bind_some, ite_true, Option.some.injEq] at ho; subst ho
  exact ⟨.str _, by simp only [Model.rt, ite_true, Model.text, hv], .str⟩
theorem rt_charOf {ws vs} (h : SameL W [.nat] ws vs) (ho : gop .charOfNat ws = some w) : ∃ v, Model.rt "CharOfNat" vs = some v ∧ Same W .char w v := by
  obtain ⟨_, _, _, _, rfl, rfl, h1, h⟩ := one_args h
  obtain ⟨rfl, rfl⟩ := no_args h
  obtain ⟨a, rfl, rfl⟩ := same_nat h1
  simp only [gop, Option.some.injEq] at ho; subst ho
  refine ⟨.chr (Char.ofNat a).toNat, by simp [Model.rt], ?_⟩
  rw [← ofNat_eq]; exact .chr (valid_char _)
theorem same_elems (hW : W.ok = true) {d n k u v} (hd : W.data t = some d) (hk : d.kind = .list) (hc : d.ctors = [n, (k, [("head", u), ("tail", t)])])
    (h : Same W t w v) : ∃ js vs, w.list? = some js ∧ v = ofItems vs ∧ Alls W u js vs := list_each hW hd hk hc h
theorem rt_one {f vs v} (h : (items v).map f = some vs) : ∀ {g}, g = "OfList" ∧ (f : List Val → Val) = .arr ∨ g = "Reverse" ∧ f = (fun xs => ofItems xs.reverse) →
    Model.rt g [v] = some vs := by
  intro g hg
  cases v with
  | nil | ptr => rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simpa [Model.rt] using h
  | _ => simp [items] at h
theorem rt_ofList (hW : W.ok = true) {d n k u} (hd : W.data t = some d) (hk : d.kind = .list) (hc : d.ctors = [n, (k, [("head", u), ("tail", t)])])
    {ws vs} (h : SameL W [t] ws vs) (ho : gop .arrOfList ws = some w) : ∃ v, Model.rt "OfList" vs = some v ∧ Same W (.arr u) w v := by
  obtain ⟨_, _, _, _, rfl, rfl, h1, h⟩ := one_args h
  obtain ⟨rfl, rfl⟩ := no_args h
  obtain ⟨js, vs, a, rfl, b⟩ := list_each hW hd hk hc h1
  simp only [gop, a, Option.map_some, Option.some.injEq] at ho; subst ho
  exact ⟨_, rt_one (by rw [items_of]; rfl) (.inl ⟨rfl, rfl⟩), .arr b⟩
theorem rt_sliceOfChars (hW : W.ok = true) (ht : Chars W t) {ws vs} (h : SameL W [t] ws vs) (ho : gop .arrOfList ws = some w) :
    ∃ v, Model.rt "SliceOfChars" vs = some v ∧ Same W (.arr .char) w v := by
  obtain ⟨_, _, _, _, rfl, rfl, h1, h⟩ := one_args h
  obtain ⟨rfl, rfl⟩ := no_args h
  obtain ⟨cs, rfl, a, b⟩ := same_chars_of hW ht h1
  simp only [gop, a, Option.map_some, Option.some.injEq] at ho; subst ho
  exact ⟨.arr (cs.map .chr), by simp [Model.rt], .arr (each_nums b)⟩
theorem rt_toList {d n k u} (hd : W.data t = some d) (hk : d.kind = .list) (hc : d.ctors = [n, (k, [("head", u), ("tail", t)])])
    {ws vs} (h : SameL W [.arr u] ws vs) (ho : gop .arrToList ws = some w) : ∃ v, Model.rt "ToList" vs = some v ∧ Same W t w v := by
  obtain ⟨_, _, _, _, rfl, rfl, h1, h⟩ := one_args h
  obtain ⟨rfl, rfl⟩ := no_args h
  obtain ⟨js, vs, rfl, rfl, b⟩ := same_arr h1
  simp only [gop, Option.some.injEq] at ho; subst ho
  exact ⟨ofItems vs, by simp [Model.rt], list_of hd hk hc b⟩
theorem rt_reverse (hW : W.ok = true) {d n k u} (hd : W.data t = some d) (hk : d.kind = .list) (hc : d.ctors = [n, (k, [("head", u), ("tail", t)])])
    {ws vs} (h : SameL W [t, t] ws vs) (ho : gop .listRevAppend ws = some w) : ∃ v, Model.rt "ReverseOnto" vs = some v ∧ Same W t w v := by
  obtain ⟨_, _, _, _, rfl, rfl, h1, h⟩ := one_args h
  obtain ⟨_, _, _, _, rfl, rfl, h2, h⟩ := one_args h
  obtain ⟨rfl, rfl⟩ := no_args h
  obtain ⟨js, vs, a, rfl, b⟩ := list_each hW hd hk hc h1
  obtain ⟨js', vs', a', rfl, b'⟩ := list_each hW hd hk hc h2
  simp only [gop, a, a', Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at ho; subst ho
  refine ⟨ofItems vs.reverse (ofItems vs'), by simp [Model.rt, items_of], ?_⟩
  rw [show ofItems vs.reverse (ofItems vs') = ofItems (vs.reverse ++ vs') from List.foldr_append.symm]
  exact list_of hd hk hc (b.reverse.append b')
theorem rt_reverse1 (hW : W.ok = true) {d n k u} (hd : W.data t = some d) (hk : d.kind = .list) (hc : d.ctors = [n, (k, [("head", u), ("tail", t)])])
    {j vs} (h : SameL W [t] [j] vs) (ho : gop .listRevAppend [j, .null] = some w) : ∃ v, Model.rt "Reverse" vs = some v ∧ Same W t w v := by
  obtain ⟨_, _, _, _, e, rfl, h1, h⟩ := one_args h
  obtain ⟨rfl, rfl⟩ := no_args h
  cases e
  obtain ⟨js, vs, a, rfl, b⟩ := list_each hW hd hk hc h1
  simp only [gop, a, J.list?, Option.bind_eq_bind, Option.bind_some, Option.some.injEq, List.append_nil] at ho; subst ho
  exact ⟨_, rt_one (by rw [items_of]; rfl) (.inr ⟨rfl, rfl⟩), list_of hd hk hc b.reverse⟩
theorem rt_reverseChars (hW : W.ok = true) (ht : Chars W t) {ws vs} (h : SameL W [t, t] ws vs) (ho : gop .listRevAppend ws = some w) :
    ∃ v, Model.rt "ReverseCharsOnto" vs = some v ∧ Same W t w v := by
  obtain ⟨_, _, _, _, rfl, rfl, h1, h⟩ := one_args h
  obtain ⟨_, _, _, _, rfl, rfl, h2, h⟩ := one_args h
  obtain ⟨rfl, rfl⟩ := no_args h
  obtain ⟨cs, rfl, a, b⟩ := same_chars_of hW ht h1
  obtain ⟨cs', rfl, a', b'⟩ := same_chars_of hW ht h2
  simp only [gop, a, a', Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at ho; subst ho
  refine ⟨.chars (cs.reverse ++ cs'), by simp [Model.rt], ?_⟩
  rw [← List.map_reverse, ← List.map_append]
  exact chars_same hW ht fun x hx => (List.mem_append.1 hx).elim (fun h => b x (List.mem_reverse.1 h)) (b' x)
theorem rt_reverseChars1 (hW : W.ok = true) (ht : Chars W t) {j vs} (h : SameL W [t] [j] vs) (ho : gop .listRevAppend [j, .null] = some w) :
    ∃ v, Model.rt "ReverseChars" vs = some v ∧ Same W t w v := by
  obtain ⟨_, _, _, _, e, rfl, h1, h⟩ := one_args h
  obtain ⟨rfl, rfl⟩ := no_args h
  cases e
  obtain ⟨cs, rfl, a, b⟩ := same_chars_of hW ht h1
  simp only [gop, a, J.list?, Option.bind_eq_bind, Option.bind_some, Option.some.injEq, List.append_nil] at ho; subst ho
  refine ⟨.chars cs.reverse, by simp [Model.rt], ?_⟩
  rw [← List.map_reverse]; exact chars_same hW ht fun x hx => b x (List.mem_reverse.1 hx)
theorem rt_append {u} {ws vs} (h : SameL W [.arr u, .arr u] ws vs) (ho : gop .arrAppend ws = some w) : ∃ v, Model.rt "Append" vs = some v ∧ Same W (.arr u) w v := by
  obtain ⟨_, _, _, _, rfl, rfl, h1, h⟩ := one_args h
  obtain ⟨_, _, _, _, rfl, rfl, h2, h⟩ := one_args h
  obtain ⟨rfl, rfl⟩ := no_args h
  obtain ⟨js, vs, rfl, rfl, b⟩ := same_arr h1
  obtain ⟨js', vs', rfl, rfl, b'⟩ := same_arr h2
  simp only [gop, Option.some.injEq] at ho; subst ho
  exact ⟨.arr (vs ++ vs'), by simp [Model.rt], .arr (b.append b')⟩
theorem rt_slice {u} {ws vs} (h : SameL W [.arr u, .nat, .nat] ws vs) (ho : gop .arrSlice ws = some w) : ∃ v, Model.rt "Slice" vs = some v ∧ Same W (.arr u) w v := by
  obtain ⟨_, _, _, _, rfl, rfl, h1, h⟩ := one_args h
  obtain ⟨_, _, _, _, rfl, rfl, h2, h⟩ := one_args h
  obtain ⟨_, _, _, _, rfl, rfl, h3, h⟩ := one_args h
  obtain ⟨rfl, rfl⟩ := no_args h
  obtain ⟨js, vs, rfl, rfl, b⟩ := same_arr h1
  obtain ⟨i, rfl, rfl⟩ := same_nat h2
  obtain ⟨k, rfl, rfl⟩ := same_nat h3
  simp only [gop, Option.some.injEq, (natOf_spec _).2] at ho; subst ho
  exact ⟨.arr _, by simp only [Model.rt, ite_true], .arr ((b.drop _).take _)⟩
theorem rt_push {u} {ws vs} (h : SameL W [.arr u, u] ws vs) (ho : gop .arrPush ws = some w) : ∃ v, Model.rt "Push" vs = some v ∧ Same W (.arr u) w v := by
  obtain ⟨_, _, _, _, rfl, rfl, h1, h⟩ := one_args h
  obtain ⟨_, _, v, _, rfl, rfl, h2, h⟩ := one_args h
  obtain ⟨rfl, rfl⟩ := no_args h
  obtain ⟨js, vs, rfl, rfl, b⟩ := same_arr h1
  simp only [gop, Option.some.injEq] at ho; subst ho
  exact ⟨.arr (vs ++ [v]), by cases v <;> simp [Model.rt], .arr (b.append (.cons h2 .nil))⟩
theorem rt_len {u} {ws vs} (h : SameL W [.arr u] ws vs) (ho : gop .arrSize ws = some w) : ∃ v, Model.rt "Len" vs = some v ∧ Same W .nat w v := by
  obtain ⟨_, _, _, _, rfl, rfl, h1, h⟩ := one_args h
  obtain ⟨rfl, rfl⟩ := no_args h
  obtain ⟨js, vs, rfl, rfl, b⟩ := same_arr h1
  simp only [gop, Option.some.injEq] at ho; subst ho
  exact ⟨.nat vs.length, by simp [Model.rt], by rw [b.length]; exact .nat⟩
theorem rt_set {u} {ws vs} (h : SameL W [.arr u, .nat, u] ws vs) (ho : gop .arrSet ws = some w) : ∃ v, Model.rt "SetAt" vs = some v ∧ Same W (.arr u) w v := by
  obtain ⟨_, _, _, _, rfl, rfl, h1, h⟩ := one_args h
  obtain ⟨_, _, _, _, rfl, rfl, h2, h⟩ := one_args h
  obtain ⟨_, _, v, _, rfl, rfl, h3, h⟩ := one_args h
  obtain ⟨rfl, rfl⟩ := no_args h
  obtain ⟨js, vs, rfl, rfl, b⟩ := same_arr h1
  obtain ⟨n, rfl, rfl⟩ := same_nat h2
  simp only [gop, (natOf_spec _).2] at ho; split at ho <;> cases ho
  rename_i hn
  exact ⟨.arr (vs.set n v), by have := b.length; simp [Model.rt]; omega, .arr (b.set h3 n)⟩
end

end Leanto.Backend.Go.Tree
