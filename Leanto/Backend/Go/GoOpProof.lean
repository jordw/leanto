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

theorem same_nat (h : Same W .nat w v) : ∃ n, w = .gnat (natOf n) ∧ v = .nat n := by
  cases h with | nat => exact ⟨_, rfl, rfl⟩ | _ => simp_all [Tree.W.data]
theorem same_int (h : Same W .int w v) : ∃ i, w = .gint (intOwned i) ∧ v = .int i := by
  cases h with | int => exact ⟨_, rfl, rfl⟩ | _ => simp_all [Tree.W.data]
theorem same_str (h : Same W .str w v) : ∃ s, w = .str s ∧ v = .str s := by
  cases h with | str => exact ⟨_, rfl, rfl⟩ | _ => simp_all [Tree.W.data]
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

theorem data_eq (hc : c.w = W) (t : Ty) : c.data t = W.data t := by rw [← hc]; cases t <;> rfl
/-- What a list's type is. -/
theorem elem_of (hc : c.w = W) (hW : W.ok = true) {u} (h : elemOf c t = some u) :
    ∃ d n k, W.data t = some d ∧ d.ctors = [n, (k, [("head", u), ("tail", t)])] ∧ (d.kind = .list ∨ d.kind = .chars ∧ u = .char) := by
  simp only [Backend.Tree.elemOf, Option.bind_eq_bind, Option.bind_eq_some_iff, data_eq hc] at h
  obtain ⟨d, hd, h⟩ := h
  split at h <;> try cases h
  rename_i hk; simp only [Bool.or_eq_true, beq_iff_eq] at hk
  rcases hk with hk | hk
  · obtain ⟨n, k, u', hc'⟩ := (W.fine hW hd).list hk
    rw [hc'] at h; simp at h; subst h
    exact ⟨d, _, k, hd, hc', .inl hk⟩
  · obtain ⟨n, k, hc'⟩ := (W.fine hW hd).chars hk
    rw [hc'] at h; simp at h; subst h
    exact ⟨d, _, k, hd, hc', .inr ⟨hk, rfl⟩⟩
theorem items_of : ∀ vs, items (ofItems vs) = some vs
  | [] => rfl
  | v :: vs => by simp [ofItems, items, Model.cons] ; exact items_of vs
theorem list_of {n k u js vs r l} (hd : W.data t = some d) (hk : d.kind = .list) (hc : d.ctors = [n, (k, [("head", u), ("tail", t)])])
    (h : Each W u js vs) (hr : Same W t l r) : Same W t (js.foldr (fun h t => .obj [("head", h), ("tail", t)]) l) (ofItems vs r) :=
  Each.ind (P := fun js vs => Same W t (js.foldr (fun h t => .obj [("head", h), ("tail", t)]) l) (ofItems vs r)) hr (fun a _ b => .cons hd hk hc a b) h
theorem list_each (hW : W.ok = true) {n k u} (hd : W.data t = some d) (hk : d.kind = .list) (hc : d.ctors = [n, (k, [("head", u), ("tail", t)])]) :
    ∀ {w v}, Same W t w v → ∃ js vs, w.list? = some js ∧ v = ofItems vs ∧ Each W u js vs := by
  intro w v h
  generalize hs : sizeOf w = m
  induction m using Nat.strongRecOn generalizing w v with
  | _ m ih =>
    rcases same_list hW h hd hk with ⟨rfl, rfl⟩ | ⟨_, _, _, _, a, _, _, hc', rfl, rfl, h1, h2⟩
    · exact ⟨[], [], rfl, rfl, .nil⟩
    · rw [hc] at hc'; simp at hc'; obtain ⟨_, _, rfl⟩ := hc'
      obtain ⟨js, vs, e1, rfl, b⟩ := ih _ (by subst hs; simp; omega) h2 rfl
      exact ⟨_, a :: vs, by simp [J.list?, e1], rfl, .cons h1 b⟩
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
theorem each_nums : ∀ {cs : List Nat}, (∀ a ∈ cs, Nat.isValidChar a) → Each W .char (cs.map .num) (cs.map .chr)
  | [], _ => .nil
  | c :: cs, h => .cons (.chr (h c (by simp))) (each_nums fun a ha => h a (by simp [ha]))
theorem nums_each {js vs} (h : Each W .char js vs) : ∃ cs : List Nat, js = cs.map .num ∧ vs = cs.map .chr ∧ ∀ a ∈ cs, Nat.isValidChar a :=
  Each.ind (P := fun js vs => ∃ cs : List Nat, js = cs.map .num ∧ vs = cs.map .chr ∧ ∀ a ∈ cs, Nat.isValidChar a) ⟨[], rfl, rfl, by simp⟩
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
theorem one_args {ts ws vs t} (h : SameL W (t :: ts) ws vs) : ∃ j js v vs', ws = j :: js ∧ vs = v :: vs' ∧ Same W t j v ∧ SameL W ts js vs' := by
  cases h with | cons a b => exact ⟨_, _, _, _, rfl, rfl, a, b⟩
theorem no_args {ws vs} (h : SameL W [] ws vs) : ws = [] ∧ vs = [] := by cases h; exact ⟨rfl, rfl⟩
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
  exact ⟨_, by simp only [Model.rt, ite_true, Model.text, hv], .str⟩
theorem rt_charOf {ws vs} (h : SameL W [.nat] ws vs) (ho : gop .charOfNat ws = some w) : ∃ v, Model.rt "CharOfNat" vs = some v ∧ Same W .char w v := by
  obtain ⟨_, _, _, _, rfl, rfl, h1, h⟩ := one_args h
  obtain ⟨rfl, rfl⟩ := no_args h
  obtain ⟨a, rfl, rfl⟩ := same_nat h1
  simp only [gop, Option.some.injEq] at ho; subst ho
  refine ⟨.chr (Char.ofNat a).toNat, by simp [Model.rt], ?_⟩
  rw [← ofNat_eq]; exact .chr (valid_char _)
theorem same_elems (hW : W.ok = true) {d n k u v} (hd : W.data t = some d) (hk : d.kind = .list) (hc : d.ctors = [n, (k, [("head", u), ("tail", t)])])
    (h : Same W t w v) : ∃ js vs, w.list? = some js ∧ v = ofItems vs ∧ Each W u js vs := list_each hW hd hk hc h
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
  exact ⟨ofItems vs, by simp [Model.rt], list_of hd hk hc b (.nil hd hk)⟩
theorem jlist_append (js js' : List J) : jlist (js ++ js') = js.foldr (fun h t => .obj [("head", h), ("tail", t)]) (jlist js') := by simp [jlist]
theorem rt_reverse (hW : W.ok = true) {d n k u} (hd : W.data t = some d) (hk : d.kind = .list) (hc : d.ctors = [n, (k, [("head", u), ("tail", t)])])
    {ws vs} (h : SameL W [t, t] ws vs) (ho : gop .listRevAppend ws = some w) : ∃ v, Model.rt "ReverseOnto" vs = some v ∧ Same W t w v := by
  obtain ⟨_, _, _, _, rfl, rfl, h1, h⟩ := one_args h
  obtain ⟨_, _, _, _, rfl, rfl, h2, h⟩ := one_args h
  obtain ⟨rfl, rfl⟩ := no_args h
  obtain ⟨js, vs, a, rfl, b⟩ := list_each hW hd hk hc h1
  obtain ⟨js', vs', a', rfl, b'⟩ := list_each hW hd hk hc h2
  simp only [gop, a, a', Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at ho; subst ho
  refine ⟨ofItems vs.reverse (ofItems vs'), by simp [Model.rt, items_of], ?_⟩
  rw [jlist_append]; exact list_of hd hk hc b.reverse (list_of hd hk hc b' (.nil hd hk))
theorem rt_reverse1 (hW : W.ok = true) {d n k u} (hd : W.data t = some d) (hk : d.kind = .list) (hc : d.ctors = [n, (k, [("head", u), ("tail", t)])])
    {j vs} (h : SameL W [t] [j] vs) (ho : gop .listRevAppend [j, .null] = some w) : ∃ v, Model.rt "Reverse" vs = some v ∧ Same W t w v := by
  obtain ⟨_, _, _, _, e, rfl, h1, h⟩ := one_args h
  obtain ⟨rfl, rfl⟩ := no_args h
  cases e
  obtain ⟨js, vs, a, rfl, b⟩ := list_each hW hd hk hc h1
  simp only [gop, a, J.list?, Option.bind_eq_bind, Option.bind_some, Option.some.injEq, List.append_nil] at ho; subst ho
  exact ⟨_, rt_one (by rw [items_of]; rfl) (.inr ⟨rfl, rfl⟩), list_of hd hk hc b.reverse (.nil hd hk)⟩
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
  exact ⟨_, by simp only [Model.rt, ite_true], .arr ((b.drop _).take _)⟩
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
