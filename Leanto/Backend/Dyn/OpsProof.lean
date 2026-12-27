import Leanto.Backend.Dyn.Ops
import Leanto.Backend.Dyn.OpProof
import Leanto.Verification.Plain
/-!
# What Python, Ruby and Java write alike gives what the operations give

`common_does`, for a language whose words are as `Spelled` says.
-/
namespace Leanto.Backend.Dyn.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Check.Read hiding Lang
open Leanto.Backend.Tree Leanto.Backend.Dyn
attribute [local instance] Plain.plainLang

variable [JHost] [Dy] [Hold] {W : W} {R : String → Prop} {K : Calls} {M : Module} {r : Rec} {c : Cx} {ρ : JEnv} {σ : Dyn.Env} {t u : Ty} {e : JE} {w j k : J} {v a b : Val}
  {x y z : X} {f : String} {xs : List X} {vs us : List Val} {S : Words}

/-- To call `f` with these gives `v`. -/
structure Gets (M : Module) (R : String → Prop) (f : String) (vs : List Val) (v : Val) : Prop where
  run : ∀ {σ xs}, Clear R σ → EvalsL M σ xs vs → Evals M σ (.call (.id f) xs) v
/-- What is asked of a language's words. -/
structure Spelled (S : Words) (R : String → Prop) (M : Module) : Prop where
  natSub : ∀ a b : Nat, Gets M R S.natSub [.int a, .int b] (.int (a - b : Nat))
  natDiv : ∀ a b : Nat, Gets M R S.natDiv [.int a, .int b] (.int (a / b : Nat))
  natMod : ∀ a b : Nat, Gets M R S.natMod [.int a, .int b] (.int (a % b : Nat))
  intDiv : ∀ a b : Int, Gets M R S.intDiv [.int a, .int b] (.int (a / b))
  intMod : ∀ a b : Int, Gets M R S.intMod [.int a, .int b] (.int (a % b))
  intToNat : ∀ a : Int, Gets M R S.intToNat [.int a] (.int a.toNat)
  chars : ∀ s : String, Gets M R S.chars [.str s] (ofItems (s.toList.map fun c => Hold.chr c.toNat))
  string : ∀ cs : List Nat, (∀ a ∈ cs, Nat.isValidChar a) → Gets M R S.string [ofItems (cs.map Hold.chr)] (.str (String.ofList (cs.map Char.ofNat)))
  charOfNat : ∀ n : Nat, Gets M R S.charOfNat [.int n] (Hold.chr (Char.ofNat n).toNat)
  arrSet : ∀ (vs : List Val) (n : Nat) (v : Val), n < vs.length → Gets M R S.arrSet [.tup vs, .int n, v] (.tup (vs.set n v))
  array : ∀ vs : List Val, Gets M R S.array [ofItems vs] (.tup vs)
  list : ∀ vs : List Val, Gets M R S.list [.tup vs] (ofItems vs)
  reverse : ∀ vs : List Val, Gets M R S.reverse [ofItems vs] (ofItems vs.reverse)
  reverseOnto : ∀ (vs : List Val) (v : Val), Gets M R S.reverseOnto [ofItems vs, v] (ofItems vs.reverse v)
  null : ∀ {σ}, Clear R σ → Evals M σ S.null .nil
  empty : ∀ {σ}, Clear R σ → Evals M σ S.empty (.tup [])
  repr : ∀ {σ x} {n : Nat}, Clear R σ → Evals M σ x (.int n) → Evals M σ (S.repr x) (.str (Nat.repr n))
  size : ∀ {σ x vs}, Clear R σ → Evals M σ x (.tup vs) → Evals M σ (S.size x) (.int vs.length)
  push : ∀ {σ x y vs v}, Clear R σ → Evals M σ x (.tup vs) → Evals M σ y v → Evals M σ (S.push x y) (.tup (vs ++ [v]))
  append : ∀ {σ x y vs us}, Clear R σ → Evals M σ x (.tup vs) → Evals M σ y (.tup us) → Evals M σ (S.append x y) (.tup (vs ++ us))
  slice : ∀ {σ x y z vs} {n m : Nat}, Clear R σ → Evals M σ x (.tup vs) → Evals M σ y (.int n) → Evals M σ z (.int m) → Evals M σ (S.slice x y z) (.tup ((vs.drop n).take (m - n)))
  glue : ∀ a b : String, Dy.binop "+" (.str a) (.str b) = some (.str (a ++ b))

omit [Dy] [Hold] in
theorem pos_ev {e : JE} {j} (h : positive e = true) (hw : DEv K ρ e j) : ∃ i, j = .big i ∧ 0 < i := by
  unfold positive at h; split at h
  · rename_i i nat
    simp only [decide_eq_true_eq] at h
    cases hw; cases nat
    · exact ⟨i, rfl, h⟩
    · exact ⟨i, congrArg J.big (show ((i.toNat : Nat) : Int) = i by omega), h⟩
  · cases h
theorem fnOf_does (hr : Good W R K M r) (hs : State W R c ρ σ) {ts : List Ty} {es : List JE} {ws} (h : fnOf r c f ts es = some x) (hw : DEvs K ρ es ws) :
    ∃ vs, SameL W ts ws vs ∧ ∀ v, Gets M R f vs v → Evals M σ x v := by
  simp only [fnOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨xs, hx, rfl⟩ := h
  obtain ⟨vs, hv, sv, _⟩ := all_does hr hs hx hw
  exact ⟨vs, sv, fun v h => h.run hs.clear hv.list⟩
theorem common_does (L : Spelled S R M) (hr : Good W R K M r) (hs : State W R c ρ σ) {o : Op} {es : List JE} {ws} (ht : loose (.prim o es) = true ∨ ty c (.prim o es) = some t)
    (h : common S r c t o es = some x) (hw : DEvs K ρ es ws) (ho : Plain.plainOp o ws = some w) : ∃ v, Evals M σ x v ∧ Same W t w v := by
  rw [common.eq_def] at h
  split at h
  · -- natSub
    cases ty_is rfl ht rfl; obtain ⟨vs, sv, hx⟩ := fnOf_does hr hs h hw
    obtain ⟨_, _, _, _, rfl, rfl, sa, sb⟩ := args2 sv; obtain ⟨n, rfl, rfl⟩ := same_nat sa; obtain ⟨m, rfl, rfl⟩ := same_nat sb
    cases ho; exact ⟨_, hx _ (L.natSub n m), .nat⟩
  · -- natDiv
    cases ty_is rfl ht rfl; obtain ⟨vs, sv, hx⟩ := fnOf_does hr hs h hw
    obtain ⟨_, _, _, _, rfl, rfl, sa, sb⟩ := args2 sv; obtain ⟨n, rfl, rfl⟩ := same_nat sa; obtain ⟨m, rfl, rfl⟩ := same_nat sb
    cases ho; exact ⟨_, hx _ (L.natDiv n m), .nat⟩
  · -- natMod
    cases ty_is rfl ht rfl; obtain ⟨vs, sv, hx⟩ := fnOf_does hr hs h hw
    obtain ⟨_, _, _, _, rfl, rfl, sa, sb⟩ := args2 sv; obtain ⟨n, rfl, rfl⟩ := same_nat sa; obtain ⟨m, rfl, rfl⟩ := same_nat sb
    cases ho; exact ⟨_, hx _ (L.natMod n m), .nat⟩
  · -- intDiv
    cases ty_is rfl ht rfl; obtain ⟨vs, sv, hx⟩ := fnOf_does hr hs h hw
    obtain ⟨_, _, _, _, rfl, rfl, sa, sb⟩ := args2 sv; obtain ⟨n, rfl, rfl⟩ := same_int sa; obtain ⟨m, rfl, rfl⟩ := same_int sb
    cases ho; exact ⟨_, hx _ (L.intDiv n m), .int⟩
  · -- intMod
    cases ty_is rfl ht rfl; obtain ⟨vs, sv, hx⟩ := fnOf_does hr hs h hw
    obtain ⟨_, _, _, _, rfl, rfl, sa, sb⟩ := args2 sv; obtain ⟨n, rfl, rfl⟩ := same_int sa; obtain ⟨m, rfl, rfl⟩ := same_int sb
    cases ho; exact ⟨_, hx _ (L.intMod n m), .int⟩
  · -- strAppend
    cases ty_is rfl ht rfl; obtain ⟨_, _, _, _, rfl, sa, sb, hx⟩ := two_does hr hs ⟨by decide, by decide⟩ h hw
    obtain ⟨n, rfl, rfl⟩ := same_str sa; obtain ⟨m, rfl, rfl⟩ := same_str sb
    cases ho; exact ⟨_, hx _ (L.glue n m), .str⟩
  · -- intOfNat
    cases ty_is rfl ht rfl; obtain ⟨_, _, rfl, sa, ha⟩ := one_does hr hs h hw
    obtain ⟨n, rfl, rfl⟩ := same_nat sa; cases ho; exact ⟨_, ha, .int⟩
  · -- intToNat
    cases ty_is rfl ht rfl; obtain ⟨vs, sv, hx⟩ := fnOf_does hr hs h hw
    obtain ⟨_, _, rfl, rfl, sa⟩ := args1 sv; obtain ⟨n, rfl, rfl⟩ := same_int sa
    cases ho; exact ⟨_, hx _ (L.intToNat n), .nat⟩
  · -- strChars
    have ht := ty_is rfl ht rfl; subst ht
    split at h
    · rename_i hl
      obtain ⟨vs, sv, hx⟩ := fnOf_does hr hs h hw
      obtain ⟨_, _, rfl, rfl, sa⟩ := args1 sv; obtain ⟨a, rfl, rfl⟩ := same_str sa
      cases ho
      refine ⟨_, hx _ (L.chars a), ?_⟩
      have := ty_list hs.ok hs.w hl (alls_chars (W := W) (cs := a.toList.map Char.toNat) (by simp only [List.mem_map]; rintro _ ⟨c, _, rfl⟩; exact valid_char c)) (ty_nil hs.ok hs.w hl)
      simp only [List.map_map] at this
      exact this
    · cases h
  · -- strOfChars
    cases ty_is rfl ht rfl
    split at h
    · rename_i hl
      obtain ⟨vs, sv, hx⟩ := fnOf_does hr hs h hw
      obtain ⟨l, _, rfl, rfl, sa⟩ := args1 sv
      obtain ⟨js, vs, h1, rfl, s1⟩ := list_ty hs.ok hs.w hl sa
      obtain ⟨cs, rfl, rfl, hc⟩ := chars_alls s1
      have ho : (do let ns ← J.nums? (← l.list?); if ns.all fun n => decide n.isValidChar then some (J.str (String.ofList (ns.map Char.ofNat))) else none) = some w := ho
      rw [h1] at ho
      simp only [Option.bind_eq_bind, Option.bind_some, nums_of] at ho
      split at ho <;> cases ho
      exact ⟨_, hx _ (L.string cs hc), .str⟩
    · cases h
  · -- natRepr
    cases ty_is rfl ht rfl
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨y, h, rfl⟩ := h
    obtain ⟨_, _, rfl, sa, ha⟩ := one_does hr hs h hw
    obtain ⟨n, rfl, rfl⟩ := same_nat sa
    cases ho; exact ⟨_, L.repr hs.clear ha, .str⟩
  · -- charOfNat
    cases ty_is rfl ht rfl; obtain ⟨vs, sv, hx⟩ := fnOf_does hr hs h hw
    obtain ⟨_, _, rfl, rfl, sa⟩ := args1 sv; obtain ⟨n, rfl, rfl⟩ := same_nat sa
    cases ho; exact ⟨_, hx _ (L.charOfNat n), .chr (valid_char _)⟩
  · -- arrEmpty
    cases ty_is rfl ht rfl; cases h; cases hw; cases ho; exact ⟨_, L.empty hs.clear, .arr .nil⟩
  · -- arrSize
    cases ty_is rfl ht rfl
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨p, hp, h⟩ := h
    split at h <;> cases h
    rename_i ha
    obtain ⟨_, _, _, rfl, sa, he⟩ := on_one hr hs hp hw
    obtain ⟨u, ha⟩ := Option.isSome_iff_exists.1 ha
    rw [arr_of ha] at sa
    obtain ⟨js, vs, rfl, rfl, sv⟩ := same_arr sa
    cases ho; exact ⟨_, L.size hs.clear he, by rw [sv.length]; exact .nat⟩
  · -- arrSet
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, ha, h⟩ := h
    cases arr_of ha
    obtain ⟨vs, sv, hx⟩ := fnOf_does hr hs h hw
    obtain ⟨_, _, _, _, _, _, rfl, rfl, sa, sb, sc⟩ := args3 sv
    obtain ⟨js, vs, rfl, rfl, s1⟩ := same_arr sa
    obtain ⟨n, rfl, rfl⟩ := same_nat sb
    have ho : (if n < js.length then some (J.arr (js.set n _)) else none) = some w := ho
    split at ho <;> cases ho
    rename_i hn
    have hn' : n < vs.length := by rw [← s1.length]; exact hn
    exact ⟨_, hx _ (L.arrSet vs n _ hn'), .arr (by have := Alls.set sc n s1; simpa [Backend.Tree.Alls] using this)⟩
  · -- arrPush
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨u, ha, y, hy, z, hz, rfl⟩ := h
    cases arr_of ha
    cases hw with | cons h1 h2 => cases h2 with | cons h2 h3 =>
    cases h3
    obtain ⟨_, e1, sa⟩ := hr hs hy h1
    obtain ⟨_, e2, sb⟩ := hr hs hz h2
    obtain ⟨js, vs, rfl, rfl, s1⟩ := same_arr sa
    cases ho; exact ⟨_, L.push hs.clear e1 e2, .arr (s1.append (.cons sb .nil))⟩
  · -- arrAppend
    split at h
    · rename_i ha; obtain ⟨u, ha⟩ := Option.isSome_iff_exists.1 ha
      cases arr_of ha
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨y, hy, z, hz, rfl⟩ := h
      cases hw with | cons h1 h2 => cases h2 with | cons h2 h3 =>
      cases h3
      obtain ⟨_, e1, sa⟩ := hr hs hy h1
      obtain ⟨_, e2, sb⟩ := hr hs hz h2
      obtain ⟨js, vs, rfl, rfl, s1⟩ := same_arr sa
      obtain ⟨js', vs', rfl, rfl, s2⟩ := same_arr sb
      cases ho; exact ⟨_, L.append hs.clear e1 e2, .arr (s1.append s2)⟩
    · cases h
  · -- arrSlice
    split at h
    · rename_i ha; obtain ⟨u, ha⟩ := Option.isSome_iff_exists.1 ha
      cases arr_of ha
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := h
      cases hw with | cons h1 h2 => cases h2 with | cons h2 h3 => cases h3 with | cons h3 h4 =>
      cases h4
      obtain ⟨_, e1, sa⟩ := hr hs hx h1
      obtain ⟨_, e2, sb⟩ := hr hs hy h2
      obtain ⟨_, e3, sc⟩ := hr hs hz h3
      obtain ⟨js, vs, rfl, rfl, s1⟩ := same_arr sa
      obtain ⟨n, rfl, rfl⟩ := same_nat sb
      obtain ⟨m, rfl, rfl⟩ := same_nat sc
      cases ho
      exact ⟨_, L.slice hs.clear e1 e2 e3, .arr ((s1.drop n).take (m - n))⟩
    · cases h
  · -- listRevAppend
    split at h
    · cases h
    · rename_i hl
      obtain ⟨u, hl⟩ := Option.isSome_iff_exists.1 (by cases hx : elemOf c t with | none => simp [hx] at hl | some _ => rfl : (elemOf c t).isSome = true)
      cases hw with | cons h1 h2 => cases h2 with | cons h2 h3 =>
      cases h3
      rename_i l k
      have ho : (do some (jlist ((← l.list?).reverse ++ (← k.list?)))) = some w := ho
      split at h
      · cases h2; rw [ite_eq_left rfl] at h
        obtain ⟨vs, sv, hx⟩ := fnOf_does hr hs h (.cons h1 .nil)
        obtain ⟨_, _, e, rfl, sa⟩ := args1 sv; cases e
        obtain ⟨js, vs, e1, rfl, s0⟩ := list_ty hs.ok hs.w hl sa
        rw [e1] at ho; cases ho
        refine ⟨_, hx _ (L.reverse vs), ?_⟩
        rw [List.append_nil]; exact ty_list hs.ok hs.w hl s0.reverse (ty_nil hs.ok hs.w hl)
      · rw [ite_eq_right (by decide)] at h
        obtain ⟨vs, sv, hx⟩ := fnOf_does hr hs h (.cons h1 (.cons h2 .nil))
        obtain ⟨_, _, _, _, e, rfl, sa, sb⟩ := args2 sv; cases e
        obtain ⟨js, vs, e1, rfl, s1⟩ := list_ty hs.ok hs.w hl sa
        obtain ⟨js', vs', e2, rfl, s2⟩ := list_ty hs.ok hs.w hl sb
        rw [e1, e2] at ho; cases ho
        refine ⟨_, hx _ (L.reverseOnto vs _), ?_⟩
        rw [jlist, List.foldr_append]
        exact ty_list hs.ok hs.w hl s1.reverse (ty_list hs.ok hs.w hl s2 (ty_nil hs.ok hs.w hl))
  · -- arrOfList of `null`
    split at h
    · rename_i ha; obtain ⟨u, ha⟩ := Option.isSome_iff_exists.1 ha
      cases arr_of ha; cases h
      cases hw with | cons h1 h2 =>
      cases h2; cases h1; cases ho
      exact ⟨_, (L.array []).run hs.clear (evl_cons (L.null hs.clear) (not_dots (L.null hs.clear)) evl_nil), .arr .nil⟩
    · cases h
  · -- arrOfList
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, h⟩ := h
    cases arr_of hu
    split at h <;> try cases h
    rename_i ha
    obtain ⟨vs, sv, hx⟩ := fnOf_does hr hs h hw
    obtain ⟨l, _, rfl, rfl, sa⟩ := args1 sv
    obtain ⟨js, vs, e1, rfl, s0⟩ := list_ty hs.ok hs.w ha sa
    have ho : l.list?.map J.arr = some w := ho
    rw [e1] at ho; cases ho
    exact ⟨_, hx _ (L.array vs), .arr s0⟩
  · -- arrToList
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, ha, h⟩ := h
    obtain ⟨vs, sv, hx⟩ := fnOf_does hr hs h hw
    obtain ⟨_, _, rfl, rfl, sa⟩ := args1 sv
    obtain ⟨js, vs, rfl, rfl, s1⟩ := same_arr sa
    cases ho; exact ⟨_, hx _ (L.list vs), ty_list hs.ok hs.w ha s1 (ty_nil hs.ok hs.w ha)⟩
  · cases h
end Leanto.Backend.Dyn.Tree
