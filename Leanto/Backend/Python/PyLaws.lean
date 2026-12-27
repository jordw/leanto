import Leanto.Backend.Dyn.WholeProof
import Leanto.Backend.Python.PyModel
import Leanto.Backend.Python.PyFile
import Leanto.Backend.Python.PartsProof
/-!
# Python's way of writing is what Dyn/ExprProof.lean asks

`laws`: what PyTree.lean writes gives, in the model, what the proved tree gives.
-/
namespace Leanto.Backend.Python.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Check.Read hiding Lang
open Leanto.Backend.Tree Leanto.Backend.Dyn Leanto.Backend.Dyn.Tree Leanto.Backend.Python.Model
open Correctness.Runtime.Python
attribute [local instance] pyLang pyDy pyHold

/-- What is asked of the files' names: `R`, those that aren't variables. -/
structure Env0 (W : W) (R : String → Prop) (M : Module) : Prop where
  types : W.okTypes = true
  builtin : ∀ f, f ∈ builtins → R f ∧ M.fns.find? (·.name == f) = none
  noClass : ∀ f, f ∈ builtins → M.cls f = none
  /-- no class has the name of one of Python's that is asked for -/
  named : ∀ f, (M.cls f).isSome = true → ["int", "bool", "str", "tuple"].contains f = false
  there : ∀ {t f fs}, Class W t f fs → (M.cls f).isSome = true
  /-- no class of a union is a kind of another -/
  kinds : ∀ {t d k}, W.data t = some d → d.shape = .union → k ∈ d.ctors.map (·.1) → ∀ c, M.cls (W.ctor d k) = some c → c.kinds = []
/-- And of the files. -/
structure Env' (W : W) (R : String → Prop) (M : Module) : Prop extends Env0 W R M where
  /-- the classes: what they check of the values of the fields is so -/
  classes : ∀ {t f fs js vs}, Class W t f fs → SameL W (fs.map (·.2)) js vs → R f ∧ M.fns.find? (·.name == f) = none ∧ (M.cls f).isSome = true ∧
    Gives (make · M f vs) (.data f ((fs.map (W.field ·.1)).zip vs))

variable [JHost] {W : W} {R : String → Prop} {K : Calls} {M : Module} {r : Rec} {c : Cx} {ρ : JEnv} {σ : Dyn.Env} {t u : Ty} {d : Data} {e : JE} {w j k : J} {v a b : Val} {x y : X} {f : String} {xs : List X} {vs : List Val}

omit [JHost] in
/-- An object of a union is of its own class alone. -/
theorem is_ctor (hE : Env0 W R M) (hd : W.data t = some d) (hsh : d.shape = .union) {k k' fs} (hk0 : k ∈ d.ctors.map (·.1)) (hk : k' ∈ d.ctors.map (·.1)) :
    isOf M (.data (W.ctor d k) fs) (W.ctor d k') = decide (k = k') := by
  have e := ctor_names (W.fine hE.types hd) hk0 hk
  simp only [isOf]
  cases hcl : M.cls (W.ctor d k) with
  | none => simp only [Option.map_none, Option.getD_none]; show (_ || (W.ctor d k == W.ctor d k' && _)) = _; rw [show ∀ a b : Bool, (a || (a && b)) = a by decide, e]
  | some c => simp only [Option.map_some, Option.getD_some, hE.kinds hd hsh hk0 c hcl]; rw [e]; simp

/-! ## Functions of the runtime -/

section
omit [JHost]
theorem fn_ev (hE : Env' W R M) (hc : Clear R σ) (hf : f ∈ builtins) (h : EvalsL M σ xs vs) (hv : Model.fn f vs = some v) : Evals M σ (.call (.id f) xs) v :=
  ev_fn (withFn_none h) h (hc _ (hE.builtin f hf).1) (hE.builtin f hf).2 (hE.noClass f hf) hv
end

omit [JHost] in
/-- `None`, `True` and `False` -/
theorem word_ev (hE : Env' W R M) (hc : Clear R σ) (hf : f ∈ builtins) (hv : Model.global f = some v) : Evals M σ (.id f) v :=
  ev_name (hc _ (hE.builtin f hf).1) hv
omit [JHost] in
theorem none_ev (hE : Env' W R M) (hc : Clear R σ) : Evals M σ (.id "None") .nil := word_ev hE hc (by decide) rfl

/-! ## Operators -/

section
omit [JHost]
theorem b_and {a b : Int} : Model.binop "&" (.int a) (.int b) = if isMask b then some (.int (HostPyBitAnd a b)) else none := rfl
theorem b_xor {a b : Int} : Model.binop "^" (.int a) (.int b) = if 0 ≤ a ∧ 0 ≤ b then some (.int (a.toNat ^^^ b.toNat : Nat)) else none := rfl
theorem b_shr {a b : Int} : Model.binop ">>" (.int a) (.int b) = if 0 ≤ a ∧ 0 ≤ b then some (.int (a.toNat >>> b.toNat : Nat)) else none := rfl
theorem b_div {a b : Int} (h : b ≠ 0) : Model.binop "//" (.int a) (.int b) = some (.int (HostPyFloorDiv a b)) := ite_eq_right h
theorem b_mod {a b : Int} (h : b ≠ 0) : Model.binop "%" (.int a) (.int b) = some (.int (HostPyFloorMod a b)) := ite_eq_right h
theorem p_index (vs : List Val) (n : Nat) : Model.index (.tup vs) (.int n) = vs[n]? := ite_eq_left (by omega)
theorem p_slice (n m : Nat) : Model.slice (.tup vs) (.int n) (.int m) = some (.tup ((vs.drop n).take (m - n))) := ite_eq_left ⟨by omega, by omega⟩
theorem mask_ok (w : Nat) : isMask ((2 ^ w - 1 : Nat) : Int) = true := by
  have h : 0 < 2 ^ w := Nat.two_pow_pos w
  simp only [isMask, decide_eq_true_eq]
  rw [show (((2 ^ w - 1 : Nat) : Int) + 1).toNat = 2 ^ w by omega, Nat.log2_two_pow]
  have : ((2 ^ w : Nat) : Int) = 2 ^ w := by simp
  omega
theorem mask_and (w : Nat) (i : Int) : HostPyBitAnd i ((2 ^ w - 1 : Nat) : Int) = i % 2 ^ w := by
  have h : 0 < 2 ^ w := Nat.two_pow_pos w
  have : ((2 ^ w : Nat) : Int) = 2 ^ w := by simp
  unfold HostPyBitAnd; rw [show ((2 ^ w - 1 : Nat) : Int) + 1 = 2 ^ w by omega]
theorem int_ev {n : Nat} : Evals M σ (.int n) (.int n) := ev_int rfl
theorem ev_op {o : String} (ho : o ≠ "&&" ∧ o ≠ "||") (ha : Evals M σ x a) (hb : Evals M σ y b) (h : Model.binop o a b = some v) : Evals M σ (.bin o x y) v := ev_bin ho ha hb h
end
/-! ## Lists and characters -/

section
omit [JHost]
theorem items_of : ∀ vs : List Val, Model.items (Dyn.Tree.ofItems vs) = some vs
  | [] => rfl
  | v :: vs => by show Model.items (.tup [v, Dyn.Tree.ofItems vs]) = _; rw [Model.items, items_of vs]; rfl
theorem chars_of : ∀ {cs : List Nat}, (∀ a ∈ cs, Nat.isValidChar a) → chars? (cs.map Hold.chr) = some cs
  | [], _ => rfl
  | c :: cs, h => by
    show chars? (.int c :: cs.map Hold.chr) = _
    rw [chars?, ite_eq_left ⟨by omega, by simpa using h c (.head _)⟩, chars_of fun a ha => h a (.tail _ ha)]; rfl
end

/-! ## The operations -/

omit [JHost] in
theorem gets (hE : Env' W R M) (hf : f ∈ builtins) (h : Model.fn f vs = some v) : Gets M R f vs v := ⟨fun hc hx => fn_ev hE hc hf hx h⟩
omit [JHost] in
theorem spelled (hE : Env' W R M) : Spelled words R M where
  natSub a b := gets hE (by decide) (congrArg (fun i => some (Val.int i)) (rt_nat_sub_eq a b))
  natDiv a b := gets hE (by decide) (congrArg (fun i => some (Val.int i)) (rt_nat_div_eq a b))
  natMod a b := gets hE (by decide) (congrArg (fun i => some (Val.int i)) (rt_nat_mod_eq a b))
  intDiv a b := gets hE (by decide) (congrArg (fun i => some (Val.int i)) (rt_int_div_eq a b))
  intMod a b := gets hE (by decide) (congrArg (fun i => some (Val.int i)) (rt_int_mod_eq a b))
  intToNat a := gets hE (by decide) (congrArg (fun i => some (Val.int i)) (show (if a > 0 then a else 0) = _ by split <;> omega))
  chars _ := gets hE (by decide) rfl
  string cs hc := gets hE (by decide) (by show ((Model.items _).bind fun vs => (chars? vs).map _) = _; rw [items_of, Option.bind_some, chars_of hc]; rfl)
  charOfNat n := gets hE (by decide) ((ite_eq_left (by omega)).trans (congrArg (fun n : Nat => some (Val.int n)) (rt_char_of_nat_eq n)))
  arrSet vs n v h := gets hE (by decide) (ite_eq_left ⟨by omega, by simpa using h⟩)
  array vs := gets hE (by decide) (by show (Model.items _).map _ = _; rw [items_of]; rfl)
  list _ := gets hE (by decide) rfl
  reverse vs := gets hE (by decide) (by show (Model.items _).map _ = _; rw [items_of]; rfl)
  reverseOnto vs v := gets hE (by decide) (by show (Model.items _).map _ = _; rw [items_of]; rfl)
  null hc := none_ev hE hc
  empty _ := ev_tup evl_nil
  repr hc hx := fn_ev hE hc (by decide) (evl_cons hx (not_dots hx) evl_nil) (ite_eq_left (by omega))
  size hc hx := fn_ev hE hc (by decide) (evl_cons hx (not_dots hx) evl_nil) rfl
  push hc hx hy := fn_ev hE hc (by decide) (evl_cons hx (not_dots hx) (evl_cons hy (not_dots hy) evl_nil)) rfl
  append _ hx hy := ev_op ⟨by decide, by decide⟩ hx hy rfl
  slice _ hx hy hz := ev_slice hx hy hz (p_slice _ _)
  glue _ _ := rfl
omit [JHost] in
theorem ints : Ints "//" where
  chr _ := rfl
  u _ _ := rfl
  int _ := rfl
  ints h := by unfold arith at h; split at h <;> cases h <;> rfl
  divides := ⟨by decide, by decide⟩
  div a b h := (b_div (by omega)).trans (by rw [HostPyFloorDiv, Int.fdiv_eq_ediv_of_nonneg _ (by omega)])
  mod a b h := (b_mod (by omega)).trans (by rw [HostPyFloorMod, Int.fmod_eq_emod_of_nonneg _ (by omega)])
  mask w a := b_and.trans (by rw [ite_eq_left (mask_ok w), mask_and])
  xor _ _ := b_xor.trans (ite_eq_left ⟨by omega, by omega⟩)
  shr _ _ := b_shr.trans (ite_eq_left ⟨by omega, by omega⟩)
  strEq _ _ := rfl
  strNe _ _ := rfl
  strLt _ _ := congrArg (fun b => some (Val.bool b)) (by rw [Go.runeLt_eq]; exact decide_eq_decide.2 String.toList_lt_toList_iff)
  index := p_index

/-! ## What the host gives -/

/-- What isn't a variable: the functions and the values of Python and of rt.py. -/
def Free (σ : Dyn.Env) : Prop := ∀ f ∈ builtins, σ.lookup f = none
omit [JHost] in
theorem free_v (h : Free σ) : Free (("v", v) :: σ) := fun f hf => by
  rw [look_cons_ne (by rintro rfl; revert hf; decide)]; exact h f hf
omit [JHost] in
theorem fn_free (hE : Env0 W R M) (hc : Free σ) (hf : f ∈ builtins) (h : EvalsL M σ xs vs) (hv : Model.fn f vs = some v) : Evals M σ (.call (.id f) xs) v :=
  ev_fn (withFn_none h) h (hc f hf) (hE.builtin f hf).2 (hE.noClass f hf) hv
omit [JHost] in
theorem isn_ok {ts : List String} (hx : Evals M σ x v) (h : ts.any (isOf M v) = true) : Evals M σ (.un "!" (.isA x ts none)) (.bool false) :=
  ev_un (ev_is hx) (by rw [h]; rfl)
omit [JHost] in
theorem or_no (ha : Evals M σ x (.bool false)) (hb : Evals M σ y (.bool false)) : Evals M σ (.bin "||" x y) (.bool false) := ev_or ha (fun _ => hb) (by simp)
omit [JHost] in
theorem one_ok (hE : Env0 W R M) (hc : Free σ) {q : X} (h : badOne x t = some q) (hx : Evals M σ x v) (hv : Same W t w v) : Evals M σ q (.bool false) := by
  unfold badOne at h; split at h <;> cases h
  · obtain ⟨n, rfl, rfl⟩ := same_nat hv
    exact or_no (isn_ok hx rfl) (ev_op ⟨by decide, by decide⟩ hx int_ev (by show some (Val.bool _) = _; simp))
  · obtain ⟨n, rfl, rfl⟩ := same_int hv; exact isn_ok hx rfl
  · obtain ⟨n, rfl, rfl⟩ := same_str hv; exact fn_free hE hc (by decide) (evl_cons hx (not_dots hx) evl_nil) rfl
  · obtain ⟨n, hn, rfl, rfl⟩ := same_chr hv
    exact fn_free hE hc (by decide) (evl_cons hx (not_dots hx) evl_nil) (by exact congrArg (fun b => some (Val.bool !b)) (decide_eq_true ⟨Int.natCast_nonneg n, hn⟩))
  · rename_i k
    obtain ⟨n, hn, rfl, rfl⟩ := same_u hv
    have e : ((2 ^ k : Nat) : Int) = 2 ^ k := by simp
    refine or_no (isn_ok hx rfl) (ev_un (v := .bool true) (ev_and (t := true) (ev_op ⟨by decide, by decide⟩ int_ev hx (by show some (Val.bool _) = _; simp)) (fun _ => ev_op ⟨by decide, by decide⟩ hx (ev_int rfl) ?_) (by simp)) rfl)
    exact congrArg (fun b => some (Val.bool b)) (decide_eq_true (by omega))
  · obtain ⟨b, _, rfl⟩ := same_bool hE.types hv; exact isn_ok hx rfl
omit [JHost] in
theorem bad_ok (hE : Env' W R M) (hc : Clear R σ) {q : X} {what} (h : badHost t = some (q, what)) (hv : Same W t w v) : Evals M (("v", v) :: σ) q (.bool false) := by
  obtain ⟨q, h', e⟩ := Option.map_eq_some_iff.1 h
  cases e
  exact one_ok hE.toEnv0 (free_v fun f hf => hc f (hE.builtin f hf).1) h' (ev_var look_cons_eq (same_held hv)) hv
omit [JHost] in
theorem host_does (hE : Env' W R M) (hc : Clear R σ) {y k} (hy : σ.lookup y = some (.fn k)) (hx : EvalsL M σ xs vs) (h : M.host k vs = some v) (hv : Same W t w v) :
    Evals M σ (wr.host t (.id y) xs) v := by
  have h1 : Evals M σ (.call (.id y) xs) v := ev_call (withFn_none hx) hx (once h fun n => by unfold callId; rw [hy])
  show Evals M σ (match badHost t with | some (q, what) => _ | none => _) v
  split
  · rename_i q what hq
    exact ev_with h1 (us := [v]) rfl (maps_all (f := fun _ => .bool false) fun u hu => by cases hu with | head => exact bad_ok hE hc hq hv | tail _ h => cases h) rfl
  · exact h1

/-! ## All of it -/

omit [JHost] in
theorem num_int {n} (h : Same W t (.num n) v) : v = .int n := by rcases same_num h rfl with rfl | ⟨_, rfl⟩ <;> rfl
omit [JHost] in
/-- Two of one type are held as strings, which are one where they are. -/
theorem strs_are (hW : W.okTypes = true) {a b : String} {v u} (h : Same W t (.str a) v) (h' : Same W t (.str b) u) : ∃ x y : String, v = .str x ∧ u = .str y ∧ (x = y ↔ a = b) := by
  rcases same_strs hW h h' with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl, i⟩
  · exact ⟨_, _, rfl, rfl, .rfl⟩
  · exact ⟨_, _, rfl, rfl, i, congrArg _⟩
omit [JHost] in
theorem same_ev {n s : String} {no} (hx : Evals M σ x (.str n)) (hy : Evals M σ y (.str s)) : Evals M σ (.bin (if no then "!=" else "==") x y) (.bool (decide (n = s) ^^ no)) := by
  cases no
  · exact ev_op ⟨by decide, by decide⟩ hx hy (by simp; rfl)
  · exact ev_op ⟨by decide, by decide⟩ hx hy (by simp; rfl)
omit [JHost] in
theorem made_ok (hE : Env' W R M) (hc : Clear R σ) {fs js} (h : Class W t f fs) (hx : EvalsL M σ xs vs) (hv : SameL W (fs.map (·.2)) js vs) :
    Evals M σ (.call (.id f) xs) (.data f ((fs.map (W.field ·.1)).zip vs)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hE.classes h hv
  exact ev_call (withFn_none hx) hx (gives_eq h4 fun n => by unfold callId; rw [hc _ h1]; dsimp only; rw [h2, h3]; rfl)
omit [JHost] in
theorem part_field (h : c.w = W) (hk : d.kind ≠ .list) : part c d x f = .mem x (W.field f) := by subst h; exact ite_eq_right hk
theorem laws (hE : Env' W R M) (hC : CallOk W R K M) (hH : HostOk W M) : Laws wr W R K M where
  nat _ := rfl
  int _ := rfl
  yes hc := word_ev hE hc (by decide) rfl
  no hc := word_ev hE hc (by decide) rfl
  null hc := none_ev hE hc
  big _ := by
    show Evals M _ (int _) _; unfold int; split
    · exact ev_un (v := .int _) (ev_int rfl) (by show some (Val.int _) = _; congr 2; omega)
    · rename_i i h; exact ev_int (by show some (Val.int _) = _; congr 2; omega)
  chr _ _ := ev_int rfl
  u _ _ _ := ev_int rfl
  enum _ _ _ _ := ev_str
  cell _ _ _ _ _ hx _ hy _ := ev_tup (evl_cons hx (not_dots hx) (evl_cons hy (not_dots hy) evl_nil))
  made hc h hx hv := made_ok hE hc h hx hv
  pair _ _ _ hx := ev_tup hx
  nth _ _ hx hi := ev_index hx int_ev ((p_index _ _).trans hi)
  head _ _ hk hx := ev_eq (ite_eq_left hk) (ev_index hx (ev_int rfl) rfl)
  tail _ _ hk hx := ev_eq (ite_eq_left hk) (ev_index hx (ev_int rfl) rfl)
  part _ h _ hk _ _ hx hl _ := ev_eq (part_field h hk) (ev_field hx hl)
  copy {σ c t d k ts x o v fs us xs ws vs} hc h hd hsh hct hx hv hn hus hxs hvs := by
    obtain ⟨k', ts', js, vs0, e, s0, e1, rfl⟩ := same_struct hE.types hv hd hsh
    rw [hct] at e; cases e; cases e1
    have F := W.fine hE.types hd
    have hk : d.kind ≠ .list := fun e => by have := (F.list e).1; rw [hsh] at this; cases this
    obtain ⟨js', vs', a, b, e⟩ := copied (g := W.field) (ps := part c d x) s0 (F.names k ts (by simp [hct])).2.1 (fun f u hm => news_ok hus hxs hvs (lookup_of_mem (F.names k ts (by simp [hct])).1 hm))
      (fun f u v hm hl => by rw [part_field h hk]; exact ev_field hx hl)
    exact ⟨_, made_ok hE hc (.struct hd hsh hct) a.list b, e ▸ .struct hd hsh hct b⟩
  cmp {σ o no t u x y z m n a b} _ h hx sa hy sb := by
    cases h; cases num_int sa; cases num_int sb
    refine ev_op (by cases o <;> cases no <;> exact ⟨by decide, by decide⟩) hx hy ?_
    have e1 : decide (n < m) = !decide (m ≤ n) := by rw [← decide_not]; exact decide_eq_decide.2 (by omega)
    have e2 : decide (n ≤ m) = !decide (m < n) := by rw [← decide_not]; exact decide_eq_decide.2 (by omega)
    cases o <;> cases no <;> refine congrArg (fun b => some (Val.bool b)) ?_ <;>
      simp only [Cmp.run, e1, e2, Bool.xor_false, Bool.xor_true, Int.ofNat_lt, Int.ofNat_le, Int.ofNat_inj]
  same _ _ hx sa hy sb := by obtain ⟨_, _, rfl, rfl, e⟩ := strs_are hE.types sa sb; rw [← decide_eq_decide.2 e]; exact same_ev hx hy
  not _ := rfl
  is hd hsh hl hk := is_ctor hE.toEnv0 hd hsh (mem_lookup hl) hk
  call h1 h2 h3 h4 := hC _ _ _ _ _ _ _ h1 h2 h3 h4
  host hc hy hx h hv := host_does hE hc hy hx h hv
  hosts := hH
  op hr hs ht h hw ho := whole_does (spelled hE) ints hr hs ht h hw ho
  unlike hr hs h hw ho := unlike_does ints hr hs h hw ho

/-! ## A chain of tests -/

omit [JHost] in
theorem strs_ok : ∀ ns : List String, strs? (ns.map Val.str) = some ns
  | [] => rfl
  | n :: ns => by rw [List.map_cons, strs?, strs_ok ns]; rfl
theorem names_does (L : Laws wr W R K M) (hs : State W R c ρ σ) {s v} (sv : Same W t (.str s) v) : ∀ {ns : List String} {ys}, ns.mapM (exStr wr c t) = some ys →
    ∃ vs, Each M σ ys vs ∧ ∃ x xs, v = .str x ∧ strs? vs = some xs ∧ xs.contains x = ns.contains s
  | [], _, h => by cases h; obtain ⟨x, _, e, _⟩ := strs_are hs.ok sv sv; exact ⟨_, .nil, x, [], e, rfl, rfl⟩
  | n :: ns, ys, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ys', h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    obtain ⟨v, a, b⟩ := str_does L hs h1
    obtain ⟨vs, i1, x, xs, rfl, i2, i3⟩ := names_does L hs sv h2
    obtain ⟨_, y, e, rfl, i4⟩ := strs_are hs.ok sv b
    cases e
    exact ⟨_, .cons a i1, x, y :: xs, rfl, by rw [strs?, i2]; rfl, by rw [List.contains_cons, List.contains_cons, i3, Bool.beq_eq_decide_eq, Bool.beq_eq_decide_eq, decide_eq_decide.2 i4]⟩
theorem among_does (hE : Env' W R M) (L : Laws wr W R K M) (hr : Good W R K M r) (hs : State W R c ρ σ) {ns s} (h : among r c wr e ns = some x) (hw : DEv K ρ e (.str s)) :
    Evals M σ x (.bool (ns.contains s)) := by
  unfold among at h; split at h
  · obtain ⟨v, a, b⟩ := hr hs h (.eqs (s := _) hw)
    obtain ⟨b', e1, rfl⟩ := same_bool hE.types b
    cases e1; rw [contains_one]; exact a
  · rename_i e _
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨p, hp, d, hd, h⟩ := h
    split at h <;> cases h
    rename_i hu
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hu
    rw [hs.data] at hd
    cases hw with | mem hw ho =>
    obtain ⟨_, v, hv, sv⟩ := on_does hr hs hp hw
    obtain ⟨k, fs, _, _, hl, _, e, rfl, _⟩ := same_union hs.ok sv hd hu.1
    cases e; simp [List.lookup] at ho; subst ho
    have := ev_is (ts := ns.map (Cx.ctor c d)) hv
    have e : ∀ vs, (ns.map (Cx.ctor c d)).any (isOf M (.data (W.ctor d k) vs)) = ns.contains k := fun vs => by
      rw [show Cx.ctor c d = W.ctor d by rw [← hs.w]; rfl]
      exact any_is fun n hn => by
        obtain ⟨_, hn⟩ := Option.isSome_iff_exists.1 (hu.2 n hn)
        exact L.is hd hu.1 hl (mem_lookup hn)
    rw [e] at this; exact this
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨p, hp, ys, hy, rfl⟩ := h
    obtain ⟨_, v, hv, sv⟩ := on_does hr hs hp hw
    obtain ⟨vs, i1, x, xs, rfl, i2, i3⟩ := names_does L hs sv hy
    refine fn_ev hE hs.clear (by decide) (evl_cons hv (not_dots hv) i1.list) ?_
    show (strs? _).map _ = _
    rw [i2, ← i3]; rfl
theorem switch_ok (hE : Env' W R M) (L : Laws wr W R K M) : SwitchOk how.switch W R K M := by
  intro r c k as d ss ρ σ s x hr h hs hk hx
  change chain r c wr k as d = some ss at h
  induction as generalizing ss with
  | nil => cases h; exact hx
  | cons a as ih =>
    obtain ⟨ns, b⟩ := a
    simp only [chain, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨q, hq, ss', h, rfl⟩ := h
    have hv := among_does hE L hr hs hq hk
    rw [chosen] at hx
    refine ss_one (st_if hv (no_named hv) ?_)
    split at hx <;> rename_i hc
    · rw [ite_eq_left hc]; exact hx
    · rw [ite_eq_right hc]; exact ih hx h
theorem how_ok (hE : Env' W R M) (L : Laws wr W R K M) : HowOk how W R K M := { before := Parts.parted_ok, switch := switch_ok hE L }
end Leanto.Backend.Python.Tree
