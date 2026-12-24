import Leanto.Backend.Dyn.State
/-!
# Every expression means what the proved tree means

`ex_does`, for a language whose ways of writing are as `Laws` says.
-/
namespace Leanto.Backend.Dyn.Tree
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
open Check.Read hiding Lang
open Leanto.Backend.Tree Leanto.Backend.Dyn

/-- The classes of a type, and the fields of each. -/
inductive Class (W : W) (t : Ty) : String → List (String × Ty) → Prop where
  | struct {d k fs} : W.data t = some d → d.shape = .struct → d.ctors = [(k, fs)] → Class W t d.base fs
  | boxed {d n k fs} : W.data t = some d → boxed d → d.ctors = [n, (k, fs)] → Class W t d.base fs
  | union {d k fs} : W.data t = some d → d.shape = .union → d.ctors.lookup k = some fs → Class W t (W.ctor d k) fs

variable [Verification.Lang] [JHost] [Hold] [Dy]

/-- The variables have no name that means something else. -/
def Clear (R : String → Prop) (σ : Env) : Prop := ∀ y, R y → σ.lookup y = none
/-- An expression's tree means what it means. -/
def Good (W : W) (R : String → Prop) (K : Calls) (M : Module) (r : Rec) : Prop :=
  ∀ {c t e x ρ σ w}, State W R c ρ σ → r c t e = some x → DEv K ρ e w → ∃ v, Evals M σ x v ∧ Same W t w v
/-- Each of the expressions gives its value. -/
inductive Each (M : Module) (σ : Env) : List X → List Val → Prop where
  | nil : Each M σ [] []
  | cons {x v xs vs} : Evals M σ x v → Each M σ xs vs → Each M σ (x :: xs) (v :: vs)
/-- What the host's functions give. -/
def HostOk (W : W) (M : Module) : Prop :=
  ∀ k τ ws w vs, JHost.host k τ ws = some w → SameL W τ.uncurry.1 ws vs → ∃ v, M.host k vs = some v ∧ Same W τ.uncurry.2 w v
/-- What is asked of the way in which a language writes what `Wr` says. -/
structure Laws (wr : Wr) (W : W) (R : String → Prop) (K : Calls) (M : Module) : Prop where
  nat : ∀ n, Verification.Lang.nat n = .big n
  int : ∀ i, Verification.Lang.int i = .big i
  yes : ∀ {σ}, Clear R σ → Evals M σ wr.yes (.bool true)
  no : ∀ {σ}, Clear R σ → Evals M σ wr.no (.bool false)
  null : ∀ {σ}, Clear R σ → Evals M σ wr.null .nil
  big : ∀ {σ t i}, Clear R σ → Evals M σ (wr.big t i) (.int i)
  chr : ∀ {σ n}, Clear R σ → n.isValidChar → Evals M σ (wr.num .char n) (Hold.chr n)
  u : ∀ {σ w n}, Clear R σ → ToJS.width w = true → n < 2 ^ w → Evals M σ (wr.num (.u w) n) (Hold.u w n)
  enum : ∀ {σ t d s}, Clear R σ → W.data t = some d → d.shape = .enum → s ∈ d.ctors.map (·.1) → Evals M σ (wr.enum d (W.word s)) (Hold.enum d.base (W.word s))
  cell : ∀ {σ} {c : Cx} {t d x y a b n k u j l}, Clear R σ → c.w = W → W.data t = some d → d.kind = .list → d.ctors = [n, (k, [("head", u), ("tail", t)])] →
    Evals M σ x a → Same W u j a → Evals M σ y b → Same W t l b → Evals M σ (wr.cell c d x y) (Hold.cons a b)
  made : ∀ {σ t f fs xs js vs}, Clear R σ → Class W t f fs → EvalsL M σ xs vs → SameL W (fs.map (·.2)) js vs → Evals M σ (wr.made f xs) (.data f ((fs.map (W.field ·.1)).zip vs))
  pair : ∀ {σ xs vs}, Clear R σ → vs.length = 2 → (∀ v ∈ vs, held v = some v) → EvalsL M σ xs vs → Evals M σ (wr.pair xs) (Hold.pair vs)
  nth : ∀ {σ x vs i v}, Clear R σ → vs.length = 2 → Evals M σ x (Hold.pair vs) → vs[i]? = some v → Evals M σ (wr.nth x i) v
  head : ∀ {σ} {c : Cx} {t d e x a b}, Clear R σ → c.w = W → d.kind = .list → Evals M σ x (Hold.cons a b) → Evals M σ (wr.part c t d e x "head") a
  tail : ∀ {σ} {c : Cx} {t d e x a b}, Clear R σ → c.w = W → d.kind = .list → Evals M σ x (Hold.cons a b) → Evals M σ (wr.part c t d e x "tail") b
  /-- (what is known of an object's constructor is so) -/
  part : ∀ {σ} {c : Cx} {t d e x f u cl fs vs v}, Clear R σ → c.w = W → W.data t = some d → d.kind ≠ .list → Class W t cl fs → fs.lookup f = some u →
    Evals M σ x (.data cl ((fs.map (W.field ·.1)).zip vs)) → ((fs.map (W.field ·.1)).zip vs).lookup (W.field f) = some v → (d.shape = .union → ∀ k ns, c.known t d e = some (k, ns) → cl = W.ctor d k) →
    Evals M σ (wr.part c t d e x f) v
  copy : ∀ {σ} {c : Cx} {t d k ts x o v} {fs : List String} {us xs ws vs}, Clear R σ → c.w = W → W.data t = some d → d.shape = .struct → d.ctors = [(k, ts)] → Evals M σ x v → Same W t (.obj o) v →
    fs.Nodup → fs.mapM (List.lookup · ts) = some us → Each M σ xs vs → SameL W us ws vs →
    ∃ v', Evals M σ (wr.copy c d ts x (fs.zip xs)) v' ∧ Same W t (.obj (override o (fs.zip ws))) v'
  cmp : ∀ {σ o no t u x y z m n a b}, Clear R σ → wr.cmp o no t u x y = some z → Evals M σ x a → Same W t (.num m) a → Evals M σ y b → Same W u (.num n) b →
    Evals M σ z (.bool (o.run m n ^^ no))
  same : ∀ {σ no t x y a b v v'}, Clear R σ → (t = .str ∨ ∃ d, W.data t = some d ∧ d.shape = .enum) → Evals M σ x v → Same W t (.str a) v → Evals M σ y v' → Same W t (.str b) v' → Evals M σ (wr.same t no x y) (.bool (decide (a = b) ^^ no))
  cond : ∀ {σ} {c : Cx} {t a b q x y tt w v}, Clear R σ → c.w = W → Evals M σ q (.bool tt) → Evals M σ (if tt then x else y) v → Same W t w v → Evals M σ (wr.cond c t a b q x y) v := by
    exact fun _ _ hq h _ => ev_cond hq h
  not : ∀ b, Dy.unop "!" (.bool b) = some (.bool !b)
  /-- classes are told apart -/
  is : ∀ {t d k k' fs vs}, W.data t = some d → d.shape = .union → d.ctors.lookup k = some fs → k' ∈ d.ctors.map (·.1) → isOf M (.data (W.ctor d k) vs) (W.ctor d k') = decide (k = k')
  call : ∀ {f ws w g ts t vs}, K f ws w → W.fns.lookup f = some g → W.sigs.lookup f = some (ts, t) → SameL W ts ws vs →
    R g ∧ (M.fns.find? (·.name == g)).isSome = true ∧ ∃ v, Gives (call · M g vs) v ∧ Same W t w v
  host : ∀ {σ y k t xs vs v w}, Clear R σ → σ.lookup y = some (.fn k) → EvalsL M σ xs vs → M.host k vs = some v → Same W t w v → Evals M σ (wr.host t (.id y) xs) v
  hosts : HostOk W M
  op : ∀ {r c t o es x ρ σ ws w}, Good W R K M r → State W R c ρ σ → (loose (.prim o es) = true ∨ ty c (.prim o es) = some t) → wr.op r c t o es = some x →
    DEvs K ρ es ws → Verification.Lang.op o ws = some w → ∃ v, Evals M σ x v ∧ Same W t w v
  unlike : ∀ {r c o es x ρ σ ws w}, Good W R K M r → State W R c ρ σ → wr.unlike r c o es = some (some x) →
    DEvs K ρ es ws → Verification.Lang.op o ws = some w → ∃ b, w = .bool b ∧ Evals M σ x (.bool !b)

variable {wr : Wr} {W : W} {R : String → Prop} {K : Calls} {M : Module} {r : Rec} {c : Cx} {ρ : JEnv} {σ : Env} {t : Ty} {d : Data} {e : JE} {w : J} {v : Val} {x : X}

section
omit [Verification.Lang] [JHost] [Hold]
theorem not_dots (h : Evals M σ x v) (e) : x ≠ .dots e := by
  rintro rfl; obtain ⟨n, h⟩ := h; have := h (n + 1) (by omega); dsimp only at this; rw [eval] at this; cases this
  all_goals (intros; contradiction)
theorem not_lambda (h : Evals M σ x v) : lambda x = none := by
  unfold lambda; split
  · obtain ⟨n, h⟩ := h; have := h (n + 1) (by omega); dsimp only at this; rw [eval] at this
    · cases this
    all_goals (intros; contradiction)
  · rfl
end
omit [Lang] [JHost] [Dy] in
theorem helds : ∀ {ts : List Ty} {js vs}, SameL W ts js vs → ∀ v ∈ vs, held v = some v
  | _, _, _, .cons h _, _, .head _ => same_held h
  | _, _, _, .cons _ hs, _, .tail _ h => helds hs _ h
omit [Verification.Lang] [JHost] [Hold] in
theorem Each.list : ∀ {xs vs}, Each M σ xs vs → EvalsL M σ xs vs
  | _, _, .nil => evl_nil
  | _, _, .cons h hs => evl_cons h (not_dots h) hs.list

omit [Verification.Lang] [JHost] [Hold] in
theorem Each.two {x y a b} : Each M σ [x, y] [a, b] → Evals M σ x a ∧ Evals M σ y b
  | .cons h1 (.cons h2 _) => ⟨h1, h2⟩
theorem all_does (hr : Good W R K M r) (hs : State W R c ρ σ) : ∀ {ts es xs ws}, all (r c) ts es = some xs → DEvs K ρ es ws → ∃ vs, Each M σ xs vs ∧ SameL W ts ws vs ∧ withFn xs = none ∧ ∀ x ∈ xs, lambda x = none
  | [], [], _, _, h, hw => by cases h; cases hw; exact ⟨_, .nil, .nil, rfl, by simp⟩
  | [], _ :: _, _, _, h, _ => by cases h
  | _ :: _, [], _, _, h, _ => by cases h
  | t :: ts, e :: es, xs, _, h, hw => by
    simp only [all, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, hx, xs', hxs, rfl⟩ := h
    cases hw with | cons h1 h2 =>
    obtain ⟨v, hv, sv⟩ := hr hs hx h1
    obtain ⟨vs, hvs, svs, hf, hl⟩ := all_does hr hs hxs h2
    refine ⟨_, .cons hv hvs, .cons sv svs, ?_, ?_⟩
    · cases xs' with
      | nil => rfl
      | cons y ys => simp only [withFn, hl y (.head _), Option.map_none]
    · intro y hy; rcases List.mem_cons.1 hy with rfl | hy
      · exact not_lambda hv
      · exact hl y hy
theorem on_does (hr : Good W R K M r) (hs : State W R c ρ σ) {p} (h : on r c e = some p) (hw : DEv K ρ e w) : ty c e = some p.1 ∧ ∃ v, Evals M σ p.2 v ∧ Same W p.1 w v := by
  simp only [on, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨t, ht, x, hx, rfl⟩ := h
  exact ⟨ht, hr hs hx hw⟩
theorem bool_does (hr : Good W R K M r) (hs : State W R c ρ σ) (h : r c boolTy e = some x) {b} (hw : DEv K ρ e (.bool b)) : Evals M σ x (.bool b) := by
  obtain ⟨v, hv, sv⟩ := hr hs h hw
  obtain ⟨_, e, rfl⟩ := same_bool hs.ok sv; cases e; exact hv
variable (L : Laws wr W R K M)
include L
theorem not_does {b} (h : Evals M σ x (.bool b)) : Evals M σ (.un "!" x) (.bool !b) := ev_un h (L.not b)
theorem orNot_does {b no} (h : Evals M σ x (.bool b)) : Evals M σ (orNot no x) (.bool (b ^^ no)) := by
  cases no
  · simpa [orNot] using h
  · simpa [orNot] using not_does L h
theorem num_does (hr : Good W R K M r) (hs : State W R c ρ σ) {e' p} (h : exNum wr r c e e' = some p) {n} (hw : DEv K ρ e (.num n)) : ∃ v, Evals M σ p.2 v ∧ Same W p.1 (.num n) v := by
  unfold exNum at h; split at h
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨t, _, h⟩ := h
    cases hw
    split at h
    · split at h <;> cases h
      rename_i hok; obtain ⟨hw, hok⟩ := Bool.and_eq_true_iff.1 hok; exact ⟨_, L.u hs.clear hw (of_decide_eq_true hok), .u (of_decide_eq_true hok)⟩
    · split at h <;> cases h
      rename_i hok; exact ⟨_, L.chr hs.clear (of_decide_eq_true hok), .chr (of_decide_eq_true hok)⟩
    · simp at h
  · exact (on_does hr hs h hw).2
theorem cmp_does (hr : Good W R K M r) (hs : State W R c ρ σ) {o no a b m n} (h : exCmp wr r c o no a b = some x) (ha : DEv K ρ a (.num m)) (hb : DEv K ρ b (.num n)) :
    Evals M σ x (.bool (o.run m n ^^ no)) := by
  simp only [exCmp, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨p, hp, q, hq, h⟩ := h
  obtain ⟨v, hv, sv⟩ := num_does L hr hs hp ha
  obtain ⟨u, hu, su⟩ := num_does L hr hs hq hb
  exact L.cmp hs.clear h hv sv hu su
omit L [Dy] [Lang] [JHost] in
theorem str_ty (hs : State W R c ρ σ) {s} (h : exStr wr c t s = some x) : t = .str ∨ ∃ d, W.data t = some d ∧ d.shape = .enum := by
  unfold exStr at h; split at h
  · exact .inl rfl
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨d, hd, h⟩ := h
    split at h <;> cases h
    rename_i he
    simp only [Bool.and_eq_true, beq_iff_eq] at he
    exact .inr ⟨d, hs.data _ ▸ hd, he.1⟩
theorem str_does (hs : State W R c ρ σ) {s} (h : exStr wr c t s = some x) : ∃ v, Evals M σ x v ∧ Same W t (.str s) v := by
  unfold exStr at h; split at h
  · cases h; exact ⟨_, ev_str, .str⟩
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨d, hd, h⟩ := h
    split at h <;> cases h
    rename_i he
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at he
    obtain ⟨he, fs, hl⟩ := he
    rw [hs.data] at hd
    have hm : s ∈ d.ctors.map (·.1) := List.mem_map_of_mem (f := (·.1)) (lookup_mem hl)
    exact ⟨_, by rw [show c.word = W.word by rw [← hs.w]; rfl]; exact L.enum hs.clear hd he hm, .enum hd he hm⟩
theorem is_does (hr : Good W R K M r) (hs : State W R c ρ σ) {s no s'} (h : exIs wr r c e s no = some x) (hw : DEv K ρ e (.str s')) : Evals M σ x (.bool (decide (s' = s) ^^ no)) := by
  simp only [exIs, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨p, hp, y, hy, rfl⟩ := h
  obtain ⟨_, v, hv, sv⟩ := on_does hr hs hp hw
  obtain ⟨u, hu, su⟩ := str_does L hs hy
  exact L.same hs.clear (str_ty hs hy) hv sv hu su
omit L [Lang] [JHost] [Hold] [Dy] in
theorem mem_lookup {α} {l : List (String × α)} {k a} (h : l.lookup k = some a) : k ∈ l.map (·.1) := List.mem_map_of_mem (f := (·.1)) (lookup_mem h)
theorem tag_does (hr : Good W R K M r) (hs : State W R c ρ σ) {s no s'} (h : exTag r c e s no = some x) (hw : DEv K ρ (.mem e "tag") (.str s')) : Evals M σ x (.bool (decide (s' = s) ^^ no)) := by
  simp only [exTag, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨p, hp, d, hd, h⟩ := h
  split at h <;> cases h
  rename_i hu
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not, Option.isNone_iff_eq_none] at hu
  obtain ⟨hu, hn⟩ := hu
  obtain ⟨fs', hl'⟩ := Option.ne_none_iff_exists'.1 hn
  rw [hs.data] at hd
  cases hw with | mem hw ho =>
  obtain ⟨_, v, hv, sv⟩ := on_does hr hs hp hw
  obtain ⟨k, fs, _, _, hl, _, e, rfl, _⟩ := same_union hs.ok sv hd hu
  cases e; simp [List.lookup] at ho; subst ho
  have := ev_is (ts := [Cx.ctor c d s]) hv
  have hc : Cx.ctor c d s = W.ctor d s := by rw [← hs.w]; rfl
  rw [hc] at this
  simp only [List.any_cons, List.any_nil, Bool.or_false, L.is hd hu hl (mem_lookup hl')] at this
  rw [hc]; exact orNot_does L this

/-! ## Objects -/

theorem obj_does (hr : Good W R K M r) (hs : State W R c ρ σ) {fs es ws} (h : exObj wr r c t fs es = some x) (hw : DEvs K ρ es ws) : ∃ v, Evals M σ x v ∧ Same W t (.obj (fs.zip ws)) v := by
  simp only [exObj, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨d, hd, h⟩ := h
  rw [hs.data] at hd
  have F := W.fine hs.ok hd
  split at h
  · rename_i k es hsh
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨ts, hl, h⟩ := h
    split at h
    case isFalse => cases h
    rename_i e; subst e
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨xs, hx, rfl⟩ := h
    cases hw with | cons hw hws =>
    cases hw
    obtain ⟨vs, hv, sv, _⟩ := all_does hr hs hx hws
    have hc : Cx.ctor c d k = W.ctor d k := by rw [← hs.w]; rfl
    rw [hc]
    exact ⟨_, L.made hs.clear (.union hd hsh hl) hv.list sv, .union hd hsh hl sv⟩
  · rename_i ts _ hsh hc
    split at h
    case isFalse => cases h
    rename_i e; subst e
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨xs, hx, rfl⟩ := h
    obtain ⟨vs, hv, sv, _⟩ := all_does hr hs hx hw
    exact ⟨_, L.made hs.clear (.struct hd hsh hc) hv.list sv, .struct hd hsh hc sv⟩
  · rename_i ts _ hsh hc
    split at h
    · cases h
    rename_i e; have e := Decidable.not_not.1 e; subst e
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨xs, hx, h⟩ := h
    obtain ⟨vs, hv, sv, _⟩ := all_does hr hs hx hw
    split at h
    · rename_i hk
      split at h <;> cases h
      obtain ⟨_, n, k, u, hc'⟩ := F.list hk
      rw [hc] at hc'; cases hc'
      simp only [List.map_cons, List.map_nil] at sv ⊢
      cases sv with | cons s1 sv =>
      cases sv with | cons s2 sv =>
      cases sv
      obtain ⟨h1, h2⟩ := hv.two
      exact ⟨_, L.cell hs.clear hs.w hd hk hc h1 s1 h2 s2, .cons hd hk hc s1 s2⟩
    · rename_i hk
      cases h
      exact ⟨_, L.made hs.clear (.boxed hd ⟨hsh, hk⟩ hc) hv.list sv, .boxed hd ⟨hsh, hk⟩ hc sv⟩
  · cases h

/-! ## Parts -/

omit L [Lang] [JHost] [Dy] in
theorem class_fields {k fs} (hW : W.okTypes = true) (hd : W.data t = some d) (hm : (k, fs) ∈ d.ctors) {js vs} (sv : SameL W (fs.map (·.2)) js vs) {f u w}
    (hf : fs.lookup f = some u) (hw : ((fs.map (·.1)).zip js).lookup f = some w) : ∃ v, ((fs.map (W.field ·.1)).zip vs).lookup (W.field f) = some v ∧ Same W u w v := by
  have F := W.fine hW hd
  obtain ⟨n1, n2, _⟩ := F.names _ _ hm
  obtain ⟨j, v, h1, h2, h3⟩ := field_get (g := W.field) sv n1 n2 hf
  rw [h1] at hw; cases hw; exact ⟨v, h2, h3⟩
theorem mem_does (hr : Good W R K M r) (hs : State W R c ρ σ) {f o} (h : exMem wr r c e f = some x) (ht : ty c (.mem e f) = some t) (hw : DEv K ρ e (.obj o)) (ho : o.lookup f = some w) :
    ∃ v, Evals M σ x v ∧ Same W t w v := by
  simp only [exMem, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨p, hp, d, hd, h⟩ := h
  split at h <;> cases h
  rename_i hno
  have hno : d.shape ≠ .opt := by simpa using hno
  obtain ⟨hty, v, hv, sv⟩ := on_does hr hs hp hw
  obtain ⟨u, rfl, ⟨k1, fs1, hm1, hf1, hk1⟩, hall⟩ := ty_mem_narrow ht hty hd
  have hd' := hd; rw [hs.data] at hd'
  have F := W.fine hs.ok hd'
  suffices h : ∃ v, Evals M σ (wr.part c p.1 d e p.2 f) v ∧ Same W u w v by
    obtain ⟨v, a, b⟩ := h; exact ⟨v, a, narrow_ok hs b (.mem hw ho)⟩
  -- a type of which an object is of its second constructor
  have second : ∀ {n k fs}, d.ctors = [(n, []), (k, fs)] → fs.lookup f = some u := by
    intro n k fs hc; rw [hc] at hm1
    rcases List.mem_cons.1 hm1 with e | hm1
    · cases e; cases hf1
    · cases List.mem_singleton.1 hm1; exact hf1
  cases hsh : d.shape with
  | opt => exact absurd hsh hno
  | nul =>
    by_cases hk : d.kind = .list
    · obtain ⟨_, n', k', u', hc'⟩ := F.list hk
      rcases same_list hs.ok sv hd' hk with ⟨e, _⟩ | ⟨n, k, u2, j, a, l, b, hc, e, rfl, s1, s2⟩
      · cases e
      · rw [hc'] at hc; cases hc; cases e
        have hf := second hc'
        simp only [List.lookup] at hf ho
        split at hf
        · rename_i e; have e := eq_of_beq e; subst e; cases hf; cases ho; exact ⟨_, L.head hs.clear hs.w hk hv, s1⟩
        · split at hf <;> cases hf
          rename_i e1 _ e; have e := eq_of_beq e; subst e
          simp at ho; subst ho; exact ⟨_, L.tail hs.clear hs.w hk hv, s2⟩
    · rcases same_boxed hs.ok sv hd' ⟨hsh, hk⟩ with ⟨e, _⟩ | ⟨n, k, fs, js, vs, hc, e, rfl, svs⟩
      · cases e
      · cases e
        obtain ⟨n', k', fs', hc'⟩ := F.boxed hsh hk
        rw [hc'] at hc; cases hc
        have hf := second hc'
        obtain ⟨v, h1, h2⟩ := class_fields hs.ok hd' (k := k) (fs := fs) (by rw [hc']; simp) svs hf ho
        exact ⟨v, L.part hs.clear hs.w hd' hk (.boxed hd' ⟨hsh, hk⟩ hc') hf hv h1 (by rw [hsh]; nofun), h2⟩
  | bool => obtain ⟨_, e, _⟩ := same_bool hs.ok (F.bool.2 hsh ▸ sv); cases e
  | pair => obtain ⟨_, _, _, _, _, _, _, e, _⟩ := same_pair hs.ok sv hd' hsh; cases e
  | enum => obtain ⟨_, _, e, _⟩ := same_enum hs.ok sv hd' hsh; cases e
  | struct =>
    obtain ⟨k, fs, js, vs, hc, svs, e, rfl⟩ := same_struct hs.ok sv hd' hsh
    cases e
    rw [hc] at hm1; cases List.mem_singleton.1 hm1
    obtain ⟨v, h1, h2⟩ := class_fields hs.ok hd' (k := k1) (by rw [hc]; simp) svs hf1 ho
    exact ⟨v, L.part hs.clear hs.w hd' (fun e => by have := (F.list e).1; rw [hsh] at this; cases this) (.struct hd' hsh hc) hf1 hv h1 (by rw [hsh]; nofun), h2⟩
  | union =>
    have sv0 := sv
    obtain ⟨k, fs, js, vs, hl, svs, eo, rfl, hi⟩ := same_union hs.ok sv hd' hsh
    have hf : fs.lookup f = some u := by
      -- the field is one of this constructor's, by the value
      have hf0 : (fs.lookup f).isSome := by
        cases eo
        simp only [List.lookup] at ho
        split at ho
        · rename_i e; have e := eq_of_beq e; subst e
          exact absurd (List.mem_map_of_mem (f := (·.1)) (lookup_mem hf1)) (F.names _ _ hm1).2.2
        · by_cases hx : f ∈ fs.map (·.1)
          · exact in_vnames.1 hx
          · rw [zip_none hx] at ho; cases ho
      cases hkn : c.known p.1 d e with
      | none =>
        obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.1 hf0
        rw [hu', hall hkn _ _ _ (lookup_mem hl) hu']
      | some kn =>
        obtain ⟨k0, ns⟩ := kn
        have hi0 := known_ok hs hd' (.inr ⟨plain_kind hs.ok hd' (by rw [hsh]; decide) hno, hsh⟩) sv0 hw hkn
        have e1 := (hi k0).1 hi0
        have e2 := hk1 _ _ hkn
        rw [e2, e1] at hm1
        have := lookup_of_mem F.ctors hm1; rw [hl] at this; cases this; exact hf1
    cases eo
    have ho : ((fs.map (·.1)).zip js).lookup f = some w := by
      simp only [List.lookup] at ho
      split at ho
      · rename_i e; have e := eq_of_beq e; subst e
        exact absurd (List.mem_map_of_mem (f := (·.1)) (lookup_mem hf)) (F.names _ _ (lookup_mem hl)).2.2
      · exact ho
    obtain ⟨v, h1, h2⟩ := class_fields hs.ok hd' (lookup_mem hl) svs hf ho
    exact ⟨v, L.part hs.clear hs.w hd' (fun e => by have := (F.list e).1; rw [hsh] at this; cases this) (.union hd' hsh hl) hf hv h1 fun _ k' ns hkn =>
      congrArg (W.ctor d) ((hi k').1 (known_ok hs hd' (.inr ⟨plain_kind hs.ok hd' (by rw [hsh]; decide) hno, hsh⟩) sv0 hw hkn)).symm, h2⟩
theorem idx_does (hr : Good W R K M r) (hs : State W R c ρ σ) {i js} (h : exIdx wr r c e i = some x) (ht : ty c (.idx e i) = some t) (hw : DEv K ρ e (.arr js)) (ho : js[i]? = some w) :
    ∃ v, Evals M σ x v ∧ Same W t w v := by
  simp only [exIdx, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨p, hp, d, hd, h⟩ := h
  split at h <;> cases h
  rename_i hsh; have hsh := eq_of_beq hsh
  obtain ⟨hty, v, hv, sv⟩ := on_does hr hs hp hw
  have hd' := hd; rw [hs.data] at hd'
  obtain ⟨k, a, b, js', vs, hc, sv, e, rfl⟩ := same_pair hs.ok sv hd' hsh
  cases e
  rw [ty.eq_def] at ht
  simp only [hty, hd, hc, Option.bind_eq_bind, Option.bind_some, Option.map_eq_some_iff] at ht
  obtain ⟨f, hf, rfl⟩ := ht
  obtain ⟨j, v, h1, h2, h3⟩ := sameL_get sv (i := i) (t := f.2) (by
    have : [a.2, b.2] = [a, b].map (·.2) := rfl
    rw [this, List.getElem?_map, hf]; rfl)
  rw [ho] at h1; cases h1
  exact ⟨v, L.nth hs.clear (by have := sv.length; simp at this; omega) hv h2, narrow_ok hs h3 (.idx hw ho)⟩

/-! ## Calls -/

omit L [Verification.Lang] [JHost] [Hold] in
/-- A call of a function of the file. -/
theorem call_gives {f xs vs v} (hc : σ.lookup f = none) (hf : (M.fns.find? (·.name == f)).isSome = true) (hx : withFn xs = none) (h : EvalsL M σ xs vs) (hv : Gives (call · M f vs) v) :
    Evals M σ (.call (.id f) xs) v := ev_call hx h (by
  obtain ⟨n, hn⟩ := hv
  exact ⟨n, fun m hm => by unfold callId; rw [hc]; dsimp only; rw [hf]; exact hn m hm⟩)
theorem call_does (hr : Good W R K M r) (hs : State W R c ρ σ) {f es ws} (h : (do let g ← c.fns.lookup f; let s ← c.sigs.lookup f; some (X.call (.id g) (← all (r c) s.1 es))) = some x)
    (ht : ty c (.call f es) = some t) (hw : DEvs K ρ es ws) (hk : K f ws w) : ∃ v, Evals M σ x v ∧ Same W t w v := by
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨g, hg, ⟨ts, t'⟩, hsig, xs, hx, rfl⟩ := h
  rw [ty.eq_def] at ht; simp only [hsig, Option.map_some, Option.some.injEq] at ht; subst ht
  obtain ⟨vs, hv, sv, hf, _⟩ := all_does hr hs hx hw
  have e1 : c.fns = W.fns := by rw [← hs.w]; rfl
  have e2 : c.sigs = W.sigs := by rw [← hs.w]; rfl
  obtain ⟨h1, h2, v, h3, h4⟩ := L.call hk (e1 ▸ hg) (e2 ▸ hsig) sv
  exact ⟨v, call_gives (hs.clear _ h1) h2 hf hv.list h3, h4⟩
omit L [Lang] [JHost] [Dy] in
theorem same_fn {k τ} (h : Same W t (.fn k τ) v) : τ = t ∧ v = .fn k ∨ ∃ d, W.data t = some d ∧ d.shape = .opt := by
  cases h with
  | fn => exact .inl ⟨rfl, rfl⟩
  | some h1 h2 => exact .inr ⟨_, h1, h2⟩
theorem host_does (hr : Good W R K M r) (hs : State W R c ρ σ) {f y τ es ws k τ'} (hu : c.unset.contains f = false) (hy : c.vars.lookup f = some (y, τ)) {xs} (hx : all (r c) τ.uncurry.1 es = some xs)
    (hf : ρ.lookup f = some (.fn k τ')) (hw : DEvs K ρ es ws) (hh : JHost.host k τ' ws = some w) (hτ : W.data τ = none) : ∃ v, Evals M σ (wr.host τ.uncurry.2 (.id y) xs) v ∧ Same W τ.uncurry.2 w v := by
  obtain ⟨u, hu', su⟩ := hs.vars _ _ _ _ hy hu hf
  rcases same_fn su with ⟨rfl, rfl⟩ | ⟨d, hd, _⟩
  · obtain ⟨vs, hv, sv, _⟩ := all_does hr hs hx hw
    obtain ⟨v, h1, h2⟩ := L.hosts _ _ _ _ _ hh sv
    exact ⟨v, L.host hs.clear hu' hv.list h1 h2, h2⟩
  · rw [hτ] at hd; cases hd

/-! ## All of them -/

theorem not_ok (hr : Good W R K M r) (hs : State W R c ρ σ) {b} (h : exNot wr r c e = some x) (hw : DEv K ρ e (.bool b)) : Evals M σ x (.bool !b) := by
  have plain : ∀ {y}, r c boolTy e = some y → Evals M σ (.un "!" y) (.bool !b) := fun hy => not_does L (bool_does hr hs hy hw)
  unfold exNot at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨p, hp, rfl⟩ := h
    generalize hj : J.bool b = j at hw
    cases hw with | isNull hw =>
    cases hj
    obtain ⟨_, v, hv, sv⟩ := on_does hr hs hp hw
    have := not_does L (ev_null hv); rwa [same_nil sv] at this
  · generalize hj : J.bool b = j at hw
    cases hw with | eqs hw =>
    cases hj; simpa using tag_does L hr hs h hw
  · generalize hj : J.bool b = j at hw
    cases hw with | eqs hw =>
    cases hj; simpa using is_does L hr hs h hw
  · generalize hj : J.bool b = j at hw
    cases hw with | ncmp h1 h2 =>
    cases hj; simpa using cmp_does L hr hs h h1 h2
  · split at h
    · rename_i y hy; subst h
      cases hw with | prim h1 h2 =>
      obtain ⟨b', e, h⟩ := L.unlike hr hs hy h1 h2
      cases e; exact h
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨y, hy, rfl⟩ := h; exact plain hy
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨y, hy, rfl⟩ := h; exact plain hy
omit L [Verification.Lang] [JHost] [Hold] [Dy] in
theorem ty_bool {c : Cx} (h : ty c e = some t) (h' : ty c e = some boolTy) : t = boolTy := by rw [h] at h'; cases h'; rfl
theorem form_does (hr : Good W R K M r) (hs : State W R c ρ σ) (h : exForm wr r c t e = some x) (ht : loose e = true ∨ ty c e = some t) (hw : DEv K ρ e w) : ∃ v, Evals M σ x v ∧ Same W t w v := by
  have tight : loose e = false → ty c e = some t := fun h => ht.resolve_left (by simp [h])
  unfold exForm at h
  split at h
  · -- a variable
    split at h
    · cases h
    rename_i hu
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨y, t0⟩, hy, rfl⟩ := h
    cases hw with | var hx =>
    obtain ⟨v, hv, sv⟩ := hs.vars _ _ _ _ hy (by simpa using hu) hx
    have ht := tight rfl; rw [ty.eq_def] at ht; simp only [hy, Option.map_some, Option.some.injEq] at ht; subst ht
    exact ⟨v, ev_var hv (same_held sv), narrow_ok (K := K) hs sv (.var hx)⟩
  · split at h <;> cases h
    rename_i i nat hi
    have ht := tight rfl; rw [ty.eq_def] at ht; simp only [Option.some.injEq] at ht; subst ht
    cases hw
    refine ⟨_, L.big hs.clear, ?_⟩
    cases nat
    · simp only [Bool.false_eq_true, ite_false, L.int]; exact .int
    · simp only [Bool.true_and, decide_eq_true_eq] at hi
      simp only [ite_true, L.nat]
      have : i = ((i.toNat : Nat) : Int) := by omega
      conv => rhs; rw [this]
      exact .nat
  · split at h <;> cases h
    rename_i hn
    have ht := tight rfl; rw [ty.eq_def] at ht; simp only [Option.some.injEq] at ht; subst ht
    cases hw; exact ⟨_, L.chr hs.clear hn, .chr hn⟩
  · cases hw; exact str_does L hs h
  · cases h
    have ht := tight rfl; rw [ty.eq_def] at ht; simp only [Option.some.injEq] at ht; subst ht
    cases hw; rename_i b
    cases b
    · exact ⟨_, L.no hs.clear, .bool⟩
    · exact ⟨_, L.yes hs.clear, .bool⟩
  · cases h
  · cases hw with | obj hw => exact obj_does L hr hs h hw
  · -- a pair
    cases hw with | arr hw =>
    simp only [exTuple, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨d, hd, h⟩ := h
    split at h
    · rename_i hsh hc
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨xs, hx, rfl⟩ := h
      rw [hs.data] at hd
      obtain ⟨vs, hv, sv, _⟩ := all_does hr hs hx hw
      obtain ⟨_, a, b, hc'⟩ := (W.fine hs.ok hd).pair hsh
      have hl := sv.length; rw [hc] at hc'; cases hc'
      exact ⟨_, L.pair hs.clear (by simp at hl; omega) (helds sv) hv.list, .pair hd hsh hc sv⟩
    · cases h
  · -- a copy
    cases hw with | spread hw _ hws =>
    simp only [exCopy, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨d, hd, h⟩ := h
    split at h
    · rename_i hsh hc
      split at h
      · cases h
      rename_i hn
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_or, Decidable.not_not] at hn
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨us, hus, y, hy, xs, hx, rfl⟩ := h
      rw [hs.data] at hd
      obtain ⟨v, hv, sv⟩ := hr hs hy hw
      obtain ⟨vs, hvs, svs, _⟩ := all_does hr hs hx hws
      exact L.copy hs.clear hs.w hd hsh hc hv sv hn.2 hus hvs svs
    · cases h
  · cases hw with | mem hw ho => exact mem_does L hr hs h (tight rfl) hw ho
  · cases hw with | idx hw ho => exact idx_does L hr hs h (tight rfl) hw ho
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨p, hp, rfl⟩ := h
    cases ty_bool (tight rfl) (by rw [ty.eq_def])
    cases hw with | isNull hw =>
    obtain ⟨_, v, hv, sv⟩ := on_does hr hs hp hw
    have := ev_null hv; rw [same_nil sv] at this; exact ⟨_, this, .bool⟩
  · cases ty_bool (tight rfl) (by rw [ty.eq_def])
    cases hw with | eqs hw => exact ⟨_, by simpa using tag_does L hr hs h hw, .bool⟩
  · cases ty_bool (tight rfl) (by rw [ty.eq_def])
    cases hw with | eqs hw => exact ⟨_, by simpa using is_does L hr hs h hw, .bool⟩
  · cases ty_bool (tight rfl) (by rw [ty.eq_def])
    cases hw with | ncmp h1 h2 => exact ⟨_, by simpa using cmp_does L hr hs h h1 h2, .bool⟩
  · cases ty_bool (tight rfl) (by rw [ty.eq_def])
    cases hw with | not hw => exact ⟨_, not_ok L hr hs h hw, .bool⟩
  · -- `and`
    cases ty_bool (tight rfl) (by rw [ty.eq_def])
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨y, hy, z, hz, rfl⟩ := h
    cases hw with
    | andF hw => exact ⟨_, ev_and (bool_does hr hs hy hw) (by simp) (by simp), .bool⟩
    | andT h1 h2 =>
      obtain ⟨v, hv, sv⟩ := hr (learn_ok hs h1) hz h2
      obtain ⟨_, _, rfl⟩ := same_bool hs.ok sv
      exact ⟨_, ev_and (bool_does hr hs hy h1) (fun _ => hv) (by simp), sv⟩
  · cases ty_bool (tight rfl) (by rw [ty.eq_def])
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨y, hy, z, hz, rfl⟩ := h
    cases hw with
    | orT hw => exact ⟨_, ev_or (bool_does hr hs hy hw) (by simp) (by simp), .bool⟩
    | orF h1 h2 =>
      obtain ⟨v, hv, sv⟩ := hr (learn_ok hs h1) hz h2
      obtain ⟨_, _, rfl⟩ := same_bool hs.ok sv
      exact ⟨_, ev_or (bool_does hr hs hy h1) (fun _ => hv) (by simp), sv⟩
  · -- `cond`
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨q, hq, a, ha, b, hb, rfl⟩ := h
    cases hw with | @cond _ _ _ u _ h1 h2 =>
    cases u
    · obtain ⟨v, hv, sv⟩ := hr (learn_ok hs h1) hb h2; exact ⟨v, L.cond hs.clear hs.w (bool_does hr hs hq h1) hv sv, sv⟩
    · obtain ⟨v, hv, sv⟩ := hr (learn_ok hs h1) ha h2; exact ⟨v, L.cond hs.clear hs.w (bool_does hr hs hq h1) hv sv, sv⟩
  · cases hw with | call h1 h2 => exact call_does L hr hs h (tight rfl) h1 h2
  · -- a function of the host's
    split at h
    · cases h
    rename_i hu
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨y, τ⟩, hy, h⟩ := h
    cases τ <;> try (cases h; done)
    rename_i a b
    simp only [ite_true, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨xs, hx, rfl⟩ := h
    cases hw with | host h1 h2 h3 _ =>
    cases h1 with | var h1 =>
    have ht := tight rfl
    have hv : ∀ {f}, c.vars.lookup f = some (y, .fn a b) → ty c (.var f) = some (.fn a b) := fun hy => by rw [ty.eq_def]; simp only [hy, Option.map_some]; rfl
    rw [ty.eq_def] at ht; simp only [hv hy, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at ht; subst ht
    exact host_does L hr hs (by simpa using hu) hy hx h1 h2 h3 rfl
  · cases h
  · cases hw with | prim h1 h2 => exact L.op hr hs ht h h1 h2
theorem ex_does : ∀ n, Good W R K M (ex wr n)
  | 0 => fun _ h _ => by cases h
  | n + 1 => fun hs h hw => by
    have ih : Good W R K M (ex wr n) := @ex_does n
    simp only [ex] at h
    split at h
    · cases hw
      split at h <;> cases h
      rename_i hn
      rw [hs.data] at hn; exact ⟨_, L.null hs.clear, .null hn⟩
    · exact form_does L ih hs h (.inl rfl) hw
    · split at h
      · rename_i u hu
        simp only [Cx.inner, Option.bind_eq_bind, Option.bind_eq_some_iff] at hu
        obtain ⟨d, hd, hu⟩ := hu
        split at hu <;> cases hu
        rename_i hsh hc
        split at h
        · rename_i ht
          obtain ⟨v, hv, sv⟩ := form_does L ih hs h (by simpa using ht) hw
          rw [hs.data] at hd
          obtain ⟨_, _, _, hc', hn⟩ := (W.fine hs.ok hd).bare hsh
          rw [hc] at hc'; cases hc'
          exact ⟨v, hv, .some hd hsh hc (same_not_null sv hn) sv⟩
        · split at h
          · rename_i ht; exact form_does L ih hs h (.inr ht) hw
          · cases h
      · split at h
        · rename_i ht; exact form_does L ih hs h (by simpa using ht) hw
        · cases h
end Leanto.Backend.Dyn.Tree
