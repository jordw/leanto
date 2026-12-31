import Leanto.Backend.Typed.State
import Leanto.Backend.File
import Leanto.Backend.Fuel
import Leanto.Backend.Flow.BodyFn
/-!
# Functions and files for typed backends

`Base`, `World`, `File`, `HostOk`, `world_ok`, `call_ok`, `file_of`, and `core_to`:
shared multi-file verification layer for Go, Rust, and future statically-typed backends.
-/
namespace Leanto.Backend.Typed
open Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data)
open Leanto.Backend.Tree
open Leanto.Backend.Flow (Body.Lang)

/-- What a file is written with, before the first name of a function. -/
structure Base {V P β : Type} [Held V P] (S : StateSpec V P β) (W : Tree.W) (c : Cx β) : Prop where
  w : c.w = W
  ok : Held.ok (V := V) (P := P) W = true
  free : ∀ l x, c.free l x ∉ l
  reserved : ∀ y ∈ S.reserved W, y ∈ c.taken
  vars : c.vars = []
  plain : Body.Plain c

theorem Base.toBody {V P β : Type} [Held V P] {S : StateSpec V P β} {W : Tree.W} {c : Cx β} {L : Body.Lang V}
    (hR : L.R = (· ∈ S.reserved W)) (hB : Base S W c) : Body.Base (S.side W L c) c :=
  ⟨hB.w, fun l x => ⟨hB.free l x, fun k h => hB.free l x (k _ (by change L.R _ at h; rwa [hR] at h))⟩,
    hB.reserved, hB.vars, hB.plain⟩

theorem sames {V P β : Type} [Held V P] {S : StateSpec V P β} {W : Tree.W} {L : Body.Lang V} {cx : Cx β} :
    ∀ {ts ws vs}, SameL W ts ws vs → Body.Sames (S.side W L cx) ts ws vs
  | [], _, _, h => by cases h; exact .nil
  | _ :: _, _, _, h => by cases h with | cons a b => exact .cons a (sames b)

/-- Build a `Tree.W` from a `Spelling`, types, function names, and signatures. -/
def world (s : Spelling) (types : Table Data) (fns : Table String) (sigs : Table (List Ty × Ty)) : Tree.W :=
  ⟨types, named s.fields, named s.variants, fns, sigs⟩

/-- `find?`, by the names' numbers (`Leanto/Core/Names.lean`). -/
def findN {Fn : Type} (name : Fn → String) (M : List Fn) (n : String) : Option Fn :=
  M.find? fun g => Names.same (name g) n

theorem findN_eq {Fn : Type} (name : Fn → String) (M : List Fn) (n : String) :
    findN name M n = M.find? (name · == n) := by
  unfold findN; congr 1; funext g; rw [Names.same_eq]

/-- What differs between typed backends at the module/file level. -/
structure ModSpec (V P β : Type) [Held V P] where
  state : StateSpec V P β
  Fn : Type
  fnName : Fn → String
  Mod : Type
  modFns : Mod → List Fn
  modHost : Mod → Nat → List V → Option V
  modCall : Nat → Mod → String → List V → Option V
  builtins : List String

/-- The functions of the file, and those of the host, do what those of the proved tree do;
    no function of the file has a reserved builtin name. -/
structure World {V P β : Type} [Held V P] (T : ModSpec V P β) [Verification.Lang] [JHost]
    (W : Tree.W) (K : Calls) (M : T.Mod) : Prop where
  builtin : ∀ b ∈ T.builtins, (T.modFns M).find? (T.fnName · == b) = none
  call : ∀ f ws w g ts t vs, K f ws w → W.fns.lookup f = some g → W.sigs.lookup f = some (ts, t) →
    SameL W ts ws vs →
    ((T.modFns M).find? (T.fnName · == g)).isSome ∧ ∃ v, Gives (T.modCall · M g vs) v ∧ Same W t w v
  host : ∀ k τ ws w vs, JHost.host k τ ws = some w → SameL W τ.uncurry.1 ws vs →
    ∃ v, T.modHost M k vs = some v ∧ Same W τ.uncurry.2 w v

/-- Callbacks give what the host's functions do. -/
def HostOk {V P β : Type} [Held V P] (T : ModSpec V P β) [Verification.Lang] [JHost]
    (W : Tree.W) (M : T.Mod) : Prop :=
  ∀ k τ ws w vs, JHost.host k τ ws = some w → SameL W τ.uncurry.1 ws vs →
    ∃ v, T.modHost M k vs = some v ∧ Same W τ.uncurry.2 w v

theorem HostOk.at {V P β : Type} [Held V P] {T : ModSpec V P β} [Verification.Lang] [JHost]
    {W : Tree.W} {M : T.Mod} (h : HostOk T W M) (fs : Table String) : HostOk T (W.names fs) M :=
  fun k τ ws w vs e s =>
    let ⟨v, a, b⟩ := h k τ ws w vs e (s.at W.fns); ⟨v, a, b.at fs⟩

/-- What the check of the files says, where `Fs` has the names of the functions in each:
    every function of the proved program that a file names is there and agrees with `fn`. -/
structure File {V P β : Type} [Held V P] (T : ModSpec V P β)
    (fn : Nat → Cx β → String → JFn → List Ty → Ty → Option T.Fn)
    (agrees : T.Fn → T.Fn → Bool)
    (W : Tree.W) (Fs : List (Table String)) (JP : JProg) (M : T.Mod) : Prop where
  builtin : ∀ b ∈ T.builtins, (T.modFns M).find? (T.fnName · == b) = none
  fns : ∀ fs ∈ Fs, ∀ f fn' g ts t, JP.lookup f = some fn' → fs.lookup f = some g → W.sigs.lookup f = some (ts, t) →
    fn'.params.Nodup ∧ ∃ fs' ∈ Fs, ∃ c, Base T.state (W.names fs') c ∧
      ∃ n tr gf, fn n c g fn' ts t = some tr ∧ (T.modFns M).find? (T.fnName · == g) = some gf ∧ agrees tr gf = true

/-- One function agrees with `fn` and therefore its call in `M` agrees with `DRuns`. -/
def CallStep {V P β : Type} [Held V P] (T : ModSpec V P β)
    (fn : Nat → Cx β → String → JFn → List Ty → Ty → Option T.Fn)
    (agrees : T.Fn → T.Fn → Bool) [Verification.Lang] [JHost] : Prop :=
  ∀ {W : Tree.W} {K : Calls} {M : T.Mod} {c : Cx β} {n g fn' ts t tr gf ws vs w},
    World T W K M → Base T.state W c → fn n c g fn' ts t = some tr → fn'.params.Nodup →
    (T.modFns M).find? (T.fnName · == g) = some gf → agrees tr gf = true →
    SameL W ts ws vs → DRuns K fn' ws w →
    ∃ v, Gives (T.modCall · M g vs) v ∧ Same W t w v

/-- Every call that goes `d` deep in the proved program gives the same in the file. -/
theorem world_ok {V P β : Type} [Held V P] {T : ModSpec V P β}
    {fn : Nat → Cx β → String → JFn → List Ty → Ty → Option T.Fn}
    {agrees : T.Fn → T.Fn → Bool} [Verification.Lang] [JHost]
    (hStep : CallStep T fn agrees) {W : Tree.W} {Fs : List (Table String)} {JP : JProg} {M : T.Mod}
    (hF : File T fn agrees W Fs JP M) (hH : HostOk T W M) :
    ∀ d, ∀ fs ∈ Fs, World T (W.names fs) (Depth JP d) M
  | 0, fs, _ => ⟨hF.builtin, fun _ _ _ _ _ _ _ h => h.elim, hH.at fs⟩
  | d + 1, fs, hfs => by
    refine ⟨hF.builtin, fun f ws w g ts t vs h hg hsig hv => ?_, hH.at fs⟩
    obtain ⟨fn', hP, hr⟩ := h
    obtain ⟨hn, fs', hfs', c, hB, n, tr, gf, h1, h2, h3⟩ := hF.fns fs hfs f fn' g ts t hP hg hsig
    obtain ⟨v, hg', sv⟩ := hStep (world_ok hStep hF hH d fs' hfs') hB h1 hn h2 h3 (hv.at fs') hr
    exact ⟨by rw [h2]; rfl, v, hg', sv.at fs⟩

/-- Every function of the files gives, for every arguments for which the proved program gives something, the same. -/
theorem call_ok {V P β : Type} [Held V P] {T : ModSpec V P β}
    {fn : Nat → Cx β → String → JFn → List Ty → Ty → Option T.Fn}
    {agrees : T.Fn → T.Fn → Bool} [Verification.Lang] [JHost]
    (hStep : CallStep T fn agrees) {W : Tree.W} {Fs : List (Table String)} {JP : JProg} {M : T.Mod}
    (hF : File T fn agrees W Fs JP M) (hH : HostOk T W M) (hW : W.fns ∈ Fs)
    {f g ts t d ws w vs} (hg : W.fns.lookup f = some g) (hsig : W.sigs.lookup f = some (ts, t))
    (hv : SameL W ts ws vs) (h : Depth JP d f ws w) :
    ∃ v, Gives (T.modCall · M g vs) v ∧ Same W t w v :=
  ((world_ok hStep hF hH d _ hW).call f ws w g ts t vs h hg hsig hv).2

/-- Kernel-decidable check that one function of a file agrees with `fn`. -/
def fnAgrees {V P β : Type} [Held V P] (T : ModSpec V P β)
    (fn : Nat → Cx β → String → JFn → List Ty → Ty → Option T.Fn)
    (agrees : T.Fn → T.Fn → Bool)
    (cx : Unit' → String → Cx β) (M : List T.Fn) : Agrees := fun u f fn' g =>
  let c := cx u f
  match c.sigs.lookup f with
  | none => false
  | some (ts, t) => match fn 1000 c g fn' ts t, entry T.fnName M (u.own.lookup g) g with
    | some tr, some gf => decide fn'.params.Nodup && agrees tr gf
    | _, _ => false

theorem file_of {V P β : Type} [Held V P] {T : ModSpec V P β} [Verification.Lang]
    {fn : Nat → Cx β → String → JFn → List Ty → Ty → Option T.Fn}
    {agrees : T.Fn → T.Fn → Bool}
    {C : ToJS.Cfg} {Pr : Prog} {JP : JProg} {cx : Unit' → String → Cx β} {files} {W : Tree.W} {M : T.Mod}
    (hB : ∀ u f, Base T.state (W.names u.fns) (cx u f))
    (hJ : ToJS.toJS C Pr = some JP)
    (hS : (T.builtins ++ (T.modFns M).map T.fnName).Nodup)
    (H : ∀ p ∈ Pr, fnWritten C (fnAgrees T fn agrees cx (T.modFns M)) files p = true) :
    File T fn agrees W (files.map (·.fns)) JP M := by
  refine ⟨absent hS, fun fs hfs f fn' g ts t hf hg hsig => ?_⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hfs
  obtain ⟨u', hu', _, h⟩ := written_at hJ H hu hf hg
  have hC : (cx u' f).sigs = W.sigs := congrArg Tree.W.sigs (hB u' f).w
  simp only [fnAgrees, hC, hsig] at h
  split at h
  · rename_i tr gf h1 h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, _, List.mem_map_of_mem hu', _, hB u' f, 1000, tr, gf, h1,
      entry_eq (List.nodup_append.1 hS).2.1 h2, h.2⟩
  · cases h

/-- From Lean to the target file: what `f` gives in the core language, a call of it in the file gives. -/
theorem core_to {V P β : Type} [Held V P] {T : ModSpec V P β}
    {fn : Nat → Cx β → String → JFn → List Ty → Ty → Option T.Fn}
    {agrees : T.Fn → T.Fn → Bool} [L : Verification.Lang] [JHost] [Oracle]
    (hOK : @LangOK L _) (hStep : CallStep T fn agrees)
    {C : ToJS.Cfg} {Pr : Prog} {JP : JProg} {Fs} {W : Tree.W} {M : T.Mod}
    (hT : C.TypesOK) (hh : ToJS.HostOK C.D) (hJ : ToJS.toJS C Pr = some JP)
    (hF : File T fn agrees W Fs JP M) (hH : HostOk T W M) (hW : W.fns ∈ Fs)
    {f g ps b ts r ts' r' xs ws vs v}
    (hf : Pr.lookup f = some (ps, b)) (hS : C.sig f = some (ts, r)) (hr : RepL C.D ts xs ws)
    (hg : W.fns.lookup f = some g) (hsig : W.sigs.lookup f = some (ts', r'))
    (s : SameL W ts' ws vs) (hv : Ev Pr (ps.zip xs) b v) :
    ∃ w u, Rep C.D r v w ∧ Same W r' w u ∧ Gives (T.modCall · M g vs) u := by
  obtain ⟨fn', w, a, b, d, e⟩ := @Leanto.Verification.ToJS.toJS_ok L _ hOK _ _ _ _ hT hh hJ _ _ _ _ _ _ _ _ hf hS hr hv
  obtain ⟨n, hd⟩ := Deep.call a (runs_deep b d)
  obtain ⟨u, h1, h2⟩ := call_ok hStep hF hH hW hg hsig s (hd n (Nat.le_refl _))
  exact ⟨w, u, e, h2, h1⟩

end Leanto.Backend.Typed
