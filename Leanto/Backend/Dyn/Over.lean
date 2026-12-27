import Leanto.Backend.Dyn.Gives
/-!
# With the runtime's own functions

What a run gives where a model says what the runtime's functions give, it gives where they are others that give at least that: those
that were read from the runtime's file.
-/
namespace Leanto.Backend.Dyn
open Check.Read

/-- `D`, but for the functions that code calls, and what becomes of a check's answers. -/
@[reducible] def Dy.over (D : Dy) (fn : (Val → String → Bool) → String → List Val → Option Val) (whole : String → Val → List Val → Option Val) : Dy := { D with fn, whole }

variable {D : Dy} {fn' : (Val → String → Bool) → String → List Val → Option Val} {whole' : String → Val → List Val → Option Val} {M : Module}
/-- What `maps` gives are the answers of one function. -/
theorem answers [Dy] {m : Nat} {σ y q} : ∀ {n vs us}, n ≤ m → maps n M σ y q vs = some us → vs.mapM (fun v => eval m M ((y, v) :: σ) q) = some us
  | 0, _, _, _, h => by rw [maps] at h; cases h
  | n + 1, [], us, _, h => by rw [maps] at h; cases h; rfl
  | n + 1, v :: vs, us, hn, h => by
    rw [maps] at h
    obtain ⟨u, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨us', h2, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [List.mapM_cons, more_fuel (fun n => (up n).ev _ _) (by omega : n ≤ m) u h1, answers (by omega) h2]; rfl
/-- With the fuel `n`, all that `D` gives. -/
structure Over (D : Dy) (fn' : (Val → String → Bool) → String → List Val → Option Val) (whole' : String → Val → List Val → Option Val) (M : Module) (n : Nat) : Prop where
  ev : ∀ σ x, Le (@eval D n M σ x) (@eval (D.over fn' whole') n M σ x)
  evs : ∀ σ xs, Le (@evals D n M σ xs) (@evals (D.over fn' whole') n M σ xs)
  mps : ∀ σ y q vs, Le (@maps D n M σ y q vs) (@maps (D.over fn' whole') n M σ y q vs)
  new : ∀ t vs, Le (@make D n M t vs) (@make (D.over fn' whole') n M t vs)
  sts : ∀ σ ss, Le (@stmts D n M σ ss) (@stmts (D.over fn' whole') n M σ ss)
  st : ∀ σ s, Le (@stmt D n M σ s) (@stmt (D.over fn' whole') n M σ s)
  lp : ∀ σ b, Le (@loop D n M σ b) (@loop (D.over fn' whole') n M σ b)
  cl : ∀ f vs, Le (@call D n M f vs) (@call (D.over fn' whole') n M f vs)
theorem over_isOf : @isOf (D.over fn' whole') M = @isOf D M := rfl
theorem over_caseOf : @caseOf (D.over fn' whole') M = @caseOf D M := by
  funext v cs d
  induction cs with
  | nil => rfl
  | cons c cs ih => obtain ⟨ls, y, b⟩ := c; simp only [caseOf]; rw [ih]; rfl
theorem over (hf : ∀ f vs, Le (D.fn (@isOf D M) f vs) (fn' (@isOf D M) f vs)) (hw : ∀ f v vs us, D.parts f v = some vs → (∃ q : Val → Option Val, vs.mapM q = some us) → Le (D.whole f v us) (whole' f v us)) : ∀ n, Over D fn' whole' M n
  | 0 => ⟨fun _ _ => by simp only [eval]; exact .none, fun _ _ => by simp only [evals]; exact .none, fun _ _ _ _ => by simp only [maps]; exact .none, fun _ _ => by simp only [make]; exact .none,
      fun _ _ => by simp only [stmts]; exact .none, fun _ _ => by simp only [stmt]; exact .none, fun _ _ => by simp only [loop]; exact .none, fun _ _ => by simp only [call]; exact .none⟩
  | n + 1 => by
    have ih := over hf hw n
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro σ x
      rw [@eval.eq_def D, @eval.eq_def (D.over fn' whole')]; dsimp only
      split
      · exact .refl _
      · exact .refl _
      · exact .refl _
      · exact .refl _
      · exact (ih.ev _ _).bind fun _ => .refl _
      · refine (ih.ev _ _).bind fun v => ?_
        split
        · split; exact (ih.ev _ _).bind fun _ => .refl _; exact .refl _; exact .refl _
        · split
          · split; exact (ih.ev _ _).bind fun _ => .refl _; exact .refl _; exact .refl _
          · exact (ih.ev _ _).bind fun _ => .refl _
      · refine (ih.ev _ _).bind fun v => ?_
        split; exact ih.ev _ _; exact ih.ev _ _; exact .refl _
      · exact (ih.ev _ _).bind fun _ => .refl _
      · exact (ih.ev _ _).bind fun _ => (ih.ev _ _).bind fun _ => .refl _
      · exact (ih.ev _ _).bind fun _ => (ih.ev _ _).bind fun _ => (ih.ev _ _).bind fun _ => .refl _
      · exact (ih.evs _ _).map
      · exact (ih.evs _ _).map
      · exact (ih.ev _ _).map
      · exact (ih.ev _ _).map
      · exact (ih.ev _ _).bind fun _ => .refl _
      · exact (ih.evs _ _).bind fun _ => ih.new _ _
      · exact .refl _
      · refine (ih.ev _ _).bind fun v => (Le.refl _).bind fun ks => (ih.evs _ _).bind fun us => ?_
        split
        · refine (Le.refl _).bind fun c => ?_
          split
          · exact (Le.refl _).bind fun _ => ih.new _ _
          · exact .refl _
        · exact .refl _
      · exact (ih.ev _ _).bind fun _ => (ih.evs _ _).bind fun _ => .refl _
      · split
        · refine (ih.ev _ _).bind fun v r hr => ?_
          obtain ⟨vs, hp, hr⟩ := Option.bind_eq_some_iff.1 hr
          obtain ⟨us, hu, hr⟩ := Option.bind_eq_some_iff.1 hr
          show ((D.parts _ v).bind fun us => _) = _
          rw [hp]; show (Option.bind (@maps (D.over fn' whole') n M σ _ _ vs) _) = _
          rw [ih.mps _ _ _ _ us hu]; exact hw _ _ _ us hp ⟨_, answers (Nat.le_refl n) hu⟩ r hr
        · refine (ih.evs _ _).bind fun vs => ?_
          split
          · exact .refl _
          · exact .refl _
          · split
            · exact ih.cl _ _
            · split
              · exact ih.new _ _
              · exact hf _ _
      · exact .refl _
    · intro σ xs
      rw [@evals.eq_def D, @evals.eq_def (D.over fn' whole')]; dsimp only
      split
      · exact .refl _
      · refine (ih.ev _ _).bind fun v => ?_
        split; exact (ih.evs _ _).map; exact .refl _
      · exact (ih.ev _ _).bind fun _ => (ih.evs _ _).map
    · intro σ y q vs
      rw [@maps.eq_def D, @maps.eq_def (D.over fn' whole')]; dsimp only
      split
      · exact .refl _
      · exact (ih.ev _ _).bind fun _ => (ih.mps _ _ _ _).map
    · intro t vs
      rw [@make.eq_def D, @make.eq_def (D.over fn' whole')]; dsimp only
      refine (Le.refl _).bind fun c => ?_
      split
      · exact .refl _
      · exact (ih.evs _ _).bind fun us => Le.ctl (f := fun r => match r with | some (.next _) => some _ | _ => none)
          (g := fun r => match r with | some (.next _) => some _ | _ => none) (ih.sts _ _) rfl fun _ => .refl _
    · intro σ ss
      rw [@stmts.eq_def D, @stmts.eq_def (D.over fn' whole')]; dsimp only
      split
      · exact .refl _
      · rename_i s ss
        refine Le.ctl (f := fun r => match r with | some (.next ρ) => @stmts D n M ρ ss | r => r)
          (g := fun r => match r with | some (.next ρ) => @stmts (D.over fn' whole') n M ρ ss | r => r) (ih.st _ _) rfl fun r => ?_
        cases r with
        | next => exact ih.sts _ _
        | ret => exact .refl _
        | cont => exact .refl _
    · intro σ s
      rw [@stmt.eq_def D, @stmt.eq_def (D.over fn' whole')]; dsimp only
      simp only [over_isOf, over_caseOf]
      split
      · exact (ih.ev _ _).map
      · exact (ih.ev _ _).map
      · exact .refl _
      · exact (ih.ev _ _).map
      · exact .refl _
      · exact ih.sts _ _
      · rename_i ts _ _ _
        refine (ih.ev _ _).bind fun v => ?_
        show Le (if ts.any (@isOf D M v) = true then _ else _) (if ts.any (@isOf D M v) = true then _ else _)
        by_cases e : ts.any (@isOf D M v) = true
        · rw [ite_eq_left e, ite_eq_left e]; exact ih.sts _ _
        · rw [ite_eq_right e, ite_eq_right e]; exact ih.sts _ _
      · refine (ih.ev _ _).bind fun v => ?_
        split; exact ih.sts _ _; exact ih.sts _ _; exact .refl _
      · exact (ih.ev _ _).bind fun _ => (Le.refl _).bind fun _ => ih.sts _ _
      · exact (ih.lp _ _).map
      · exact (ih.ev _ _).map
      all_goals exact .refl _
    · intro σ b
      rw [@loop.eq_def D, @loop.eq_def (D.over fn' whole')]; dsimp only
      refine Le.ctl (f := fun r => match r with | some (.ret v) => some v | some (.next ρ) | some (.cont ρ) => @loop D n M ρ b | none => none)
        (g := fun r => match r with | some (.ret v) => some v | some (.next ρ) | some (.cont ρ) => @loop (D.over fn' whole') n M ρ b | none => none) (ih.sts _ _) rfl fun r => ?_
      cases r with
      | ret => exact .refl _
      | next => exact ih.lp _ _
      | cont => exact ih.lp _ _
    · intro f vs
      rw [@call.eq_def D, @call.eq_def (D.over fn' whole')]; dsimp only
      split
      · exact .refl _
      · split
        · exact .refl _
        · exact Le.ctl (f := fun r => match r with | some (.ret v) => some v | _ => none) (g := fun r => match r with | some (.ret v) => some v | _ => none)
            (ih.sts _ _) rfl fun _ => .refl _
/-- What a call gives, it gives with the runtime's own functions. -/
theorem _root_.Leanto.Backend.Gives.over {f vs v} (h : Gives (@call D · M f vs) v) (hf : ∀ f vs, Le (D.fn (@isOf D M) f vs) (fn' (@isOf D M) f vs)) (hw : ∀ f v vs us, D.parts f v = some vs → (∃ q : Val → Option Val, vs.mapM q = some us) → Le (D.whole f v us) (whole' f v us)) :
    Gives (@call (D.over fn' whole') · M f vs) v :=
  let ⟨n, h⟩ := h; ⟨n, fun m hm => (Dyn.over hf hw m).cl f vs v (h m hm)⟩
end Leanto.Backend.Dyn
