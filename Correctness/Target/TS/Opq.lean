import Correctness.Target.TS.Calls

/-!
# The host models proved to represent their primitives (proofs-0.8, link 3)

`HostGood ty op` (`Sim.lean`): on represented arguments, if the IR primitive `op` returns
`v`, the host model `hostOf op` (`Host.lean`) returns a value that represents `v`. Proved here
for the primitives of `provenOps` (`Stmt.lean`); a function that uses only those is covered
outright. A function that uses another primitive of `opqOps` is covered under the hypothesis
`HostGood ty op` for it, which `Covered` carries.
-/

namespace Correctness.Target.TS

open Leanto.IR Leanto.IR.Eval Correctness.Eval
open Lean (Name)
open Leanto.Backend.TS.Ast Leanto.Backend.TS.Lower

theorem charOf_ok {a : Val} {c : Char} {p : Program} {s s1 : EvalState}
    (h : runM (charOf a) p s = .ok (c, s1)) : a = .char c ∧ s1 = s := by
  cases a <;> simp only [charOf] at h <;> first
    | (cases h; exact ⟨rfl, rfl⟩)
    | exact (runM_failWith_ne h).elim

theorem hostGood_nat_repr (ty : Types) : HostGood ty .nat_repr := by
  intro ap p s s' vs ts v hlen hr h
  have h3 := evalPrim_ok _ _ _ _ _ _ _ h
  rcases vs with _ | ⟨a, _ | ⟨b, vs⟩⟩ <;> simp [opArity] at hlen
  unfold evalPrimArms at h3; dsimp only at h3
  obtain ⟨x, s1, hx, rfl, rfl⟩ := un_arm h3
  obtain ⟨rfl, rfl⟩ := natOf_ok hx
  cases hr with
  | cons ha hr' =>
    cases hr' with
    | nil =>
      rw [ha.inv_nat]
      exact ⟨_, by simp [hostOf, Int.repr], Rep.str _⟩

theorem hostGood_int_repr (ty : Types) : HostGood ty .int_repr := by
  intro ap p s s' vs ts v hlen hr h
  have h3 := evalPrim_ok _ _ _ _ _ _ _ h
  rcases vs with _ | ⟨a, _ | ⟨b, vs⟩⟩ <;> simp [opArity] at hlen
  unfold evalPrimArms at h3; dsimp only at h3
  obtain ⟨x, s1, hx, rfl, rfl⟩ := un_arm h3
  obtain ⟨ha, rfl⟩ := intOf_ok hx
  cases hr with
  | cons hr0 hr' =>
    cases hr' with
    | nil =>
      rw [hr0.big_of_intV ha]
      exact ⟨_, by simp [hostOf, Int.repr], Rep.str _⟩

theorem hostGood_int_neg (ty : Types) : HostGood ty .int_neg := by
  intro ap p s s' vs ts v hlen hr h
  have h3 := evalPrim_ok _ _ _ _ _ _ _ h
  rcases vs with _ | ⟨a, _ | ⟨b, vs⟩⟩ <;> simp [opArity] at hlen
  unfold evalPrimArms at h3; dsimp only at h3
  obtain ⟨x, s1, hx, rfl, rfl⟩ := un_arm h3
  obtain ⟨ha, rfl⟩ := intOf_ok hx
  cases hr with
  | cons hr0 hr' =>
    cases hr' with
    | nil =>
      rw [hr0.big_of_intV ha]
      exact ⟨.big (Int.neg x), by rfl, Rep.int _⟩

theorem hostGood_nat_max (ty : Types) : HostGood ty .nat_max := by
  intro ap p s s' vs ts v hlen hr h
  have h3 := evalPrim_ok _ _ _ _ _ _ _ h
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, vs⟩⟩⟩ <;> simp [opArity] at hlen
  unfold evalPrimArms at h3; dsimp only at h3
  obtain ⟨x, y, s1, s2, hx, hy, rfl, rfl⟩ := bin_arm h3
  obtain ⟨rfl, rfl⟩ := natOf_ok hx
  obtain ⟨rfl, rfl⟩ := natOf_ok hy
  cases hr with
  | cons ha hr' =>
    cases hr' with
    | cons hb hr'' =>
      cases hr''
      rw [ha.inv_nat, hb.inv_nat]
      refine ⟨.big ((Nat.max x y : Nat) : Int), by simp [hostOf, Nat.max_def, Int.max_def]; split <;> omega, Rep.nat _⟩

theorem hostGood_nat_min (ty : Types) : HostGood ty .nat_min := by
  intro ap p s s' vs ts v hlen hr h
  have h3 := evalPrim_ok _ _ _ _ _ _ _ h
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, vs⟩⟩⟩ <;> simp [opArity] at hlen
  unfold evalPrimArms at h3; dsimp only at h3
  obtain ⟨x, y, s1, s2, hx, hy, rfl, rfl⟩ := bin_arm h3
  obtain ⟨rfl, rfl⟩ := natOf_ok hx
  obtain ⟨rfl, rfl⟩ := natOf_ok hy
  cases hr with
  | cons ha hr' =>
    cases hr' with
    | cons hb hr'' =>
      cases hr''
      rw [ha.inv_nat, hb.inv_nat]
      refine ⟨.big ((Nat.min x y : Nat) : Int), by simp [hostOf, Nat.min_def, Int.min_def]; split <;> omega, Rep.nat _⟩

theorem hostGood_string_length (ty : Types) : HostGood ty .string_length := by
  intro ap p s s' vs ts v hlen hr h
  have h3 := evalPrim_ok _ _ _ _ _ _ _ h
  rcases vs with _ | ⟨a, _ | ⟨b, vs⟩⟩ <;> simp [opArity] at hlen
  unfold evalPrimArms at h3; dsimp only at h3
  obtain ⟨x, s1, hx, rfl, rfl⟩ := un_arm h3
  obtain ⟨rfl, rfl⟩ := strOf_ok hx
  cases hr with
  | cons ha hr' =>
    cases hr' with
    | nil =>
      rw [ha.inv_str]
      exact ⟨_, by simp [hostOf], Rep.nat _⟩

theorem hostGood_string_utf8_size (ty : Types) : HostGood ty .string_utf8_size := by
  intro ap p s s' vs ts v hlen hr h
  have h3 := evalPrim_ok _ _ _ _ _ _ _ h
  rcases vs with _ | ⟨a, _ | ⟨b, vs⟩⟩ <;> simp [opArity] at hlen
  unfold evalPrimArms at h3; dsimp only at h3
  obtain ⟨x, s1, hx, rfl, rfl⟩ := un_arm h3
  obtain ⟨rfl, rfl⟩ := strOf_ok hx
  cases hr with
  | cons ha hr' =>
    cases hr' with
    | nil =>
      rw [ha.inv_str]
      exact ⟨_, by simp [hostOf], Rep.nat _⟩

theorem Rep.inv_char {ty : Types} {c : Char} {t : TVal} (h : Rep ty (.char c) t) :
    t = .str (String.singleton c) := by
  cases h; rfl

theorem hostGood_string_singleton (ty : Types) : HostGood ty .string_singleton := by
  intro ap p s s' vs ts v hlen hr h
  have h3 := evalPrim_ok _ _ _ _ _ _ _ h
  rcases vs with _ | ⟨a, _ | ⟨b, vs⟩⟩ <;> simp [opArity] at hlen
  unfold evalPrimArms at h3; dsimp only at h3
  obtain ⟨x, s1, hx, rfl, rfl⟩ := un_arm h3
  obtain ⟨rfl, rfl⟩ := charOf_ok hx
  cases hr with
  | cons ha hr' =>
    cases hr' with
    | nil =>
      rw [ha.inv_char]
      exact ⟨_, by simp [hostOf], Rep.str _⟩

theorem hostGood_string_push (ty : Types) : HostGood ty .string_push := by
  intro ap p s s' vs ts v hlen hr h
  have h3 := evalPrim_ok _ _ _ _ _ _ _ h
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, vs⟩⟩⟩ <;> simp [opArity] at hlen
  unfold evalPrimArms at h3; dsimp only at h3
  obtain ⟨x, y, s1, s2, hx, hy, rfl, rfl⟩ := bin_arm h3
  obtain ⟨rfl, rfl⟩ := strOf_ok hx
  obtain ⟨rfl, rfl⟩ := charOf_ok hy
  cases hr with
  | cons ha hr' =>
    cases hr' with
    | cons hb hr'' =>
      cases hr''
      rw [ha.inv_str, hb.inv_char]
      exact ⟨.str (x ++ String.singleton y), by simp only [hostOf], by rw [← String.push_eq_append]; exact Rep.str _⟩

theorem hostGood_char_of_nat (ty : Types) : HostGood ty .char_of_nat := by
  intro ap p s s' vs ts v hlen hr h
  have h3 := evalPrim_ok _ _ _ _ _ _ _ h
  rcases vs with _ | ⟨a, _ | ⟨b, vs⟩⟩ <;> simp [opArity] at hlen
  unfold evalPrimArms at h3; dsimp only at h3
  obtain ⟨x, s1, hx, rfl, rfl⟩ := un_arm h3
  obtain ⟨rfl, rfl⟩ := natOf_ok hx
  cases hr with
  | cons ha hr' =>
    cases hr' with
    | nil =>
      rw [ha.inv_nat]
      exact ⟨_, by simp [hostOf], Rep.char _⟩

theorem hostGood_char_to_nat (ty : Types) : HostGood ty .char_to_nat := by
  intro ap p s s' vs ts v hlen hr h
  have h3 := evalPrim_ok _ _ _ _ _ _ _ h
  rcases vs with _ | ⟨a, _ | ⟨b, vs⟩⟩ <;> simp [opArity] at hlen
  unfold evalPrimArms at h3; dsimp only at h3
  obtain ⟨x, s1, hx, rfl, rfl⟩ := un_arm h3
  obtain ⟨rfl, rfl⟩ := charOf_ok hx
  cases hr with
  | cons ha hr' =>
    cases hr' with
    | nil =>
      rw [ha.inv_char]
      exact ⟨_, by simp [hostOf], Rep.nat _⟩

/-- The primitives of `provenOps` are represented by their host model. -/
theorem hostGood_proven (ty : Types) {op : Prim} (h : provenOps.any (· == op) = true) :
    HostGood ty op := by
  cases op <;> first
    | (exfalso; cases h; done)
    | (exfalso; revert h; simp [provenOps]; done)
    | exact hostGood_nat_repr ty | exact hostGood_int_repr ty | exact hostGood_int_neg ty
    | exact hostGood_nat_max ty | exact hostGood_nat_min ty | exact hostGood_string_length ty
    | exact hostGood_string_utf8_size ty | exact hostGood_string_singleton ty
    | exact hostGood_string_push ty | exact hostGood_char_of_nat ty
    | exact hostGood_char_to_nat ty

/-- **Link 3, TypeScript, outright.** `sim_call` for the functions that use no primitive of
`opqOps` outside `provenOps`: no hypothesis about the host. -/
theorem sim_call_outright {ty : Types} {tp : TProg} {p : Program} {okB : Name → Bool}
    (hS : CoveredFns ty tp p okB)
    (hP : ∀ op, OpqOp op → okB (opName op) = true → provenOps.any (· == op) = true)
    {f : Name} (hf : okB f = true)
    {args : List Val} {targs : List TVal} (hr : RepL ty args targs) {fuel : Nat} {v : Val}
    (h : evalCall p f args fuel = .ok v) :
    ∃ n tv, tsCall tp n f targs = some tv ∧ Rep ty v tv :=
  sim_call ⟨hS, fun op hop hok => hostGood_proven ty (hP op hop hok)⟩ hf hr h

end Correctness.Target.TS

#print axioms Correctness.Target.TS.sim_call_outright
