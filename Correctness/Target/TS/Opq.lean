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

theorem seqOf_ok {a : Val} {xs : List Val} {arr : Bool} {p : Program} {s s1 : EvalState}
    (h : runM (seqOf a) p s = .ok ((xs, arr), s1)) :
    ((a = .list xs ∧ arr = false) ∨ (a = .array xs.toArray ∧ arr = true)) ∧ s1 = s := by
  cases a <;> simp only [seqOf] at h <;> first
    | (cases h; simp; done)
    | exact (runM_failWith_ne h).elim

theorem RepL.append {ty : Types} {xs ys : List Val} {txs tys : List TVal}
    (h1 : RepL ty xs txs) (h2 : RepL ty ys tys) : RepL ty (xs ++ ys) (txs ++ tys) := by
  match h1 with
  | .nil => simpa using h2
  | .cons hv h1' => exact RepL.cons hv (RepL.append h1' h2)

theorem hostGood_list_cons (ty : Types) : HostGood ty .list_cons := by
  intro ap p s s' vs ts v hlen hr h
  have h3 := evalPrim_ok _ _ _ _ _ _ _ h
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, vs⟩⟩⟩ <;> simp [opArity] at hlen
  unfold evalPrimArms at h3; dsimp only at h3
  obtain ⟨⟨xs, arr⟩, s1, hx, h4⟩ := runM_bind_inv _ _ _ _ _ _ h3
  have h5 : (Except.ok (seqVal arr (a :: xs), s1) : Res Val) = .ok (v, s') := h4
  have h6 := Except.ok.inj h5
  obtain ⟨hv, hs⟩ := Prod.mk.inj h6
  obtain ⟨hk, -⟩ := seqOf_ok hx
  cases hr with
  | cons ha hr' =>
    cases hr' with
    | cons hb hr'' =>
      cases hr''
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases hb with
        | list hl =>
          rw [← hv]
          refine ⟨.arr (_ :: _), ?_, Rep.list (RepL.cons ha hl)⟩
          simp [hostOf]
      · cases hb with
        | array hl =>
          rw [← hv]
          simp only [seqVal, if_true]
          refine ⟨.arr (_ :: _), ?_, Rep.array (by simpa using RepL.cons ha hl)⟩
          simp [hostOf]

theorem arrayOf_ok {a : Val} {xs : Array Val} {p : Program} {s s1 : EvalState}
    (h : runM (arrayOf a) p s = .ok (xs, s1)) :
    (a = .array xs ∨ (∃ l, a = .list l ∧ xs = l.toArray)) ∧ s1 = s := by
  cases a <;> simp only [arrayOf] at h <;> first
    | (cases h; simp; done)
    | exact (runM_failWith_ne h).elim

theorem hostGood_array_push (ty : Types) : HostGood ty .array_push := by
  intro ap p s s' vs ts v hlen hr h
  have h3 := evalPrim_ok _ _ _ _ _ _ _ h
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, vs⟩⟩⟩ <;> simp [opArity] at hlen
  unfold evalPrimArms at h3; dsimp only at h3
  obtain ⟨xs, s1, hx, h4⟩ := runM_bind_inv _ _ _ _ _ _ h3
  have h5 : (Except.ok (Val.array (xs.push b), s1) : Res Val) = .ok (v, s') := h4
  have h6 := Except.ok.inj h5
  obtain ⟨hv, hs⟩ := Prod.mk.inj h6
  obtain ⟨hk, -⟩ := arrayOf_ok hx
  cases hr with
  | cons ha hr' =>
    cases hr' with
    | cons hb hr'' =>
      cases hr''
      rw [← hv]
      rcases hk with rfl | ⟨l, rfl, rfl⟩
      · cases ha with
        | array hl =>
          refine ⟨.arr (_ ++ [_]), ?_, Rep.array (by simpa using RepL.append hl (RepL.cons hb RepL.nil))⟩
          simp [hostOf]
      · cases ha with
        | list hl =>
          refine ⟨.arr (_ ++ [_]), ?_, Rep.array (by simpa using RepL.append hl (RepL.cons hb RepL.nil))⟩
          simp [hostOf]

theorem RepL.reverse {ty : Types} {xs : List Val} {ts : List TVal}
    (h : RepL ty xs ts) : RepL ty xs.reverse ts.reverse :=
  match h with
  | .nil => .nil
  | .cons hv h' => by
    simpa using RepL.append (RepL.reverse h') (RepL.cons hv RepL.nil)

theorem RepL.chars (ty : Types) : ∀ cs : List Char,
    RepL ty (cs.map .char) (cs.map fun c => .str (String.singleton c))
  | [] => .nil
  | c :: cs => .cons (Rep.char c) (RepL.chars ty cs)

theorem hostGood_char_lt (ty : Types) : HostGood ty .char_lt := by
  intro ap p s s' vs ts v hlen hr h
  have h3 := evalPrim_ok _ _ _ _ _ _ _ h
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, vs⟩⟩⟩ <;> simp [opArity] at hlen
  unfold evalPrimArms at h3; dsimp only at h3
  obtain ⟨x, y, s1, s2, hx, hy, rfl, rfl⟩ := bin_arm h3
  obtain ⟨rfl, rfl⟩ := charOf_ok hx
  obtain ⟨rfl, rfl⟩ := charOf_ok hy
  cases hr with
  | cons ha hr' =>
    cases hr' with
    | cons hb hr'' =>
      cases hr''
      rw [ha.inv_char, hb.inv_char]
      exact ⟨_, by simp [hostOf], Rep.bool _⟩

theorem hostGood_char_le (ty : Types) : HostGood ty .char_le := by
  intro ap p s s' vs ts v hlen hr h
  have h3 := evalPrim_ok _ _ _ _ _ _ _ h
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, vs⟩⟩⟩ <;> simp [opArity] at hlen
  unfold evalPrimArms at h3; dsimp only at h3
  obtain ⟨x, y, s1, s2, hx, hy, rfl, rfl⟩ := bin_arm h3
  obtain ⟨rfl, rfl⟩ := charOf_ok hx
  obtain ⟨rfl, rfl⟩ := charOf_ok hy
  cases hr with
  | cons ha hr' =>
    cases hr' with
    | cons hb hr'' =>
      cases hr''
      rw [ha.inv_char, hb.inv_char]
      exact ⟨_, by simp [hostOf], Rep.bool _⟩

theorem hostGood_string_to_list (ty : Types) : HostGood ty .string_to_list := by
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
      exact ⟨_, by simp [hostOf], Rep.list (RepL.chars ty _)⟩

theorem hostGood_list_reverse (ty : Types) : HostGood ty .list_reverse := by
  intro ap p s s' vs ts v hlen hr h
  have h3 := evalPrim_ok _ _ _ _ _ _ _ h
  rcases vs with _ | ⟨a, _ | ⟨b, vs⟩⟩ <;> simp [opArity] at hlen
  unfold evalPrimArms at h3; dsimp only at h3
  obtain ⟨⟨xs, arr⟩, s1, hx, h4⟩ := runM_bind_inv _ _ _ _ _ _ h3
  have h5 : (Except.ok (seqVal arr xs.reverse, s1) : Res Val) = .ok (v, s') := h4
  obtain ⟨hv, hs⟩ := Prod.mk.inj (Except.ok.inj h5)
  obtain ⟨hk, -⟩ := seqOf_ok hx
  cases hr with
  | cons ha hr' =>
    cases hr' with
    | nil =>
      rw [← hv]
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases ha with
        | list hl =>
          exact ⟨.arr _, by simp [hostOf], Rep.list hl.reverse⟩
      · cases ha with
        | array hl =>
          simp only [seqVal, if_true]
          exact ⟨.arr _, by simp [hostOf], Rep.array hl.reverse⟩

theorem hostGood_list_head_d (ty : Types) : HostGood ty .list_head_d := by
  intro ap p s s' vs ts v hlen hr h
  have h3 := evalPrim_ok _ _ _ _ _ _ _ h
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, vs⟩⟩⟩ <;> simp [opArity] at hlen
  unfold evalPrimArms at h3; dsimp only at h3
  obtain ⟨⟨xs, arr⟩, s1, hx, h4⟩ := runM_bind_inv _ _ _ _ _ _ h3
  have h5 : (Except.ok (xs.headD b, s1) : Res Val) = .ok (v, s') := h4
  obtain ⟨hv, hs⟩ := Prod.mk.inj (Except.ok.inj h5)
  obtain ⟨hk, -⟩ := seqOf_ok hx
  cases hr with
  | cons ha hr' =>
    cases hr' with
    | cons hb hr'' =>
      cases hr''
      rw [← hv]
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases ha with
        | list hl =>
          cases hl with
          | nil => exact ⟨_, by simp [hostOf], hb⟩
          | cons h1 h2 => exact ⟨_, by simp [hostOf], h1⟩
      · cases ha with
        | array hl =>
          change RepL ty xs _ at hl
          cases hl with
          | nil => exact ⟨_, by simp [hostOf], hb⟩
          | cons h1 h2 => exact ⟨_, by simp [hostOf], h1⟩

theorem RepL.nats (ty : Types) : ∀ l : List Nat,
    RepL ty (l.map .nat) (l.map fun (i : Nat) => TVal.big (i : Int))
  | [] => .nil
  | n :: l => .cons (Rep.nat n) (RepL.nats ty l)

theorem RepL.strs (ty : Types) : ∀ l : List String,
    RepL ty (l.map .str) (l.map .str)
  | [] => .nil
  | n :: l => .cons (Rep.str n) (RepL.strs ty l)

theorem hostGood_list_range (ty : Types) : HostGood ty .list_range := by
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
      exact ⟨_, by simp [hostOf], Rep.list (RepL.nats ty _)⟩

theorem hostGood_string_lt (ty : Types) : HostGood ty .string_lt := by
  intro ap p s s' vs ts v hlen hr h
  have h3 := evalPrim_ok _ _ _ _ _ _ _ h
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, vs⟩⟩⟩ <;> simp [opArity] at hlen
  unfold evalPrimArms at h3; dsimp only at h3
  obtain ⟨x, y, s1, s2, hx, hy, rfl, rfl⟩ := bin_arm h3
  obtain ⟨rfl, rfl⟩ := strOf_ok hx
  obtain ⟨rfl, rfl⟩ := strOf_ok hy
  cases hr with
  | cons ha hr' =>
    cases hr' with
    | cons hb hr'' =>
      cases hr''
      rw [ha.inv_str, hb.inv_str]
      exact ⟨_, by simp [hostOf], Rep.bool _⟩

theorem hostGood_string_split_on (ty : Types) : HostGood ty .string_split_on := by
  intro ap p s s' vs ts v hlen hr h
  have h3 := evalPrim_ok _ _ _ _ _ _ _ h
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, vs⟩⟩⟩ <;> simp [opArity] at hlen
  unfold evalPrimArms at h3; dsimp only at h3
  obtain ⟨x, y, s1, s2, hx, hy, rfl, rfl⟩ := bin_arm h3
  obtain ⟨rfl, rfl⟩ := strOf_ok hx
  obtain ⟨rfl, rfl⟩ := strOf_ok hy
  cases hr with
  | cons ha hr' =>
    cases hr' with
    | cons hb hr'' =>
      cases hr''
      rw [ha.inv_str, hb.inv_str]
      exact ⟨_, by simp [hostOf], Rep.list (RepL.strs ty _)⟩

theorem hostGood_string_get (ty : Types) : HostGood ty .string_get := by
  intro ap p s s' vs ts v hlen hr h
  have h3 := evalPrim_ok _ _ _ _ _ _ _ h
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, vs⟩⟩⟩ <;> simp [opArity] at hlen
  unfold evalPrimArms at h3; dsimp only at h3
  obtain ⟨x, y, s1, s2, hx, hy, rfl, rfl⟩ := bin_arm h3
  obtain ⟨rfl, rfl⟩ := strOf_ok hx
  obtain ⟨rfl, rfl⟩ := natOf_ok hy
  cases hr with
  | cons ha hr' =>
    cases hr' with
    | cons hb hr'' =>
      cases hr''
      rw [ha.inv_str, hb.inv_nat]
      exact ⟨_, by simp [hostOf, posOf], Rep.char _⟩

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
    | exact hostGood_char_to_nat ty | exact hostGood_list_cons ty | exact hostGood_array_push ty
    | exact hostGood_char_lt ty | exact hostGood_char_le ty | exact hostGood_string_to_list ty
    | exact hostGood_list_reverse ty | exact hostGood_list_head_d ty
    | exact hostGood_list_range ty | exact hostGood_string_lt ty
    | exact hostGood_string_split_on ty | exact hostGood_string_get ty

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
