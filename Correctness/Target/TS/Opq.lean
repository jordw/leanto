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

theorem seqOf_rep {ty : Types} {a : Val} {xs : List Val} {arr : Bool} {p : Program}
    {s s1 : EvalState} (h : runM (seqOf a) p s = .ok ((xs, arr), s1)) {t : TVal} (ht : Rep ty a t) :
    ∃ ts, seqT t = some (ts, arr) ∧ RepL ty xs ts := by
  obtain ⟨hk, -⟩ := seqOf_ok h
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ht.seq (l := xs) (arr := false) rfl
  · exact ht.seq (l := xs) (arr := true) (by simp [Leanto.IR.Eval.seqVal])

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
  obtain ⟨hv, -⟩ := Prod.mk.inj (Except.ok.inj h5)
  rcases hr with _ | @⟨_, ta, _, _, ha, hr1⟩
  rcases hr1 with _ | @⟨_, tb, _, _, hb, hr2⟩
  cases hr2
  obtain ⟨tl, hq, hl⟩ := seqOf_rep hx hb
  rw [← hv]
  exact ⟨_, by simp [hostOf, hq], Rep.seqVal (RepL.cons ha hl) arr⟩

theorem arrayOf_ok {a : Val} {xs : Array Val} {p : Program} {s s1 : EvalState}
    (h : runM (arrayOf a) p s = .ok (xs, s1)) :
    (a = .array xs ∨ (∃ l, a = .list l ∧ xs = l.toArray)) ∧ s1 = s := by
  cases a <;> simp only [arrayOf] at h <;> first
    | (cases h; simp; done)
    | exact (runM_failWith_ne h).elim

theorem arrayOf_rep {ty : Types} {a : Val} {xs : Array Val} {p : Program} {s s1 : EvalState}
    (h : runM (arrayOf a) p s = .ok (xs, s1)) {t : TVal} (ht : Rep ty a t) :
    ∃ ts b, seqT t = some (ts, b) ∧ RepL ty xs.toList ts := by
  obtain ⟨hk, -⟩ := arrayOf_ok h
  rcases hk with rfl | ⟨l, rfl, rfl⟩
  · obtain ⟨ts, h1, h2⟩ := ht.seq (l := xs.toList) (arr := true) (by simp [Leanto.IR.Eval.seqVal])
    exact ⟨ts, true, h1, h2⟩
  · obtain ⟨ts, h1, h2⟩ := ht.seq (l := l) (arr := false) rfl
    exact ⟨ts, false, h1, by simpa using h2⟩

theorem hostGood_array_push (ty : Types) : HostGood ty .array_push := by
  intro ap p s s' vs ts v hlen hr h
  have h3 := evalPrim_ok _ _ _ _ _ _ _ h
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, vs⟩⟩⟩ <;> simp [opArity] at hlen
  unfold evalPrimArms at h3; dsimp only at h3
  obtain ⟨xs, s1, hx, h4⟩ := runM_bind_inv _ _ _ _ _ _ h3
  have h5 : (Except.ok (Val.array (xs.push b), s1) : Res Val) = .ok (v, s') := h4
  obtain ⟨hv, -⟩ := Prod.mk.inj (Except.ok.inj h5)
  rcases hr with _ | @⟨_, ta, _, _, ha, hr1⟩
  rcases hr1 with _ | @⟨_, tb, _, _, hb, hr2⟩
  cases hr2
  obtain ⟨tl, k, hq, hl⟩ := arrayOf_rep hx ha
  rw [← hv]
  exact ⟨.arr (tl ++ [tb]), by simp [hostOf, hq],
    Rep.array (by simpa using RepL.append hl (RepL.cons hb RepL.nil))⟩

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
  obtain ⟨hv, -⟩ := Prod.mk.inj (Except.ok.inj h5)
  rcases hr with _ | @⟨_, ta, _, _, ha, hr1⟩
  cases hr1
  obtain ⟨tl, hq, hl⟩ := seqOf_rep hx ha
  rw [← hv]
  exact ⟨_, by simp [hostOf, hq], Rep.seqVal hl.reverse arr⟩

theorem hostGood_list_head_d (ty : Types) : HostGood ty .list_head_d := by
  intro ap p s s' vs ts v hlen hr h
  have h3 := evalPrim_ok _ _ _ _ _ _ _ h
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, vs⟩⟩⟩ <;> simp [opArity] at hlen
  unfold evalPrimArms at h3; dsimp only at h3
  obtain ⟨⟨xs, arr⟩, s1, hx, h4⟩ := runM_bind_inv _ _ _ _ _ _ h3
  have h5 : (Except.ok (xs.headD b, s1) : Res Val) = .ok (v, s') := h4
  obtain ⟨hv, -⟩ := Prod.mk.inj (Except.ok.inj h5)
  rcases hr with _ | @⟨_, ta, _, _, ha, hr1⟩
  rcases hr1 with _ | @⟨_, tb, _, _, hb, hr2⟩
  cases hr2
  obtain ⟨tl, hq, hl⟩ := seqOf_rep hx ha
  rw [← hv]
  cases hl with
  | nil => exact ⟨_, by simp [hostOf, hq], hb⟩
  | cons h1 _ => exact ⟨_, by simp [hostOf, hq], h1⟩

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

theorem hostGood_string_extract (ty : Types) : HostGood ty .string_extract := by
  intro ap p s s' vs ts v hlen hr h
  have h3 := evalPrim_ok _ _ _ _ _ _ _ h
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, vs⟩⟩⟩⟩ <;> simp [opArity] at hlen
  unfold evalPrimArms at h3; dsimp only at h3
  obtain ⟨x, s1, hx, h4⟩ := runM_bind_inv _ _ _ _ _ _ h3
  obtain ⟨y, s2, hy, h5⟩ := runM_bind_inv _ _ _ _ _ _ h4
  obtain ⟨z, s3, hz, h6⟩ := runM_bind_inv _ _ _ _ _ _ h5
  have h7 : (Except.ok (_, s3) : Res Val) = .ok (v, s') := h6
  obtain ⟨hv, hs⟩ := Prod.mk.inj (Except.ok.inj h7)
  obtain ⟨rfl, -⟩ := strOf_ok hx
  obtain ⟨rfl, -⟩ := natOf_ok hy
  obtain ⟨rfl, -⟩ := natOf_ok hz
  cases hr with
  | cons ha hr1 =>
    cases hr1 with
    | cons hb hr2 =>
      cases hr2 with
      | cons hc hr3 =>
        cases hr3
        rw [← hv, ha.inv_str, hb.inv_nat, hc.inv_nat]
        exact ⟨_, by simp [hostOf, posOf], Rep.str _⟩

theorem mapM_strOf {p : Program} : ∀ (xs : List Val) {s s1 : EvalState} {ss : List String},
    runM (xs.mapM strOf) p s = .ok (ss, s1) → xs = ss.map .str := by
  intro xs
  induction xs with
  | nil =>
    intro s s1 ss h
    simp only [List.mapM_nil] at h
    obtain ⟨rfl, -⟩ := runM_pure_ok h
    rfl
  | cons x xs ih =>
    intro s s1 ss h
    simp only [List.mapM_cons] at h
    obtain ⟨a, t1, ha, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    obtain ⟨bs, t2, hb, h3⟩ := runM_bind_inv _ _ _ _ _ _ h2
    obtain ⟨rfl, -⟩ := runM_pure_ok h3
    obtain ⟨rfl, -⟩ := strOf_ok ha
    simp [ih hb]

theorem listOf_ok {a : Val} {xs : List Val} {p : Program} {s s1 : EvalState}
    (h : runM (listOf a) p s = .ok (xs, s1)) :
    (a = .list xs ∨ a = .array xs.toArray) ∧ s1 = s := by
  cases a <;> simp only [listOf] at h <;> first
    | (cases h; simp; done)
    | exact (runM_failWith_ne h).elim

theorem listOf_rep {ty : Types} {a : Val} {xs : List Val} {p : Program} {s s1 : EvalState}
    (h : runM (listOf a) p s = .ok (xs, s1)) {t : TVal} (ht : Rep ty a t) :
    ∃ ts b, seqT t = some (ts, b) ∧ RepL ty xs ts := by
  obtain ⟨hk, -⟩ := listOf_ok h
  rcases hk with rfl | rfl
  · obtain ⟨ts, h1, h2⟩ := ht.seq (l := xs) (arr := false) rfl
    exact ⟨ts, false, h1, h2⟩
  · obtain ⟨ts, h1, h2⟩ := ht.seq (l := xs) (arr := true) (by simp [Leanto.IR.Eval.seqVal])
    exact ⟨ts, true, h1, h2⟩

theorem mapM_charOf {p : Program} : ∀ (xs : List Val) {s s1 : EvalState} {cs : List Char},
    runM (xs.mapM charOf) p s = .ok (cs, s1) → xs = cs.map .char := by
  intro xs
  induction xs with
  | nil =>
    intro s s1 cs h
    simp only [List.mapM_nil] at h
    obtain ⟨rfl, -⟩ := runM_pure_ok h
    rfl
  | cons x xs ih =>
    intro s s1 cs h
    simp only [List.mapM_cons] at h
    obtain ⟨a, t1, ha, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
    obtain ⟨bs, t2, hb, h3⟩ := runM_bind_inv _ _ _ _ _ _ h2
    obtain ⟨rfl, -⟩ := runM_pure_ok h3
    obtain ⟨rfl, -⟩ := charOf_ok ha
    simp [ih hb]

theorem strsOfT_strs {ty : Types} : ∀ {ss : List String} {ts : List TVal},
    RepL ty (ss.map .str) ts → strsOfT ts = some ss
  | [], _, h => by cases h; rfl
  | s :: ss, _, h => by
    cases h with
    | cons h1 h2 => cases h1; simp [strsOfT, strsOfT_strs h2]

theorem strsOfT_chars {ty : Types} : ∀ {cs : List Char} {ts : List TVal},
    RepL ty (cs.map .char) ts → strsOfT ts = some (cs.map String.singleton)
  | [], _, h => by cases h; rfl
  | c :: cs, _, h => by
    cases h with
    | cons h1 h2 => cases h1; simp [strsOfT, strsOfT_chars h2]

theorem join_singletons : ∀ cs : List Char, String.join (cs.map String.singleton) = String.ofList cs
  | [] => rfl
  | c :: cs => by
    simp only [List.map_cons, String.join_cons, join_singletons cs]
    first | simp | (apply String.ext; simp) | (apply String.toList_injective; simp)

theorem hostGood_string_of_list (ty : Types) : HostGood ty .string_of_list := by
  intro ap p s s' vs ts v hlen hr h
  have h3 := evalPrim_ok _ _ _ _ _ _ _ h
  rcases vs with _ | ⟨a, _ | ⟨b, vs⟩⟩ <;> simp [opArity] at hlen
  unfold evalPrimArms at h3; dsimp only at h3
  obtain ⟨xs, s1, hx, h4⟩ := runM_bind_inv _ _ _ _ _ _ h3
  obtain ⟨cs, s2, hc, h5⟩ := runM_bind_inv _ _ _ _ _ _ h4
  obtain ⟨hv, -⟩ := Prod.mk.inj (Except.ok.inj (show (Except.ok (_, s2) : Res Val) = .ok (v, s') from h5))
  rcases hr with _ | @⟨_, ta, _, _, ha, hr1⟩
  cases hr1
  obtain ⟨tl, k, hq, hl⟩ := listOf_rep hx ha
  have hxs := mapM_charOf _ hc
  subst hxs
  rw [← hv]
  exact ⟨_, by simp [hostOf, hq, strsOfT_chars hl, join_singletons], Rep.str _⟩

theorem hostGood_string_intercalate (ty : Types) : HostGood ty .string_intercalate := by
  intro ap p s s' vs ts v hlen hr h
  have h3 := evalPrim_ok _ _ _ _ _ _ _ h
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, vs⟩⟩⟩ <;> simp [opArity] at hlen
  unfold evalPrimArms at h3; dsimp only at h3
  obtain ⟨xs, s1, hx, h4⟩ := runM_bind_inv _ _ _ _ _ _ h3
  obtain ⟨ss, s2, hm, h5⟩ := runM_bind_inv _ _ _ _ _ _ h4
  obtain ⟨sep, s3, hsep, h6⟩ := runM_bind_inv _ _ _ _ _ _ h5
  obtain ⟨hv, -⟩ := Prod.mk.inj (Except.ok.inj (show (Except.ok (_, s3) : Res Val) = .ok (v, s') from h6))
  obtain ⟨rfl, -⟩ := strOf_ok hsep
  rcases hr with _ | @⟨_, ta, _, _, ha, hr1⟩
  rcases hr1 with _ | @⟨_, tb, _, _, hb, hr2⟩
  cases hr2
  obtain ⟨tl, k, hq, hl⟩ := listOf_rep hx hb
  have hxs := mapM_strOf _ hm
  subst hxs
  rw [← hv, ha.inv_str]
  exact ⟨_, by simp [hostOf, hq, strsOfT_strs hl], Rep.str _⟩

theorem RepL.set {ty : Types} {v : Val} {t : TVal} (hv : Rep ty v t) :
    ∀ {xs : List Val} {ts : List TVal}, RepL ty xs ts → ∀ k : Nat,
      RepL ty (xs.set k v) (ts.set k t)
  | _, _, .nil, _ => .nil
  | _, _, .cons _ h2, 0 => .cons hv h2
  | _, _, .cons h1 h2, k + 1 => .cons h1 (RepL.set hv h2 k)

theorem RepL.getD {ty : Types} {d : Val} {td : TVal} (hd : Rep ty d td) :
    ∀ {xs : List Val} {ts : List TVal}, RepL ty xs ts → ∀ k : Nat,
      Rep ty (xs[k]?.getD d) (ts[k]?.getD td)
  | _, _, .nil, _ => by simpa using hd
  | _, _, .cons h1 h2, 0 => by simpa using h1
  | _, _, .cons h1 h2, k + 1 => by simpa using RepL.getD hd h2 k

theorem hostGood_array_get_d (ty : Types) : HostGood ty .array_get_d := by
  intro ap p s s' vs ts v hlen hr h
  have h3 := evalPrim_ok _ _ _ _ _ _ _ h
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, vs⟩⟩⟩⟩ <;> simp [opArity] at hlen
  unfold evalPrimArms at h3; dsimp only at h3
  obtain ⟨xs, s1, hx, h4⟩ := runM_bind_inv _ _ _ _ _ _ h3
  obtain ⟨k, s2, hk, h5⟩ := runM_bind_inv _ _ _ _ _ _ h4
  obtain ⟨hv, -⟩ := Prod.mk.inj (Except.ok.inj (show (Except.ok (_, s2) : Res Val) = .ok (v, s') from h5))
  obtain ⟨rfl, -⟩ := natOf_ok hk
  rcases hr with _ | @⟨_, ta, _, _, ha, hr1⟩
  rcases hr1 with _ | @⟨_, tb, _, _, hb, hr2⟩
  rcases hr2 with _ | @⟨_, tc, _, _, hc, hr3⟩
  cases hr3
  obtain ⟨tl, q, hq, hl⟩ := arrayOf_rep hx ha
  rw [← hv, hb.inv_nat]
  exact ⟨tl[k]?.getD tc, by simp [hostOf, hq], by simpa using RepL.getD hc hl k⟩

theorem hostGood_array_set (ty : Types) : HostGood ty .array_set := by
  intro ap p s s' vs ts v hlen hr h
  have h3 := evalPrim_ok _ _ _ _ _ _ _ h
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, vs⟩⟩⟩⟩ <;> simp [opArity] at hlen
  unfold evalPrimArms at h3; dsimp only at h3
  obtain ⟨xs, s1, hx, h4⟩ := runM_bind_inv _ _ _ _ _ _ h3
  obtain ⟨k, s2, hk, h5⟩ := runM_bind_inv _ _ _ _ _ _ h4
  obtain ⟨hv, -⟩ := Prod.mk.inj (Except.ok.inj (show (Except.ok (_, s2) : Res Val) = .ok (v, s') from h5))
  obtain ⟨rfl, -⟩ := natOf_ok hk
  rcases hr with _ | @⟨_, ta, _, _, ha, hr1⟩
  rcases hr1 with _ | @⟨_, tb, _, _, hb, hr2⟩
  rcases hr2 with _ | @⟨_, tc, _, _, hc, hr3⟩
  cases hr3
  obtain ⟨tl, q, hq, hl⟩ := arrayOf_rep hx ha
  rw [← hv, hb.inv_nat]
  have hr := RepL.set hc hl k
  refine ⟨.arr (tl.set k tc), by simp [hostOf, hq], Rep.array ?_⟩
  by_cases hk : k < xs.size
  · simpa [Array.set!, Array.setIfInBounds, hk] using hr
  · have hle : tl.length ≤ k := by
      have := hl.length_eq
      simp at this; omega
    simp only [Array.set!, Array.setIfInBounds, hk, dite_false, ite_false]
    rw [List.set_eq_of_length_le hle]; exact hl

theorem hostGood_list_append (ty : Types) : HostGood ty .list_append := by
  intro ap p s s' vs ts v hlen hr h
  have h3 := evalPrim_ok _ _ _ _ _ _ _ h
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, vs⟩⟩⟩ <;> simp [opArity] at hlen
  unfold evalPrimArms at h3; dsimp only at h3
  obtain ⟨⟨xs, a1⟩, s1, hx, h4⟩ := runM_bind_inv _ _ _ _ _ _ h3
  obtain ⟨⟨ys, a2⟩, s2, hy, h5⟩ := runM_bind_inv _ _ _ _ _ _ h4
  obtain ⟨hv, -⟩ := Prod.mk.inj (Except.ok.inj (show (Except.ok (_, s2) : Res Val) = .ok (v, s') from h5))
  rcases hr with _ | @⟨_, ta, _, _, ha, hr1⟩
  rcases hr1 with _ | @⟨_, tb, _, _, hb, hr2⟩
  cases hr2
  obtain ⟨t1, hq1, hl1⟩ := seqOf_rep hx ha
  obtain ⟨t2, hq2, hl2⟩ := seqOf_rep hy hb
  rw [← hv]
  exact ⟨_, by simp [hostOf, hq1, hq2], Rep.seqVal (RepL.append hl1 hl2) (a1 && a2)⟩

theorem RepL.replicate {ty : Types} {a : Val} {t : TVal} (h : Rep ty a t) :
    ∀ n : Nat, RepL ty (List.replicate n a) (List.replicate n t)
  | 0 => .nil
  | n + 1 => .cons h (RepL.replicate h n)

theorem hostGood_list_replicate (ty : Types) : HostGood ty .list_replicate := by
  intro ap p s s' vs ts v hlen hr h
  have h3 := evalPrim_ok _ _ _ _ _ _ _ h
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, vs⟩⟩⟩ <;> simp [opArity] at hlen
  unfold evalPrimArms at h3; dsimp only at h3
  obtain ⟨k, s1, hk, h4⟩ := runM_bind_inv _ _ _ _ _ _ h3
  obtain ⟨hv, hs⟩ := Prod.mk.inj (Except.ok.inj (show (Except.ok (_, s1) : Res Val) = .ok (v, s') from h4))
  obtain ⟨rfl, -⟩ := natOf_ok hk
  rcases hr with _ | @⟨_, ta, _, _, ha, hr1⟩
  rcases hr1 with _ | @⟨_, tb, _, _, hb, hr2⟩
  cases hr2
  rw [← hv, ha.inv_nat]
  exact ⟨chainOf (List.replicate k tb), by simp [hostOf], Rep.list (RepL.replicate hb k)⟩

theorem hostGood_panic_unless (ty : Types) : HostGood ty .panic_unless := by
  intro ap p s s' vs ts v hlen hr h
  have h3 := evalPrim_ok _ _ _ _ _ _ _ h
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, vs⟩⟩⟩⟩ <;> simp [opArity] at hlen
  unfold evalPrimArms at h3; dsimp only at h3
  obtain ⟨k, s1, hk, h4⟩ := runM_bind_inv _ _ _ _ _ _ h3
  obtain ⟨hv, hs⟩ := Prod.mk.inj (Except.ok.inj (show (Except.ok (_, s1) : Res Val) = .ok (v, s') from h4))
  rcases hr with _ | @⟨_, ta, _, _, ha, hr1⟩
  rcases hr1 with _ | @⟨_, tb, _, _, hb, hr2⟩
  rcases hr2 with _ | @⟨_, tc, _, _, hc, hr3⟩
  cases hr3
  rw [← hv]
  exact ⟨tc, by simp [hostOf], hc⟩

theorem hostGood_string_contains (ty : Types) : HostGood ty .string_contains := by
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

theorem hostGood_string_is_valid (ty : Types) : HostGood ty .string_is_valid := by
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
      exact ⟨_, by simp [hostOf, posOf], Rep.bool _⟩

theorem hostGood_string_prev (ty : Types) : HostGood ty .string_prev := by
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
      exact ⟨_, by simp [hostOf, posOf], Rep.nat _⟩

theorem hostGood_option_none (ty : Types) : HostGood ty .option_none := by
  intro ap p s s' vs ts v hlen hr h
  have h3 := evalPrim_ok _ _ _ _ _ _ _ h
  rcases vs with _ | ⟨a, vs⟩ <;> simp [opArity] at hlen
  cases hr
  unfold evalPrimArms at h3; dsimp only at h3
  obtain ⟨rfl, -⟩ := runM_pure_ok h3
  exact ⟨_, by simp [hostOf], Rep.optNone⟩

theorem hostGood_option_some (ty : Types) : HostGood ty .option_some := by
  intro ap p s s' vs ts v hlen hr h
  have h3 := evalPrim_ok _ _ _ _ _ _ _ h
  rcases vs with _ | ⟨a, _ | ⟨b, vs⟩⟩ <;> simp [opArity] at hlen
  unfold evalPrimArms at h3; dsimp only at h3
  obtain ⟨rfl, -⟩ := runM_pure_ok h3
  cases hr with
  | cons ha hr' =>
    cases hr'
    exact ⟨_, by simp [hostOf], Rep.optSome ha⟩

theorem hostGood_option_get_d (ty : Types) : HostGood ty .option_get_d := by
  intro ap p s s' vs ts v hlen hr h
  have h3 := evalPrim_ok _ _ _ _ _ _ _ h
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, vs⟩⟩⟩ <;> simp [opArity] at hlen
  unfold evalPrimArms at h3; dsimp only at h3
  obtain ⟨o, s1, ho, h4⟩ := runM_bind_inv _ _ _ _ _ _ h3
  obtain ⟨rfl, -⟩ := runM_pure_ok h4
  cases a with
  | opt o' =>
    have h5 : (Except.ok (o', s) : Res (Option Val)) = .ok (o, s1) := ho
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Except.ok.inj h5)
    cases hr with
    | cons ha hr' =>
      cases hr' with
      | cons hb hr'' =>
        cases hr''
        cases ha with
        | optNone => exact ⟨_, by simp [hostOf], hb⟩
        | optSome hv => exact ⟨_, rfl, by simpa using hv⟩
  | _ => exact (runM_failWith_ne ho).elim

/-- `option_is_some` and `option_is_none`: the tag test. -/
theorem hostGood_option_is (ty : Types) {op : Prim} (hop : op = .option_is_some ∨ op = .option_is_none) :
    HostGood ty op := by
  intro ap p s s' vs ts v hlen hr h
  have h3 := evalPrim_ok _ _ _ _ _ _ _ h
  rcases hop with rfl | rfl <;>
  · rcases vs with _ | ⟨a, _ | ⟨b, vs⟩⟩ <;> simp [opArity] at hlen
    unfold evalPrimArms at h3; dsimp only at h3
    obtain ⟨o, s1, ho, h4⟩ := runM_bind_inv _ _ _ _ _ _ h3
    obtain ⟨rfl, -⟩ := runM_pure_ok h4
    cases a with
    | opt o' =>
      have h5 : (Except.ok (o', s) : Res (Option Val)) = .ok (o, s1) := ho
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Except.ok.inj h5)
      cases hr with
      | cons ha hr' =>
        cases hr'
        cases ha with
        | optNone => exact ⟨_, by simp [hostOf], Rep.bool _⟩
        | optSome hv => exact ⟨_, by simp [hostOf], Rep.bool _⟩
    | _ => exact (runM_failWith_ne ho).elim

theorem hostGood_list_length (ty : Types) : HostGood ty .list_length := by
  intro ap p s s' vs ts v hlen hr h
  have h3 := evalPrim_ok _ _ _ _ _ _ _ h
  rcases vs with _ | ⟨a, _ | ⟨b, vs⟩⟩ <;> simp [opArity] at hlen
  unfold evalPrimArms at h3; dsimp only at h3
  obtain ⟨⟨xs, arr⟩, s1, hx, h4⟩ := runM_bind_inv _ _ _ _ _ _ h3
  obtain ⟨hv, -⟩ := Prod.mk.inj (Except.ok.inj (show (Except.ok (_, s1) : Res Val) = .ok (v, s') from h4))
  rcases hr with _ | @⟨_, ta, _, _, ha, hr1⟩
  cases hr1
  obtain ⟨tl, hq, hl⟩ := seqOf_rep hx ha
  rw [← hv]
  refine ⟨.big tl.length, by simp [hostOf, hq], ?_⟩
  rw [← hl.length_eq]; exact Rep.nat _

theorem hostGood_array_size (ty : Types) : HostGood ty .array_size := by
  intro ap p s s' vs ts v hlen hr h
  have h3 := evalPrim_ok _ _ _ _ _ _ _ h
  rcases vs with _ | ⟨a, _ | ⟨b, vs⟩⟩ <;> simp [opArity] at hlen
  unfold evalPrimArms at h3; dsimp only at h3
  obtain ⟨xs, s1, hx, h4⟩ := runM_bind_inv _ _ _ _ _ _ h3
  obtain ⟨hv, -⟩ := Prod.mk.inj (Except.ok.inj (show (Except.ok (_, s1) : Res Val) = .ok (v, s') from h4))
  rcases hr with _ | @⟨_, ta, _, _, ha, hr1⟩
  cases hr1
  obtain ⟨tl, k, hq, hl⟩ := arrayOf_rep hx ha
  rw [← hv]
  have := hl.length_eq
  simp only [Array.length_toList] at this
  refine ⟨.big tl.length, by simp [hostOf, hq], ?_⟩
  rw [← this]; exact Rep.nat _

theorem hostGood_list_is_empty (ty : Types) : HostGood ty .list_is_empty := by
  intro ap p s s' vs ts v hlen hr h
  have h3 := evalPrim_ok _ _ _ _ _ _ _ h
  rcases vs with _ | ⟨a, _ | ⟨b, vs⟩⟩ <;> simp [opArity] at hlen
  unfold evalPrimArms at h3; dsimp only at h3
  obtain ⟨⟨xs, arr⟩, s1, hx, h4⟩ := runM_bind_inv _ _ _ _ _ _ h3
  obtain ⟨hv, -⟩ := Prod.mk.inj (Except.ok.inj (show (Except.ok (_, s1) : Res Val) = .ok (v, s') from h4))
  rcases hr with _ | @⟨_, ta, _, _, ha, hr1⟩
  cases hr1
  obtain ⟨tl, hq, hl⟩ := seqOf_rep hx ha
  rw [← hv]
  cases hl with
  | nil => exact ⟨_, by simp [hostOf, hq], Rep.bool _⟩
  | cons _ _ => exact ⟨_, by simp [hostOf, hq], Rep.bool _⟩

/-- `List.toArray`, `Array.toList` (`seqKinds`): a chain to an array and back (`listOfArray`,
`arrayOfList`, `Correctness/Runtime/TSCons.lean`). -/
theorem hostGood_array_to_list (ty : Types) : HostGood ty .array_to_list := by
  intro ap p s s' vs ts v hlen hr h
  have h3 := evalPrim_ok _ _ _ _ _ _ _ h
  rcases vs with _ | ⟨a, _ | ⟨b, vs⟩⟩ <;> simp [opArity] at hlen
  unfold evalPrimArms at h3; dsimp only at h3
  rcases hr with _ | @⟨_, ta, _, _, ha, hr1⟩
  cases hr1
  cases a with
  | array xs =>
    obtain ⟨rfl, -⟩ := runM_pure_ok h3
    obtain ⟨tl, hq, hl⟩ := ha.seq (l := xs.toList) (arr := true) (by simp [Leanto.IR.Eval.seqVal])
    exact ⟨chainOf tl, by simp [hostOf, hq, seqValT], Rep.list hl⟩
  | list xs =>
    obtain ⟨rfl, -⟩ := runM_pure_ok h3
    obtain ⟨tl, hq, hl⟩ := ha.seq (l := xs) (arr := false) rfl
    exact ⟨.arr tl, by simp [hostOf, hq, seqValT], Rep.array (by simpa using hl)⟩
  | _ => exact (runM_failWith_ne h3).elim

set_option maxHeartbeats 1000000 in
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
    | exact hostGood_string_extract ty | exact hostGood_string_of_list ty
    | exact hostGood_string_intercalate ty | exact hostGood_array_get_d ty
    | exact hostGood_array_set ty | exact hostGood_list_append ty
    | exact hostGood_list_replicate ty | exact hostGood_panic_unless ty
    | exact hostGood_string_contains ty | exact hostGood_string_is_valid ty
    | exact hostGood_string_prev ty
    | exact hostGood_option_none ty | exact hostGood_option_get_d ty
    | exact hostGood_option_some ty | exact hostGood_option_is ty (.inl rfl)
    | exact hostGood_option_is ty (.inr rfl)
    | exact hostGood_list_length ty | exact hostGood_array_size ty | exact hostGood_list_is_empty ty
    | exact hostGood_array_to_list ty

/-- Every primitive written as an `opq` node is represented by its host model. -/
theorem hostGood_opq (ty : Types) {op : Prim} (h : OpqOp op) : HostGood ty op := by
  apply hostGood_proven
  unfold OpqOp at h
  cases op <;> first | (exfalso; cases h; done) | decide

/-- **Link 3, TypeScript, with no hypothesis about the host.** `sim_call` for every function
the translator covers: all its `opq` primitives are proved (`hostGood_opq`). -/
theorem sim_call_covered {ty : Types} {tp : TProg} {p : Program} {okB : Name → Bool}
    (hS : CoveredFns ty tp p okB)
    {f : Name} (hf : okB f = true)
    {args : List Val} {targs : List TVal} (hr : RepL ty args targs) {fuel : Nat} {v : Val}
    (h : evalCall p f args fuel = .ok v) :
    ∃ n tv, tsCall tp n f targs = some tv ∧ Rep ty v tv :=
  sim_call ⟨hS, fun _ hop _ => hostGood_opq ty hop⟩ hf hr h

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
#print axioms Correctness.Target.TS.sim_call_covered
