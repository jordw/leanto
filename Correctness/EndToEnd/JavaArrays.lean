import Correctness.EndToEnd.JavaClosures

/-!
# Java links: `Array.any`, `Array.all`, `Array.filter` over a range

The generated Java spells each two ways (`Leanto/Backend/Java.lean`, `fullRange`):
over the whole array (`start` the literal 0, `stop` the array's size), the list
methods `Rt.any`, `Rt.all`, `Rt.filter`; otherwise `Rt.arrayAny`, `Rt.arrayAll`,
`Rt.arrayFilter` between the clamped bounds. Each link states both. `any` and
`all` stop at the first decisive element: the same value after a prefix of the
evaluator's applications; `filter` makes the same applications.
-/

namespace Correctness.EndToEnd

open Leanto.IR Leanto.IR.Eval Leanto.EndToEnd Correctness.Eval

/-! ## Models -/

/- source: runtime/java/leanto/rt/Rt.java
  public static <A> boolean arrayAny(List<A> xs, Function<A, Boolean> p, BigInteger start, BigInteger stop) {
    int end = clampStop(xs, stop);
    for (int i = clampStop(xs, start); i < end; i++) if (p.apply(xs.get(i))) return true;
    return false;
  }
-/
/-- The loop of `Rt.arrayAny` with the test `q`, from index `i` to `fin` (the `getD` is never
reached: `fin` is clamped to the size). -/
def jArrayAnyLoop (q : Val → EvalM Bool) (xs : List Val) (fin : Int) : Int → EvalM Bool
  | i =>
    if i < fin then do
      if (← q ((jGet? xs i.toNat).getD .unit)) then pure true else jArrayAnyLoop q xs fin (i + 1)
    else pure false
termination_by i => (fin - i).toNat

/-- `Rt.arrayAny`. -/
def jArrayAny (ap : Val → List Val → EvalM Val) (f : Val) (xs : List Val) (start stop : Int) : EvalM Bool :=
  jArrayAnyLoop (jApplyBool ap f) xs (jClampStop xs stop) (jClampStop xs start)

/- source: runtime/java/leanto/rt/Rt.java
  public static <A> boolean arrayAll(List<A> xs, Function<A, Boolean> p, BigInteger start, BigInteger stop) {
    return !arrayAny(xs, a -> !p.apply(a), start, stop);
  }
-/
/-- `Rt.arrayAll`: `arrayAny` with the negated test, negated. -/
def jArrayAll (ap : Val → List Val → EvalM Val) (f : Val) (xs : List Val) (start stop : Int) : EvalM Bool := do
  return jNot (← jArrayAnyLoop (fun a => do return jNot (← jApplyBool ap f a)) xs
    (jClampStop xs stop) (jClampStop xs start))

/- source: runtime/java/leanto/rt/Rt.java
  public static <A> List<A> arrayFilter(Function<A, Boolean> p, List<A> xs, BigInteger start, BigInteger stop) {
    int end = clampStop(xs, stop);
    List<A> out = new ArrayList<>();
    for (int i = clampStop(xs, start); i < end; i++) if (p.apply(xs.get(i))) out.add(xs.get(i));
    return frozen(out);
  }
-/
/-- The loop of `Rt.arrayFilter`, from index `i` to `fin`, from the list kept so far. -/
def jArrayFilterLoop (ap : Val → List Val → EvalM Val) (f : Val) (xs : List Val) (fin : Int) :
    Int → List Val → EvalM (List Val)
  | i, out =>
    if i < fin then do
      if (← jApplyBool ap f ((jGet? xs i.toNat).getD .unit)) then
        jArrayFilterLoop ap f xs fin (i + 1) (jArrayListAdd out ((jGet? xs i.toNat).getD .unit))
      else jArrayFilterLoop ap f xs fin (i + 1) out
    else pure (frozen out)
termination_by i => (fin - i).toNat

/-- `Rt.arrayFilter`. -/
def jArrayFilter (ap : Val → List Val → EvalM Val) (f : Val) (xs : List Val) (start stop : Int) :
    EvalM (List Val) :=
  jArrayFilterLoop ap f xs (jClampStop xs stop) (jClampStop xs start) jListOf

/-! ## Statements -/

def JLArrayAny : Prop := ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (a f : Val)
  (xs : List Val) (i j : Nat) (v : Val), (a = .array xs.toArray ∨ a = .list xs) → JHostLen xs.length →
  runM (evalPrim ap .array_any [a, f, .nat i, .nat j]) p s = .ok (v, s') →
  (∃ s'', runM (do return Val.bool (← jArrayAny ap f xs i j)) p s = .ok (v, s'')) ∧
  (i = 0 → j = xs.length → ∃ s'', runM (do return Val.bool (← jAny ap f xs)) p s = .ok (v, s''))
def JLArrayAll : Prop := ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (a f : Val)
  (xs : List Val) (i j : Nat) (v : Val), (a = .array xs.toArray ∨ a = .list xs) → JHostLen xs.length →
  runM (evalPrim ap .array_all [a, f, .nat i, .nat j]) p s = .ok (v, s') →
  (∃ s'', runM (do return Val.bool (← jArrayAll ap f xs i j)) p s = .ok (v, s'')) ∧
  (i = 0 → j = xs.length → ∃ s'', runM (do return Val.bool (← jAll ap f xs)) p s = .ok (v, s''))
def JLArrayFilter : Prop := ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (a f : Val)
  (xs : List Val) (i j : Nat) (v : Val), (a = .array xs.toArray ∨ a = .list xs) → JHostLen xs.length →
  runM (evalPrim ap .array_filter [f, a, .nat i, .nat j]) p s = .ok (v, s') →
  runM (do return Val.array (← jArrayFilter ap f xs i j).toArray) p s = .ok (v, s') ∧
  (i = 0 → j = xs.length → runM (do return Val.array (← jFilterLoop ap f [] xs).toArray) p s = .ok (v, s'))

/-! ## Proofs -/

/-- `any` over a list with the test `q`, returning at the first accepted element. -/
def anyL (q : Val → EvalM Bool) : List Val → EvalM Bool
  | [] => pure false
  | x :: xs => do if (← q x) then pure true else anyL q xs

theorem jAny_anyL (ap : Val → List Val → EvalM Val) (f : Val) : ∀ xs, jAny ap f xs = anyL (jApplyBool ap f) xs
  | [] => rfl
  | x :: xs => by
    simp only [jAny, anyL]
    congr 1; funext b
    rw [jAny_anyL ap f xs]

theorem jArrayAnyLoop_eq (q : Val → EvalM Bool) (xs : List Val) (fin : Nat) (hf : fin ≤ xs.length) :
    ∀ (n i : Nat), fin - i = n → jArrayAnyLoop q xs fin i = anyL q ((xs.drop i).take (fin - i))
  | 0, i, hn => by
    rw [jArrayAnyLoop, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), show fin - i = 0 by omega,
      List.take_zero]
    rfl
  | n + 1, i, hn => by
    rw [jArrayAnyLoop, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    have hi : i < xs.length := by omega
    rw [List.drop_eq_getElem_cons hi, show fin - i = (fin - (i + 1)) + 1 by omega, List.take_succ_cons]
    simp only [jGet?, Int.toNat_natCast, List.getElem?_eq_getElem hi, Option.getD_some, anyL]
    congr 1; funext b
    rw [show ((i : Int) + 1) = ((i + 1 : Nat) : Int) by omega, jArrayAnyLoop_eq q xs fin hf n (i + 1) (by omega)]

/-- The negated test's `any`, negated, decides `all` after a prefix of the applications. -/
theorem notAny_prefix (ap : Val → List Val → EvalM Val) (f : Val) (p : Program) :
    ∀ (xs : List Val) (s : EvalState) (bs : List Bool) (s' : EvalState),
      runM (decideAll ap f xs) p s = .ok (bs, s') →
      ∃ s'', runM (anyL (fun a => do return jNot (← jApplyBool ap f a)) xs) p s = .ok (!(bs.all id), s'')
  | [], s, bs, s', h => by
    obtain ⟨rfl, -⟩ := decideAll_nil_inv h
    exact ⟨s, rfl⟩
  | x :: xs, s, bs, s', h => by
    obtain ⟨b, rest, s1, h1, h2, rfl⟩ := decideAll_cons_inv h
    simp only [anyL, bind_assoc]
    rw [runM_bind_ok _ _ _ _ _ _ h1]
    cases b
    · exact ⟨s1, by simp [jNot]; rfl⟩
    · obtain ⟨s'', h3⟩ := notAny_prefix ap f p xs s1 rest s' h2
      exact ⟨s'', by simpa [jNot] using h3⟩

theorem jArrayFilterLoop_eq (ap : Val → List Val → EvalM Val) (f : Val) (xs : List Val) (fin : Nat)
    (hf : fin ≤ xs.length) : ∀ (n i : Nat) (out : List Val), fin - i = n →
    jArrayFilterLoop ap f xs fin i out = jFilterLoop ap f out ((xs.drop i).take (fin - i))
  | 0, i, out, hn => by
    rw [jArrayFilterLoop, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), show fin - i = 0 by omega,
      List.take_zero]
    rfl
  | n + 1, i, out, hn => by
    rw [jArrayFilterLoop, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    have hi : i < xs.length := by omega
    rw [List.drop_eq_getElem_cons hi, show fin - i = (fin - (i + 1)) + 1 by omega, List.take_succ_cons]
    simp only [jGet?, Int.toNat_natCast, List.getElem?_eq_getElem hi, Option.getD_some, jFilterLoop]
    congr 1; funext b
    rw [show ((i : Int) + 1) = ((i + 1 : Nat) : Int) by omega, jArrayFilterLoop_eq ap f xs fin hf n (i + 1) _ (by omega),
      jArrayFilterLoop_eq ap f xs fin hf n (i + 1) _ (by omega)]

/-- The evaluator's range of an `Array.any`/`all`/`filter`, and the clamped loop's. -/
theorem clamp_sub (xs : List Val) (hx : JHostLen xs.length) (i j : Nat) :
    ∃ fin lo : Nat, jClampStop xs j = fin ∧ jClampStop xs i = lo ∧ fin ≤ xs.length ∧
      (xs.drop lo).take (fin - lo) = (xs.drop i).take (j - i) :=
  ⟨_, _, jClampStop_eq xs hx j, jClampStop_eq xs hx i, Nat.min_le_right _ _, range_sub xs i j⟩

theorem jlink_array_any : JLArrayAny := by
  intro ap p s s' a f xs i j v ha hx h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have h' : runM (do return Val.bool ((← decideAll ap f ((xs.drop i).take (j - i))).any id)) p s = .ok (v, s') := by
    rcases ha with rfl | rfl
    all_goals
      unfold evalPrimArms at h; dsimp only [arrayOf, natOf] at h
      simpa using h
  obtain ⟨bs, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h'
  obtain ⟨rfl, rfl⟩ := runM_pure_ok' h2
  refine ⟨?_, ?_⟩
  · obtain ⟨fin, lo, hfin, hlo, hle, hsub⟩ := clamp_sub xs hx i j
    unfold jArrayAny
    rw [hfin, hlo, jArrayAnyLoop_eq _ xs fin hle _ lo rfl, hsub, ← jAny_anyL]
    obtain ⟨s'', h3⟩ := jAny_prefix ap f p _ s bs _ h1
    exact ⟨s'', by rw [runM_bind_ok _ _ _ _ _ _ h3]; rfl⟩
  · rintro rfl rfl
    simp only [List.drop_zero, Nat.sub_zero, List.take_length] at h1
    obtain ⟨s'', h3⟩ := jAny_prefix ap f p _ s bs _ h1
    exact ⟨s'', by rw [runM_bind_ok _ _ _ _ _ _ h3]; rfl⟩

theorem jlink_array_all : JLArrayAll := by
  intro ap p s s' a f xs i j v ha hx h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have h' : runM (do return Val.bool ((← decideAll ap f ((xs.drop i).take (j - i))).all id)) p s = .ok (v, s') := by
    rcases ha with rfl | rfl
    all_goals
      unfold evalPrimArms at h; dsimp only [arrayOf, natOf] at h
      simpa using h
  obtain ⟨bs, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h'
  obtain ⟨rfl, rfl⟩ := runM_pure_ok' h2
  refine ⟨?_, ?_⟩
  · obtain ⟨fin, lo, hfin, hlo, hle, hsub⟩ := clamp_sub xs hx i j
    unfold jArrayAll
    rw [hfin, hlo, jArrayAnyLoop_eq _ xs fin hle _ lo rfl, hsub]
    obtain ⟨s'', h3⟩ := notAny_prefix ap f p _ s bs _ h1
    refine ⟨s'', ?_⟩
    simp only [bind_assoc]
    rw [runM_bind_ok _ _ _ _ _ _ h3]
    simp [jNot]; rfl
  · rintro rfl rfl
    simp only [List.drop_zero, Nat.sub_zero, List.take_length] at h1
    obtain ⟨s'', h3⟩ := jAll_prefix ap f p _ s bs _ h1
    exact ⟨s'', by rw [runM_bind_ok _ _ _ _ _ _ h3]; rfl⟩

theorem jlink_array_filter : JLArrayFilter := by
  intro ap p s s' a f xs i j v ha hx h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  have h' : runM (do
      let keep ← decideAll ap f ((xs.drop i).take (j - i))
      return Val.array ((((xs.drop i).take (j - i)).zip keep).filter (·.2) |>.map (·.1)).toArray) p s =
      .ok (v, s') := by
    rcases ha with rfl | rfl
    all_goals
      unfold evalPrimArms at h; dsimp only [arrayOf, natOf] at h
      simpa using h
  refine ⟨?_, ?_⟩
  · obtain ⟨fin, lo, hfin, hlo, hle, hsub⟩ := clamp_sub xs hx i j
    unfold jArrayFilter
    rw [hfin, hlo, jArrayFilterLoop_eq ap f xs fin hle _ lo _ rfl, hsub, jFilterLoop_eq]
    simpa [jListOf] using h'
  · rintro rfl rfl
    rw [jFilterLoop_eq]
    simpa using h'

end Correctness.EndToEnd
