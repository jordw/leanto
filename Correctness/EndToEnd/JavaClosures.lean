import Correctness.EndToEnd.JavaLists

/-!
# Java links: list and array primitives that take a closure

Each `JL…` is one primitive's link (link 4), the arm of `JavaLink`
(Correctness/EndToEnd/JavaPrims.lean). The closure is applied by the
evaluator's `apply`, as for `list_map`; a link says that the runtime method's
loop, run in the evaluator's monad, returns what `evalPrim` returns:

* `list_zip_with`, `list_foldr`, `list_partition`, `list_filter_map`,
  `array_modify`: `Rt.zipWith`, `Rt.foldr`, `Rt.partition`, `Rt.filterMap`,
  `Rt.arrayModify`: the same run (the same applications, in the same order);
* `list_find`: `Rt.find`, which stops at the first element accepted: the same
  value after a prefix of the same applications, as `list_any`.
-/

namespace Correctness.EndToEnd

open Leanto.IR Leanto.IR.Eval Leanto.EndToEnd Correctness.Eval

/-! ## Models -/

/- source: runtime/java/leanto/rt/Rt.java
  public static <A> Optional<A> find(List<A> xs, Function<A, Boolean> p) {
    for (A x : xs) if (p.apply(x)) return Optional.of(x);
    return Optional.empty();
  }
-/
/-- `Rt.find`: the loop, which returns at the first element `p` accepts. -/
def jFind (ap : Val → List Val → EvalM Val) (f : Val) : List Val → EvalM (Option Val)
  | [] => pure jOptEmpty
  | x :: xs => do
    if (← jApplyBool ap f x) then pure (jOptOf x) else jFind ap f xs

/- source: runtime/java/leanto/rt/Rt.java
  public static <A, B, C> List<C> zipWith(List<A> xs, List<B> ys, BiFunction<A, B, C> f) {
    int n = Math.min(xs.size(), ys.size());
    List<C> out = new ArrayList<>(n);
    for (int i = 0; i < n; i++) out.add(f.apply(xs.get(i), ys.get(i)));
    return frozen(out);
  }
-/
/-- The loop of `Rt.zipWith` with a closure; the `none` arm is never reached (`i < n`, the
shorter size). -/
def jZipWithLoop (ap : Val → List Val → EvalM Val) (f : Val) (xs ys : List Val) (n : Int) :
    Int → List Val → EvalM (List Val)
  | i, out =>
    if i < n then
      match jGet? xs i.toNat, jGet? ys i.toNat with
      | some a, some b => do
        let c ← jApply ap f [a, b]
        jZipWithLoop ap f xs ys n (i + 1) (jArrayListAdd out c)
      | _, _ => pure out
    else pure (frozen out)
termination_by i => (n - i).toNat

/-- `Rt.zipWith`. -/
def jZipWith (ap : Val → List Val → EvalM Val) (f : Val) (xs ys : List Val) : EvalM (List Val) :=
  jZipWithLoop ap f xs ys (jMathMin (jSize xs) (jSize ys)) 0 jListOf

/- source: runtime/java/leanto/rt/Rt.java
  public static <A, B> B foldr(List<A> xs, B init, BiFunction<A, B, B> f) {
    B acc = init;
    for (int i = xs.size() - 1; i >= 0; i--) acc = f.apply(xs.get(i), acc);
    return acc;
  }
-/
/-- The loop of `Rt.foldr`, from index `i` down to 0 (`xs.get(i)` for `0 <= i < size()`). -/
def jFoldrLoop (ap : Val → List Val → EvalM Val) (f : Val) (xs : List Val) : Int → Val → EvalM Val
  | i, acc =>
    if 0 ≤ i then do
      let acc ← jApply ap f [(jGet? xs i.toNat).getD acc, acc]
      jFoldrLoop ap f xs (i - 1) acc
    else pure acc
termination_by i => (i + 1).toNat

/-- `Rt.foldr`. -/
def jFoldr (ap : Val → List Val → EvalM Val) (f init : Val) (xs : List Val) : EvalM Val :=
  jFoldrLoop ap f xs (jSize xs - 1) init

/- source: runtime/java/leanto/rt/Rt.java
  public static <A> Pair<List<A>, List<A>> partition(List<A> xs, Function<A, Boolean> p) {
    List<A> yes = new ArrayList<>();
    List<A> no = new ArrayList<>();
    for (A x : xs) (p.apply(x) ? yes : no).add(x);
    return new Pair<>(frozen(yes), frozen(no));
  }
-/
/-- The loop of `Rt.partition`, from the lists built so far. -/
def jPartitionLoop (ap : Val → List Val → EvalM Val) (f : Val) :
    List Val → List Val → List Val → EvalM Val
  | yes, no, [] => pure (jPair (.list (frozen yes)) (.list (frozen no)))
  | yes, no, x :: xs => do
    if (← jApplyBool ap f x) then jPartitionLoop ap f (jArrayListAdd yes x) no xs
    else jPartitionLoop ap f yes (jArrayListAdd no x) xs

/- source: runtime/java/leanto/rt/Rt.java
  public static <A, B> List<B> filterMap(List<A> xs, Function<A, Optional<B>> f) {
    List<B> out = new ArrayList<>();
    for (A x : xs) f.apply(x).ifPresent(out::add);
    return frozen(out);
  }
-/
-- model: `f.apply(x)` is an `Optional` (its Java type), the option the closure's value is
-- (`optOf`, as `jApplyBool` reads a `Boolean` with `boolOf`); `o.ifPresent(c)` calls `c`
-- with the value when there is one, and does nothing otherwise (javadoc of `Optional`).
def jApplyOpt (ap : Val → List Val → EvalM Val) (f : Val) (x : Val) : EvalM (Option Val) := do
  optOf (← jApply ap f [x])

/-- The loop of `Rt.filterMap`, from the list kept so far. -/
def jFilterMapLoop (ap : Val → List Val → EvalM Val) (f : Val) : List Val → List Val → EvalM (List Val)
  | out, [] => pure (frozen out)
  | out, x :: xs => do
    match (← jApplyOpt ap f x) with
    | some y => jFilterMapLoop ap f (jArrayListAdd out y) xs
    | none => jFilterMapLoop ap f out xs

/- source: runtime/java/leanto/rt/Rt.java
  public static <A> List<A> arrayModify(List<A> xs, BigInteger i, Function<A, A> f) {
    if (i.compareTo(BigInteger.valueOf(xs.size())) >= 0) return xs;
    List<A> out = new ArrayList<>(xs);
    out.set(i.intValue(), f.apply(xs.get(i.intValue())));
    return frozen(out);
  }
-/
/-- `Rt.arrayModify` (the `getD` is never reached: `i < size()`). -/
def jArrayModify (ap : Val → List Val → EvalM Val) (f : Val) (xs : List Val) (i : Int) :
    EvalM (List Val) :=
  if jLe 0 (bigCompareTo i (bigValueOf (jSize xs))) then pure xs
  else do
    let y ← jApply ap f [(jGet? xs (jIntValue i).toNat).getD .unit]
    pure (frozen (jListSet (jArrayListCopy xs) (jIntValue i) y))

/-! ## Statements -/

def JLListFind : Prop := ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (f : Val)
  (xs : List Val) (v : Val), runM (evalPrim ap .list_find [f, .list xs]) p s = .ok (v, s') →
  ∃ s'', runM (do return Val.opt (← jFind ap f xs)) p s = .ok (v, s'')
def JLListZipWith : Prop := ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (f : Val)
  (xs ys : List Val) (v : Val), JHostLen xs.length → JHostLen ys.length →
  runM (evalPrim ap .list_zip_with [f, .list xs, .list ys]) p s = .ok (v, s') →
  runM (do return Val.list (← jZipWith ap f xs ys)) p s = .ok (v, s')
def JLListFoldr : Prop := ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (f init : Val)
  (xs : List Val) (v : Val), JHostLen xs.length →
  runM (evalPrim ap .list_foldr [f, init, .list xs]) p s = .ok (v, s') →
  runM (jFoldr ap f init xs) p s = .ok (v, s')
def JLListPartition : Prop := ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (f : Val)
  (xs : List Val) (v : Val), runM (evalPrim ap .list_partition [f, .list xs]) p s = .ok (v, s') →
  runM (jPartitionLoop ap f [] [] xs) p s = .ok (v, s')
def JLListFilterMap : Prop := ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (f : Val)
  (xs : List Val) (v : Val), runM (evalPrim ap .list_filter_map [f, .list xs]) p s = .ok (v, s') →
  runM (do return Val.list (← jFilterMapLoop ap f [] xs)) p s = .ok (v, s')
def JLArrayModify : Prop := ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (a f : Val)
  (xs : List Val) (i : Nat) (v : Val), (a = .array xs.toArray ∨ a = .list xs) → JHostLen xs.length →
  runM (evalPrim ap .array_modify [a, .nat i, f]) p s = .ok (v, s') →
  runM (do return Val.array (← jArrayModify ap f xs i).toArray) p s = .ok (v, s')

/-! ## Proofs -/

/-- `Rt.find` runs a prefix of the applications the evaluator runs, and finds the same. -/
theorem jFind_prefix (ap : Val → List Val → EvalM Val) (f : Val) (p : Program) :
    ∀ (xs : List Val) (s : EvalState) (bs : List Bool) (s' : EvalState),
      runM (decideAll ap f xs) p s = .ok (bs, s') →
      ∃ s'', runM (jFind ap f xs) p s = .ok (((xs.zip bs).find? (·.2)).map (·.1), s'')
  | [], s, bs, s', h => by
    obtain ⟨rfl, -⟩ := decideAll_nil_inv h
    exact ⟨s, rfl⟩
  | x :: xs, s, bs, s', h => by
    obtain ⟨b, rest, s1, h1, h2, rfl⟩ := decideAll_cons_inv h
    simp only [jFind]
    rw [runM_bind_ok _ _ _ _ _ _ h1]
    cases b
    · obtain ⟨s'', h3⟩ := jFind_prefix ap f p xs s1 rest s' h2
      exact ⟨s'', by simpa using h3⟩
    · exact ⟨s1, by simp [jOptOf]; rfl⟩

theorem jlink_list_find : JLListFind := by
  intro ap p s s' f xs v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [seqOf] at h
  simp only [pure_bind] at h
  obtain ⟨bs, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  obtain ⟨rfl, rfl⟩ := runM_pure_ok' h2
  obtain ⟨s'', h3⟩ := jFind_prefix ap f p xs s bs _ h1
  exact ⟨s'', by rw [runM_bind_ok _ _ _ _ _ _ h3]; rfl⟩

theorem jZipWithLoop_eq (ap : Val → List Val → EvalM Val) (f : Val) (xs ys : List Val) (m : Nat)
    (hm : m ≤ xs.length) (hm' : m ≤ ys.length) : ∀ (n i : Nat) (out : List Val), m - i = n →
    jZipWithLoop ap f xs ys m i out =
      (do let r ← (((xs.drop i).zip (ys.drop i)).take (m - i)).mapM (fun x => ap f [x.1, x.2])
          pure (out ++ r))
  | 0, i, out, hn => by
    rw [jZipWithLoop, ite_eq_right_of_eq_false _ _ (eq_false (by omega)), show m - i = 0 by omega]
    simp [frozen]
  | n + 1, i, out, hn => by
    rw [jZipWithLoop, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    have hx : i < xs.length := by omega
    have hy : i < ys.length := by omega
    simp only [jGet?, Int.toNat_natCast, List.getElem?_eq_getElem hx, List.getElem?_eq_getElem hy]
    rw [List.drop_eq_getElem_cons hx, List.drop_eq_getElem_cons hy, show m - i = (m - (i + 1)) + 1 by omega]
    simp only [List.zip_cons_cons, List.take_succ_cons, List.mapM_cons, bind_assoc, pure_bind, jApply]
    congr 1; funext c
    rw [show ((i : Int) + 1) = ((i + 1 : Nat) : Int) by omega,
      jZipWithLoop_eq ap f xs ys m hm hm' n (i + 1) (jArrayListAdd out c) (by omega)]
    congr 1; funext r
    simp [jArrayListAdd]

theorem jlink_list_zip_with : JLListZipWith := by
  intro ap p s s' f xs ys v _ _ h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [seqOf, seqVal] at h
  have := jZipWithLoop_eq ap f xs ys _ (Nat.min_le_left _ _) (Nat.min_le_right _ _) _ 0 jListOf rfl
  simp only [Int.natCast_zero] at this
  unfold jZipWith jMathMin jSize
  rw [show min (xs.length : Int) ys.length = ((min xs.length ys.length : Nat) : Int) by omega, this]
  simp only [jListOf, List.nil_append, List.drop_zero, Nat.sub_zero]
  rw [List.take_of_length_le (by simp)]
  simpa using h

theorem jFoldrLoop_eq (ap : Val → List Val → EvalM Val) (f : Val) (xs : List Val) :
    ∀ (k : Nat) (acc : Val), k ≤ xs.length →
    jFoldrLoop ap f xs ((k : Int) - 1) acc = (xs.take k).foldrM (fun x acc => ap f [x, acc]) acc
  | 0, acc, _ => by
    rw [jFoldrLoop, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]; simp
  | k + 1, acc, hk => by
    rw [jFoldrLoop, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    have hx : k < xs.length := by omega
    rw [List.take_add_one, List.getElem?_eq_getElem hx, Option.toList_some, List.foldrM_append]
    simp only [show ((k + 1 : Nat) : Int) - 1 = (k : Int) by omega, show (k : Int).toNat = k by omega,
      jGet?, List.getElem?_eq_getElem hx, Option.getD_some, jApply, List.foldrM_cons, List.foldrM_nil]
    congr 1; funext a
    exact jFoldrLoop_eq ap f xs k a (by omega)

theorem jlink_list_foldr : JLListFoldr := by
  intro ap p s s' f init xs v _ h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [seqOf] at h
  unfold jFoldr jSize
  rw [jFoldrLoop_eq ap f xs xs.length init (Nat.le_refl _), List.take_length]
  simpa using h

theorem jPartitionLoop_eq (ap : Val → List Val → EvalM Val) (f : Val) :
    ∀ (yes no xs : List Val), jPartitionLoop ap f yes no xs =
      (do let keep ← decideAll ap f xs
          pure (Val.prod (.list (yes ++ ((xs.zip keep).filter (·.2) |>.map (·.1))))
            (.list (no ++ ((xs.zip keep).filter (!·.2) |>.map (·.1))))))
  | yes, no, [] => by simp [jPartitionLoop, frozen, decideAll, jPair]
  | yes, no, x :: xs => by
    simp only [jPartitionLoop, decideAll, List.mapM_cons, bind_assoc, jApplyBool, jApply]
    congr 1; funext fv
    congr 1; funext b
    cases b
    · rw [jPartitionLoop_eq ap f yes (jArrayListAdd no x) xs]; simp [decideAll, jArrayListAdd]
    · rw [jPartitionLoop_eq ap f (jArrayListAdd yes x) no xs]; simp [decideAll, jArrayListAdd]

theorem jlink_list_partition : JLListPartition := by
  intro ap p s s' f xs v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [seqOf, seqVal] at h
  rw [jPartitionLoop_eq]
  simpa using h

theorem jFilterMapLoop_eq (ap : Val → List Val → EvalM Val) (f : Val) :
    ∀ (out xs : List Val), jFilterMapLoop ap f out xs =
      (do let rs ← xs.mapM (fun x => do optOf (← ap f [x])); pure (out ++ rs.filterMap id))
  | out, [] => by simp [jFilterMapLoop, frozen]
  | out, x :: xs => by
    simp only [jFilterMapLoop, jApplyOpt, jApply, List.mapM_cons, bind_assoc]
    congr 1; funext fv
    congr 1; funext o
    cases o with
    | none => dsimp only; rw [jFilterMapLoop_eq ap f out xs]; simp
    | some y => dsimp only; rw [jFilterMapLoop_eq ap f (jArrayListAdd out y) xs]; simp [jArrayListAdd]

theorem jlink_list_filter_map : JLListFilterMap := by
  intro ap p s s' f xs v h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only [seqOf, seqVal] at h
  rw [jFilterMapLoop_eq]
  simpa using h

theorem jlink_array_modify : JLArrayModify := by
  intro ap p s s' a f xs i v ha hx h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold JHostLen at hx
  have h' : runM (if hk : i < xs.length then (do return Val.array (xs.toArray.set! i (← ap f [xs[i]])))
      else (pure (Val.array xs.toArray) : EvalM Val)) p s = .ok (v, s') := by
    rcases ha with rfl | rfl
    all_goals
      unfold evalPrimArms at h; dsimp only [arrayOf, natOf] at h
      simpa using h
  unfold jArrayModify
  by_cases hn : xs.length ≤ i
  · have c1 : ¬ i < xs.length := by omega
    have c2 : ((xs.length : Int) ≤ i) := by omega
    simp only [c1, ↓reduceDIte] at h'
    simpa [compare_ge, bigValueOf, jSize, c2] using h'
  · have c1 : i < xs.length := by omega
    have c2 : ¬ ((xs.length : Int) ≤ i) := by omega
    simp only [c1, ↓reduceDIte] at h'
    simp only [compare_ge, bigValueOf, jSize, c2, decide_false, Bool.false_eq_true, ↓reduceIte,
      jIntValue_small (k := (i : Int)) (by omega) (by omega), Int.toNat_natCast, jGet?,
      List.getElem?_eq_getElem c1, Option.getD_some, jApply, bind_assoc, pure_bind]
    simpa [frozen, jListSet, jArrayListCopy] using h'

end Correctness.EndToEnd
