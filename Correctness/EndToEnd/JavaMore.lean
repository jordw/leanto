import Correctness.EndToEnd.JavaString

/-!
# More Java list links (link 4)

`panic` (`Rt.panic`), `list_replicate` (`Rt.replicate`), `array_to_list` (the argument itself:
an `Array` and a `List` are both a `java.util.List`) and `list_zip_idx` (`Rt.zipIdx`). Part of
Correctness/EndToEnd/JavaPrims.lean's table.
-/

namespace Correctness.EndToEnd

open Leanto.IR Leanto.IR.Eval Correctness.Eval

/- source: runtime/java/leanto/rt/Rt.java
  public static <A> A panic(String msg, A dflt) {
    System.err.println(msg);
    return dflt;
  }
-/
-- model: `System.err.println` writes to the error stream and changes no value (javadoc).
def jPanic (_msg d : Val) : Val := d

/- source: runtime/java/leanto/rt/Rt.java
  public static <A> List<A> replicate(BigInteger n, A a) {
    return Collections.nCopies(smallCount(n), a);
  }
-/
-- model: `Collections.nCopies(n, o)` is the list of `n` copies of `o` (javadoc).
def jNCopies (n : Int) (a : Val) : List Val := List.replicate n.toNat a

/- source: runtime/java/leanto/rt/Rt.java
  public static <A> List<Pair<A, BigInteger>> zipIdx(List<A> xs, BigInteger n) {
    List<Pair<A, BigInteger>> out = new ArrayList<>(xs.size());
    for (int i = 0; i < xs.size(); i++) out.add(new Pair<>(xs.get(i), n.add(BigInteger.valueOf(i))));
    return frozen(out);
  }
-/
def jZipIdxLoop (xs : List Val) (n size : Int) : Int → List Val → List Val
  | i, out =>
    if i < size then
      match jGet? xs i.toNat with
      | some a => jZipIdxLoop xs n size (i + 1) (jArrayListAdd out (jPair a (.nat (bigAdd n (bigValueOf i)).toNat)))
      | none => out
    else out
termination_by i => (size - i).toNat

def jZipIdx (xs : List Val) (n : Nat) : List Val := frozen (jZipIdxLoop xs n (jSize xs) 0 [])

/-! ### The statements -/

def JLPanic : Prop := ∀ (m d v : Val), Ran .panic [m, d] v → v = jPanic m d

def JLListReplicate : Prop := ∀ (n : Nat) (a v : Val), Ran .list_replicate [.nat n, a] v →
  ∀ k, jSmallCount n = some k → v = .list (jNCopies k a)

/-- The value is printed as its argument, the same `java.util.List`. -/
def JLArrayToList : Prop := ∀ (xs : List Val) (v : Val),
  (Ran .array_to_list [.array xs.toArray] v → v = .list xs) ∧
  (Ran .array_to_list [.list xs] v → v = .array xs.toArray)

def JLListZipIdx : Prop := ∀ (xs : List Val) (n : Nat) (v : Val), JHostLen xs.length →
  Ran .list_zip_idx [.list xs, .nat n] v → v = .list (jZipIdx xs n)

/-! ### The proofs -/

theorem jlink_panic : JLPanic := fun _ _ _ h => jfloat_out (fun _ _ _ => rfl) h

theorem jlink_list_replicate : JLListReplicate := by
  intro n a v h k hk
  rw [jfloat_out (fun _ _ _ => rfl) h]
  obtain ⟨rfl, -⟩ := jSmallCount_some hk
  simp [jNCopies]

theorem jlink_array_to_list : JLArrayToList := fun _ _ =>
  ⟨fun h => jfloat_out (fun _ _ _ => rfl) h, fun h => jfloat_out (fun _ _ _ => rfl) h⟩

theorem jZipIdxLoop_eq (xs : List Val) (s : Nat) : ∀ (k i : Nat) (out : List Val), xs.length - i = k →
    jZipIdxLoop xs s xs.length i out =
      out ++ ((xs.drop i).zipIdx (s + i)).map fun (a, j) => Val.prod a (.nat j)
  | 0, i, out, hk => by
    rw [jZipIdxLoop, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    simp [List.drop_eq_nil_of_le (show xs.length ≤ i by omega)]
  | k + 1, i, out, hk => by
    rw [jZipIdxLoop, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    have hx : i < xs.length := by omega
    simp only [jGet?, Int.toNat_natCast, List.getElem?_eq_getElem hx]
    have := jZipIdxLoop_eq xs s k (i + 1)
      (jArrayListAdd out (jPair xs[i] (.nat (bigAdd s (bigValueOf i)).toNat))) (by omega)
    rw [show ((i : Int) + 1) = ((i + 1 : Nat) : Int) by omega, this, List.drop_eq_getElem_cons hx]
    simp only [jArrayListAdd, jPair, bigAdd, bigValueOf, List.zipIdx_cons, List.map_cons,
      List.append_assoc, List.singleton_append]
    rw [show ((s : Int) + i).toNat = s + i by omega, show s + (i + 1) = s + i + 1 by omega]

theorem jlink_list_zip_idx : JLListZipIdx := by
  intro xs n v _ h
  rw [jfloat_out (fun _ _ _ => rfl) h]
  unfold jZipIdx frozen jSize
  have := jZipIdxLoop_eq xs n xs.length 0 [] (by omega)
  simp only [Int.natCast_zero] at this
  rw [this]
  simp [seqVal]

end Correctness.EndToEnd
