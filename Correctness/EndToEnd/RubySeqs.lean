import Correctness.EndToEnd.RubyModels
import Correctness.EndToEnd.JavaModels

/-!
# Ruby links: sequence primitives (`list_all`, `list_any`, `list_filter`,
`list_filter_map`, `list_head_d`, `array_to_list`, `array_extract`)

Each runtime function is quoted from runtime/rb/lib/leanto/runtime.rb and
transcribed loop by loop; its link (stated here, named by `RubyLink` in
RubyPrims.lean) says that whenever the IR evaluator's `evalPrim` returns a value,
the runtime function, on the sequence the argument is (`RSeq`: an `Array` or a chain
of cells), returns the same. A block is run by `rbYield`, the evaluator's `apply`.
`list_all` and `list_any` return at the first element that decides (as `Array#all?`
and `#any?` do), so they run a prefix of the evaluator's applications: their links
say the value is the same, as Java's do (JavaModels.lean, `jAll_prefix`).
-/

namespace Correctness.EndToEnd

open Leanto.IR Leanto.IR.Eval Leanto.EndToEnd Correctness.Eval
open Correctness.Runtime.Ruby

-- model: a block's value tested for truth (`unless yield(x)`, `if yield(x)`, and by
-- `Array#all?`, `#any?`, `#select` with a block) is truthy unless it is `nil` or
-- `false` (Ruby docs, doc/syntax/control_expressions.rdoc; Array#all?, #any?, #select).
-- As in the Ruby semantics' conditions (Sem.lean), this is the IR's `boolOf` of the
-- value: it agrees on the booleans and fails on any other value, so wherever the
-- evaluator's run returns, the block returned a boolean and Ruby decided the same.
def rbYieldBool (ap : Val → List Val → EvalM Val) (f x : Val) : EvalM Bool := do
  boolOf (← rbYield ap f [x])

theorem rbYieldBool_eq (ap : Val → List Val → EvalM Val) (f x : Val) :
    rbYieldBool ap f x = jApplyBool ap f x := rfl

/- source: runtime/rb/lib/leanto/runtime.rb
    def list_all(xs)
      if xs.is_a?(Array)
        xs.all? { |x| yield(x) }
      else
        while xs
          return false unless yield(xs.head)

          xs = xs.tail
        end
        true
      end
    end
-/
-- model: `xs.all? { |x| … }` runs the block on the elements in order and returns
-- `false` at the first one whose value is not truthy, else `true` (Array#all?).
/-- Both loops of `list_all`: they return at the first element the block rejects. -/
def rbAll (ap : Val → List Val → EvalM Val) (f : Val) : List Val → EvalM Bool
  | [] => pure true
  | x :: xs => do if !(← rbYieldBool ap f x) then pure false else rbAll ap f xs

def rbListAll (ap : Val → List Val → EvalM Val) (f : Val) : RSeq → EvalM Bool
  | .arr xs => rbAll ap f xs
  | .chain xs => rbAll ap f xs

/- source: runtime/rb/lib/leanto/runtime.rb
    def list_any(xs)
      if xs.is_a?(Array)
        xs.any? { |x| yield(x) }
      else
        while xs
          return true if yield(xs.head)

          xs = xs.tail
        end
        false
      end
    end
-/
-- model: `xs.any? { |x| … }` runs the block on the elements in order and returns
-- `true` at the first one whose value is truthy, else `false` (Array#any?).
/-- Both loops of `list_any`: they return at the first element the block accepts. -/
def rbAny (ap : Val → List Val → EvalM Val) (f : Val) : List Val → EvalM Bool
  | [] => pure false
  | x :: xs => do if (← rbYieldBool ap f x) then pure true else rbAny ap f xs

def rbListAny (ap : Val → List Val → EvalM Val) (f : Val) : RSeq → EvalM Bool
  | .arr xs => rbAny ap f xs
  | .chain xs => rbAny ap f xs

/- source: runtime/rb/lib/leanto/runtime.rb
    def same_kind(like, ys) = like.is_a?(Array) ? ys : list_of_array(ys)
-/
def rbSameKind (like : RSeq) (ys : List Val) : RSeq :=
  match like with
  | .arr _ => .arr ys
  | .chain _ => .chain (rbListOfArray ys)

/- source: runtime/rb/lib/leanto/runtime.rb
    def list_filter(xs) = same_kind(xs, seq_a(xs).select { |x| yield(x) })
-/
-- model: `xs.select { |x| … }` runs the block on the elements in order and is the array
-- of those whose value is truthy, in order (Array#select).
def rbSelect (ap : Val → List Val → EvalM Val) (f : Val) : List Val → List Val → EvalM (List Val)
  | out, [] => pure out
  | out, x :: xs => do
    if (← rbYieldBool ap f x) then rbSelect ap f (out ++ [x]) xs else rbSelect ap f out xs

def rbListFilter (ap : Val → List Val → EvalM Val) (f : Val) (q : RSeq) : EvalM RSeq := do
  return rbSameKind q (← rbSelect ap f [] (rbSeqA q))

/- source: runtime/rb/lib/leanto/runtime.rb
    def list_filter_map(xs)
      out = []
      seq_a(xs).each do |x|
        y = yield(x)
        out << y.value unless y.equal?(NONE)
      end
      same_kind(xs, out)
    end
-/
-- model: the block returns an option wherever the evaluator's run returns (the IR's
-- `optOf` of its value fails on any other value); on an option, `y.equal?(NONE)` and
-- `y.value` are `rbIsNone` and `rbValue` (RubyModels.lean); `xs.each` runs the block on
-- each element in order (Array#each).
def rbFilterMapLoop (ap : Val → List Val → EvalM Val) (f : Val) :
    List Val → List Val → EvalM (List Val)
  | out, [] => pure out
  | out, x :: xs => do
    let y ← optOf (← rbYield ap f [x])
    if rbIsNone y then rbFilterMapLoop ap f out xs
    else rbFilterMapLoop ap f (out ++ [rbValue y .unit]) xs

def rbListFilterMap (ap : Val → List Val → EvalM Val) (f : Val) (q : RSeq) : EvalM RSeq := do
  return rbSameKind q (← rbFilterMapLoop ap f [] (rbSeqA q))

/- source: runtime/rb/lib/leanto/runtime.rb
    def list_head_d(xs, d)
      if xs.is_a?(Array)
        xs.empty? ? d : xs[0]
      else
        xs.nil? ? d : xs.head
      end
    end
-/
-- model: `xs[0]` is the first element of a non-empty array (Array#[]); `xs.head` the
-- head of a cell (runtime.rb, `Cons`).
def rbListHeadD (q : RSeq) (d : Val) : Val :=
  match q with
  | .arr xs => if xs.isEmpty then d else (xs.head?).getD d
  | .chain xs => if xs.isEmpty then d else (xs.head?).getD d

/- source: runtime/rb/lib/leanto/runtime.rb
    def array_to_list(xs) = xs.is_a?(Array) ? list_of_array(xs) : array_of_list(xs)
-/
def rbArrayToList : RSeq → RSeq
  | .arr xs => .chain (rbListOfArray xs)
  | .chain xs => .arr (rbArrayOfListLoop [] xs)

/- source: runtime/rb/lib/leanto/runtime.rb
    def array_range(xs, start, stop) = (xs = seq_a(xs)) && start < [stop, xs.length].min ? xs[start...[stop, xs.length].min] : []
-/
-- model: `[a, b].min` is the smaller Integer (Array#min); `xs[i...j]` for
-- `0 <= i < j <= xs.length` is the array of the elements at `i` to `j - 1` (Array#[]
-- with an exclusive Range); an `Array` is truthy, so `(xs = seq_a(xs)) && c` is `c`.
def rbArrayRange (q : RSeq) (start stop : Nat) : List Val :=
  let xs := rbSeqA q
  let hi := min stop xs.length
  if start < hi then (xs.drop start).take (hi - start) else []

/- source: runtime/rb/lib/leanto/runtime.rb
    def array_extract(xs, start, stop) = array_range(xs, start, stop)
-/
def rbArrayExtract (q : RSeq) (start stop : Nat) : List Val := rbArrayRange q start stop

/-! ## The links -/

/-- The elements of a sequence. -/
def RSeq.elems : RSeq → List Val
  | .arr xs => xs
  | .chain xs => xs

theorem rseqOf_elems {a : Val} {q : RSeq} (h : rseqOf a = some q) {p : Program} {st : EvalState} :
    runM (seqOf a) p st = .ok ((q.elems, q.isArray), st) := by
  cases a <;> simp [rseqOf] at h <;> subst h <;> rfl

theorem rbSeqA_elems (q : RSeq) : rbSeqA q = q.elems := by
  cases q <;> simp [rbSeqA_eq, RSeq.elems]

def RLListAll : Prop :=
  ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (a f : Val) (q : RSeq) (v : Val),
    rseqOf a = some q → runM (evalPrim ap .list_all [a, f]) p s = .ok (v, s') →
    ∃ s'', runM (do return Val.bool (← rbListAll ap f q)) p s = .ok (v, s'')

def RLListAny : Prop :=
  ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (a f : Val) (q : RSeq) (v : Val),
    rseqOf a = some q → runM (evalPrim ap .list_any [a, f]) p s = .ok (v, s') →
    ∃ s'', runM (do return Val.bool (← rbListAny ap f q)) p s = .ok (v, s'')

def RLListFilter : Prop :=
  ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (f a : Val) (q : RSeq) (v : Val),
    rseqOf a = some q → runM (evalPrim ap .list_filter [f, a]) p s = .ok (v, s') →
    runM (do return (← rbListFilter ap f q).val) p s = .ok (v, s')

def RLListFilterMap : Prop :=
  ∀ (ap : Val → List Val → EvalM Val) (p : Program) (s s' : EvalState) (f a : Val) (q : RSeq) (v : Val),
    rseqOf a = some q → runM (evalPrim ap .list_filter_map [f, a]) p s = .ok (v, s') →
    runM (do return (← rbListFilterMap ap f q).val) p s = .ok (v, s')

def RLListHeadD : Prop :=
  ∀ (a : Val) (q : RSeq) d v, rseqOf a = some q → RRan .list_head_d [a, d] v → v = rbListHeadD q d

def RLArrayToList : Prop :=
  ∀ (a : Val) (q : RSeq) v, rseqOf a = some q → RRan .array_to_list [a] v → v = (rbArrayToList q).val

def RLArrayExtract : Prop :=
  ∀ (a : Val) (q : RSeq) (i j : Nat) v, rseqOf a = some q → RRan .array_extract [a, .nat i, .nat j] v →
    v = .array (rbArrayExtract q i j).toArray

theorem rbAll_eq (ap : Val → List Val → EvalM Val) (f : Val) :
    ∀ xs : List Val, rbAll ap f xs = jAll ap f xs
  | [] => rfl
  | x :: xs => by
    simp only [rbAll, jAll, jNot, rbYieldBool_eq, rbAll_eq ap f xs]
    congr 1

theorem rbAny_eq (ap : Val → List Val → EvalM Val) (f : Val) :
    ∀ xs : List Val, rbAny ap f xs = jAny ap f xs
  | [] => rfl
  | x :: xs => by
    simp only [rbAny, jAny, rbYieldBool_eq, rbAny_eq ap f xs]

theorem rbSelect_eq (ap : Val → List Val → EvalM Val) (f : Val) :
    ∀ (out xs : List Val), rbSelect ap f out xs = jFilterLoop ap f out xs
  | out, [] => by simp [rbSelect, jFilterLoop, frozen]
  | out, x :: xs => by
    simp only [rbSelect, jFilterLoop, rbYieldBool_eq]
    congr 1; funext b
    cases b
    · simp [rbSelect_eq ap f out xs]
    · simp [rbSelect_eq ap f (out ++ [x]) xs, jArrayListAdd]

theorem rbFilterMapLoop_eq (ap : Val → List Val → EvalM Val) (f : Val) :
    ∀ (out xs : List Val), rbFilterMapLoop ap f out xs =
      (do let rs ← xs.mapM (fun x => do optOf (← ap f [x])); pure (out ++ rs.filterMap id))
  | out, [] => by simp [rbFilterMapLoop]
  | out, x :: xs => by
    simp only [rbFilterMapLoop, rbYield, List.mapM_cons, bind_assoc, pure_bind]
    congr 1; funext y
    congr 1; funext o
    cases o with
    | none =>
      simp only [rbIsNone, Option.isNone_none, ↓reduceIte]
      rw [rbFilterMapLoop_eq ap f out xs]
      simp
    | some z =>
      simp only [rbIsNone, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, rbValue,
        Option.getD_some]
      rw [rbFilterMapLoop_eq ap f (out ++ [z]) xs]
      simp

theorem rbSameKind_val (q : RSeq) (ys : List Val) : (rbSameKind q ys).val = seqVal q.isArray ys := by
  cases q <;> simp [rbSameKind, RSeq.val, RSeq.isArray, seqVal]

theorem rlink_list_all : RLListAll := by
  intro ap p s s' a f q v hq h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨xs, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  rw [rseqOf_elems hq] at h1; cases h1
  obtain ⟨bs, s3, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
  obtain ⟨rfl, rfl⟩ := runM_pure_ok' h4
  have hq' : rbListAll ap f q = jAll ap f q.elems := by
    cases q <;> exact rbAll_eq ap f _
  obtain ⟨s'', h5⟩ := jAll_prefix ap f p _ s bs _ h3
  refine ⟨s'', ?_⟩
  rw [hq']
  exact runM_bind_ok _ _ _ _ _ _ h5

theorem rlink_list_any : RLListAny := by
  intro ap p s s' a f q v hq h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨xs, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  rw [rseqOf_elems hq] at h1; cases h1
  obtain ⟨bs, s3, h3, h4⟩ := runM_bind_inv _ _ _ _ _ _ h2
  obtain ⟨rfl, rfl⟩ := runM_pure_ok' h4
  have hq' : rbListAny ap f q = jAny ap f q.elems := by
    cases q <;> exact rbAny_eq ap f _
  obtain ⟨s'', h5⟩ := jAny_prefix ap f p _ s bs _ h3
  refine ⟨s'', ?_⟩
  rw [hq']
  exact runM_bind_ok _ _ _ _ _ _ h5

theorem rlink_list_filter : RLListFilter := by
  intro ap p s s' f a q v hq h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨xs, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  rw [rseqOf_elems hq] at h1; cases h1
  have e : (do return (← rbListFilter ap f q).val : EvalM Val) =
      (do let keep ← decideAll ap f q.elems
          return seqVal q.isArray ((q.elems.zip keep).filter (fun (x : Val × Bool) => x.2)
            |>.map (fun (x : Val × Bool) => x.1))) := by
    simp only [rbListFilter, rbSelect_eq, jFilterLoop_eq, rbSeqA_elems, bind_assoc, pure_bind,
      rbSameKind_val, List.nil_append]
  rw [e]
  exact h2

theorem rlink_list_filter_map : RLListFilterMap := by
  intro ap p s s' f a q v hq h
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨xs, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  rw [rseqOf_elems hq] at h1; cases h1
  have e : (do return (← rbListFilterMap ap f q).val : EvalM Val) =
      (do let rs ← q.elems.mapM (fun x => do optOf (← ap f [x]))
          return seqVal q.isArray (rs.filterMap id)) := by
    simp only [rbListFilterMap, rbFilterMapLoop_eq, rbSeqA_elems, bind_assoc, pure_bind,
      rbSameKind_val, List.nil_append]
  rw [e]
  exact h2

theorem rlink_list_head_d : RLListHeadD := by
  rintro a q d v hq ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  obtain ⟨-, hs⟩ := rseqOf_some hq
  unfold evalPrimArms at h; dsimp only at h
  obtain ⟨⟨xs, arr⟩, s1, h1, h2⟩ := runM_bind_inv _ _ _ _ _ _ h
  rw [hs] at h1; cases h1
  rw [(runM_pure_ok' h2).1]
  cases q with
  | arr xs => cases xs <;> simp [rbListHeadD]
  | chain xs => cases xs <;> simp [rbListHeadD]

theorem rlink_array_to_list : RLArrayToList := by
  rintro a q v hq ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h
  cases a <;> simp [rseqOf] at hq <;> subst hq <;> dsimp only at h
  · rw [(runM_pure_ok' h).1]; simp [rbArrayToList, RSeq.val, rbArrayOfListLoop_eq]
  · rw [(runM_pure_ok' h).1]; simp [rbArrayToList, RSeq.val]

theorem rlink_array_extract : RLArrayExtract := by
  rintro a q i j v hq ⟨ap, p, s, s', h⟩
  have h := evalPrim_ok _ _ _ _ _ _ _ h
  unfold evalPrimArms at h
  cases a <;> simp [rseqOf] at hq <;> subst hq <;> dsimp only [arrayOf, natOf] at h <;>
    simp only [pure_bind] at h <;> rw [(runM_pure_ok' h).1] <;>
    simp only [rbArrayExtract, rbArrayRange, rbSeqA_eq] <;> congr 1 <;>
    apply Array.ext' <;> simp only [Array.toList_extract, List.extract] <;> split <;>
    simp_all [List.take_eq_nil_iff] <;> omega

end Correctness.EndToEnd
