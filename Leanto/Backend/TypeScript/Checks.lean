import Leanto.Backend.TypeScript.TSTree
import Leanto.Verification.JS
/-!
# The checks of what a caller passes: how they are written

For each type that an exported function takes, a file has a function that says whether a value is one: `isRule(_v)`. It asks about the
parts with the functions of their types, and of a recursive type with itself. `checkBody` is what it is written as; ChecksProof.lean
shows that a value which holds one of Lean's is let through.
-/
namespace Leanto.Backend.TypeScript
open Leanto.Core Leanto.Verification
open Check.Read (X S sameX)
attribute [local instance high] Names.dec

def Ty.same : Ty → Ty → Bool
  | .nat, .nat | .int, .int | .str, .str | .char, .char => true
  | .u a, .u b => Nat.beq a b
  | .arr a, .arr b => Ty.same a b
  | .data a, .data b => Names.same a b
  | .fn a b, .fn c d => Ty.same a c && Ty.same b d
  | _, _ => false
theorem Ty.same_eq {a b : Ty} (h : Ty.same a b = true) : a = b := by
  induction a generalizing b with
  | nat | int | str | char => cases b <;> first | rfl | cases h
  | u a => cases b <;> first | rw [Nat.eq_of_beq_eq_true h] | cases h
  | arr a ih => cases b <;> first | rw [ih h] | cases h
  | data a => cases b <;> first | (simp only [Ty.same, Names.same_eq, beq_iff_eq] at h; rw [h]) | cases h
  | fn a c ih ih' => cases b <;> first | (simp only [Ty.same, Bool.and_eq_true] at h; rw [ih h.1, ih' h.2]) | cases h

/-! ## What is written -/

/-- The function that asks whether something is of a type. -/
abbrev Checkers := List (Ty × String)
/-- The function of rt.ts that asks it. -/
def rtCheck : Ty → Option String
  | .nat => some "isNat" | .int => some "isInt" | .str => some "isStr" | .char => some "isChar"
  | .u 8 => some "isU8" | .u 16 => some "isU16" | .u 32 => some "isU32" | .u 64 => some "isU64"
  | .data l => if l = "Bool" then some "isBool" else none
  | _ => none
/-- Whether `e` is a `t`. -/
def ask (T : Checkers) (t : Ty) (e : X) : Option X :=
  match rtCheck t with
  | some c => some (.call (.mem (.id "rt") c) [e])
  | none => match t with
    | .fn .. => some (.bin "===" (.un "typeof" e) (.str "function"))
    | t => (T.find? fun p => Ty.same p.1 t).map fun p => .call (.id p.2) [e]
def ands (a : X) (xs : List X) : X := xs.foldl (.bin "&&") a
def ors : List X → X
  | [] => X.bool false
  | a :: xs => xs.foldl (.bin "||") a
def asks (T : Checkers) (v : X) : List (String × Ty) → Option (List X)
  | [] => some []
  | (f, t) :: fs => match ask T t (.mem v f), asks T v fs with | some a, some as => some (a :: as) | _, _ => none
/-- Which constructor it is, and that it has that one's fields. -/
def askCtors (T : Checkers) (v : X) : List (String × List (String × Ty)) → Option (List X)
  | [] => some []
  | (c, fs) :: cs => match asks T v fs, askCtors T v cs with | some as, some r => some (ands (.bin "===" (.mem v "tag") (.str c)) as :: r) | _, _ => none
def vX : X := .id "_v"
def isObj : X := .bin "===" (.un "typeof" vX) (.str "object")
def isArr : X := .call (.mem (.id "Array") "isArray") [vX]
def notNull : X := .bin "!==" vX (.sym "null")
def eqNull : X := .bin "===" vX (.sym "null")
/-- `[l]`: a list's rest is of the list's type. -/
def isRest (l : String) : Ty → Bool | .data m => Names.same m l | _ => false
/-- The fields that are of the type `l` itself, and the others. -/
def selfs (l : String) (fs : List (String × Ty)) : List (String × Ty) := fs.filter fun p => isRest l p.2
def others (l : String) (fs : List (String × Ty)) : List (String × Ty) := fs.filter fun p => !isRest l p.2
/-- Those that are of the type itself are asked about later. -/
def pushes (l : String) (fs : List (String × Ty)) : List S := (selfs l fs).map fun p => pushS "_todo" (.mem vX p.1)
def pushesOf (l : String) : List (String × List (String × Ty)) → List S
  | [] => []
  | (c, fs) :: cs => (if (selfs l fs).isEmpty then [] else [.ifS (.bin "===" (.mem vX "tag") (.str c)) (pushes l fs) []]) ++ pushesOf l cs
/-- `turn`, for `_v` and for everything that it puts into `_todo`. -/
def goes (turn : List S) : List S :=
  [.decl "_todo" "const" (some (.arr [vX])), .decl "_i" "let" (some (.int 0)),
    .whileS (.bin "<" (.id "_i") (.mem (.id "_todo") "length"))
      (.set "_v" (.idx (.id "_todo") (.id "_i")) :: .set "_i" (.bin "+" (.id "_i") (.int 1)) :: turn), .ret (X.bool true)]
/-- The code that asks whether `v` is a `t`. Of a list it goes round a loop, for a call for each element would be too deep; and so of what
has parts of its own type. -/
def checkBody (D : Types) (T : Checkers) (t : Ty) : Option (List S) :=
  let no : S := .ret (X.bool false)
  match t with
  | .arr a => (ask T a (.idx vX (.id "_i"))).map fun q =>
    [.ifS (.un "!" isArr) [no] [], .decl "_i" "let" (some (.int 0)),
      .whileS (.bin "<" (.id "_i") (.mem vX "length")) [.ifS (.un "!" q) [no] [], .set "_i" (.bin "+" (.id "_i") (.int 1))], .ret (X.bool true)]
  | .data l => match Names.look l D with
    | some ⟨.enum, cs⟩ => some [.ret (ors (cs.map fun (c, _) => .bin "===" vX (.str c)))]
    | some ⟨.opt, [_, (_, [(_, a)])]⟩ => (ask T a vX).map fun q => [.ret (.bin "||" eqNull q)]
    | some ⟨.pair, [(_, [(_, a), (_, b)])]⟩ => match ask T a (.idx vX (.int 0)), ask T b (.idx vX (.int 1)) with
      | some p, some q => some [.ret (ands isArr [.bin "===" (.mem vX "length") (.int 2), p, q])]
      | _, _ => none
    | some ⟨.struct, [(_, fs)]⟩ => (asks T vX fs).map fun qs => [.ret (ands isObj (notNull :: qs))]
    | some ⟨.union, cs⟩ => if cs.all fun c => (selfs l c.2).isEmpty then (askCtors T vX cs).map fun qs => [.ret (ands isObj [notNull, ors qs])]
      else (askCtors T vX (cs.map fun c => (c.1, others l c.2))).map fun qs =>
        goes (.ifS (.un "!" (ands isObj [notNull, ors qs])) [no] [] :: pushesOf l cs)
    | some ⟨.nul, [_, (_, fs)]⟩ =>
      let plain := if (selfs l fs).isEmpty then (asks T vX fs).map fun qs => [.ret (.bin "||" eqNull (ands isObj qs))]
        else (asks T vX (others l fs)).map fun qs => goes (.ifS eqNull [.cont] [] :: .ifS (.un "!" (ands isObj qs)) [no] [] :: pushes l fs)
      match fs with
      | [(h, a), (r, b)] => if isRest l b && !isRest l a then
          (ask T a (.mem vX h)).map fun q => [.whileS notNull [.ifS (.un "!" (.bin "&&" isObj q)) [no] [], .set "_v" (.mem vX r)], .ret (X.bool true)]
        else plain
      | _ => plain
    | _ => none
  | _ => none
/-- `isT(x)`, asked by way of `rt.asked("T", x, isT)`: a value that a function of the program gave isn't asked about again. -/
def isAsked (T : Checkers) (t : Ty) (x : String) : X → Bool
  | .call (.mem (.id r) m) [.str _, .id y, .id c] => Names.same r "rt" && Names.same m "asked" && Names.same y x && (rtCheck t).isNone && T.any fun p => Ty.same p.1 t && Names.same p.2 c
  | _ => false
/-- `rt.refused("…", "…", x)`, which throws: what the message says is for who reads it. -/
def isRefusal (x : String) : X → Bool
  | .call (.mem (.id r) m) [.str _, .str _, .id y] => Names.same r "rt" && Names.same m "refused" && Names.same y x
  | _ => false
/-- `if (!isT(x)) { return rt.refused(…, x); }`, for each argument, and then `last`. -/
def guarded (T : Checkers) (last : S → Bool) : List (String × Ty) → List S → Bool
  | [], b => match b with | [s] => last s | _ => false
  | (x, t) :: ps, b => match b with
    | .ifS (.un "!" q) [.ret e] [] :: ss => isRefusal x e && (isAsked T t x q || match ask T t (.id x) with | some p => sameX p q | none => false) && guarded T last ps ss
    | _ => false

end Leanto.Backend.TypeScript
