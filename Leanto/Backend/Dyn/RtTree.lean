import Leanto.Backend.Dyn.Rt
/-!
# The statements of a runtime, as they are written

`Stm` is what the runtimes of Python, Ruby and Java are trees of: `St` (Rt.lean), which the proofs are about, with what only the printers need,
types (`T`) among them, and with the statements that the proofs have no word for.
-/
namespace Leanto.Backend.Dyn.Rt
open Check.Read

inductive Stm (T : Type) where
  /-- with the type of a variable that is new -/
  | set (x : String) (t : Option T) (e : X)
  /-- `a, b = e` -/
  | unpack (xs : List String) (e : X)
  /-- `x.append(e)` -/
  | push (x : String) (e : X)
  | run (e : X)
  /-- `x[i] = e`, `x.f = e` -/
  | setAt (x : String) (i e : X)
  | setF (x f : String) (e : X)
  | ret (e : X)
  /-- `bare`: without the exception that is being handled -/
  | raise (e : X) (bare : Bool := false)
  | cont
  | ifS (q : X) (a b : List (Stm T))
  | whileS (q : X) (b : List (Stm T))
  | forS (x : String) (e : X) (b : List (Stm T))
  | tryS (b : List (Stm T)) (cs : List String) (h : List (Stm T))
  deriving Inhabited

/-- None: a statement that the proofs have no word for. -/
partial def Stm.erase {T : Type} : Stm T → Option St
  | .set x _ e => some (.set x e) | .unpack xs e => some (.unpack xs e) | .push x e => some (.push x e) | .run e => some (.run e)
  | .setAt x i e => some (.setAt x i e) | .ret e => some (.ret e) | .raise e false => some (.raise e)
  | .ifS q a b => return .ifS q (← a.mapM erase) (← b.mapM erase)
  | .whileS q b => return .whileS q (← b.mapM erase) | .forS x e b => return .forS x e (← b.mapM erase)
  | .tryS b [c] h => return .tryS (← b.mapM erase) c (← h.mapM erase)
  | .setF .. | .cont | .raise _ true | .tryS .. => none

end Leanto.Backend.Dyn.Rt
