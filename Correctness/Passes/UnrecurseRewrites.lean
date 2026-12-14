import Correctness.Passes.UnrecurseMachine
import Correctness.Passes.UnrecurseSelf

/-!
# Unrecurse: what the rewrite writes

`Rewrites` relates a block of the original function to the code the pass puts in its loop for
it (`rewrite`, then `atBases unwindFrom`, then `dropSitePushes` with one site), before the
final renaming of the `·` placeholders: a site becomes pushes and a jump to the top of the
loop, a statement with no self call stays, with each `return v` replaced by a copy of the
unwinding loop (`Base`). The names come as data: `Ctx`.
-/

namespace Correctness.Passes.UR

open Leanto.IR Leanto.IR.Eval Correctness.Eval Correctness.Passes

/-- What the rewrite of one function fixes: the function, the depth variable, the sites (in
order), the type of each local, and the names of the original function (`On`). -/
structure Ctx where
  fd : FnDecl
  depth : String
  sites : List Site
  tyOf : String → Option Ty
  On : String → Bool

/-- The names a frame's continuation may hold: the original function's, and the variables
that receive the calls' results. -/
def Ctx.OnR (c : Ctx) (n : String) : Prop := c.On n = true ∨ ∃ st ∈ c.sites, n = st.rv

/-- With one site, frames need no site number. -/
def Ctx.single (c : Ctx) : Bool := c.sites.length == 1

/-- A copy of the unwinding loop at a base case returning `v`, its names fresh. -/
def BaseCopy (c : Ctx) (v : Expr) (B : List Stmt) : Prop :=
  ∃ result site names, B = copyBlock c.tyOf c.fd.ret c.depth c.sites c.single v result site names ∧
    NamesFit c.fd.ret result c.sites names ∧ (copyNames result site names).Nodup ∧
    ∀ k ∈ copyNames result site names, ¬ c.On k ∧ k ≠ c.depth ∧ k ≠ "site·stack" ∧
      (∀ v, k ≠ stackOf v) ∧ ∀ st ∈ c.sites, k ≠ st.rv

mutual
/-- A block with no self call, its `return`s replaced by copies of the unwinding loop. -/
inductive BaseB (c : Ctx) : List Stmt → List Stmt → Prop
  | nil : BaseB c [] []
  | cons {s : Stmt} {s' : List Stmt} {rest rest' : List Stmt} :
      BaseS c s s' → BaseB c rest rest' → BaseB c (s :: rest) (s' ++ rest')

inductive BaseS (c : Ctx) : Stmt → List Stmt → Prop
  | ret {v : Expr} {B : List Stmt} : BaseCopy c v B → BaseS c (.return_ v) B
  | if_ {x : Expr} {t t' e e' : List Stmt} : BaseB c t t' → BaseB c e e' →
      BaseS c (.if_ x t e) [.if_ x t' e']
  | match_ {sc : Expr} {ty : Ty} {arms arms' : List Arm} {d d' : Option (List Stmt)} :
      BaseArms c arms arms' → BaseOpt c d d' → BaseS c (.match_ sc ty arms d) [.match_ sc ty arms' d']
  | other {s : Stmt} : (∀ v, s ≠ .return_ v) → (∀ x t e, s ≠ .if_ x t e) →
      (∀ sc ty arms d, s ≠ .match_ sc ty arms d) → BaseS c s [s]

inductive BaseArms (c : Ctx) : List Arm → List Arm → Prop
  | nil : BaseArms c [] []
  | cons {k : String} {bs : List (String × String)} {b b' : List Stmt} {arms arms' : List Arm} :
      BaseB c b b' → BaseArms c arms arms' → BaseArms c (.mk k bs b :: arms) (.mk k bs b' :: arms')

inductive BaseOpt (c : Ctx) : Option (List Stmt) → Option (List Stmt) → Prop
  | none : BaseOpt c none none
  | some {b b' : List Stmt} : BaseB c b b' → BaseOpt c (some b) (some b')
end

/-- The parameters a site's call changes, with their new values (`rewriteSite`'s `moved`). -/
def moved (params : List String) (args : List Expr) : List (String × Expr) :=
  (params.zip args).filter fun (p, a) => match a with
    | .var q => q != p
    | _ => true

/-- The assignment of the changed parameters, if any. -/
def rebind (params : List String) (args : List Expr) : List Stmt :=
  if (moved params args).isEmpty then [] else [Stmt.assign (moved params args)]

/-- The code of a (non-tail) site `i`: push the saved variables and the site number, one
level deeper, the new arguments, back to the top of the loop. -/
def siteCode (c : Ctx) (i : Nat) (st : Site) (args : List Expr) : List Stmt :=
  (st.saved.map fun v => Stmt.assign [(stackOf v, .prim .stack_push [.var (stackOf v), .var v])]) ++
  (if c.single then [] else
    [Stmt.assign [("site·stack", .prim .stack_push [.var "site·stack", nat i])]]) ++
  [.assign [(c.depth, .prim .nat_add [.var c.depth, nat 1])]] ++
  rebind (c.fd.params.map (·.1)) args ++ [.continue_]

/-- The names a statement binds in the rest of its block. -/
def bindsOf : Stmt → List String
  | .let_ n _ _ | .var_ n _ _ | .declare n _ => [n]
  | _ => []

mutual
/-- `bl'` is the loop's code for the block `bl` of the original function, `bound` the names
bound before it. -/
inductive Rewrites (c : Ctx) : List String → List Stmt → List Stmt → Prop
  | nil {bound : List String} : Rewrites c bound [] []
  | site {bound : List String} {s : Stmt} {rest : List Stmt} {e e' : Expr}
      {rebuild : Expr → Stmt} {args : List Expr} {i : Nat} {st : Site} :
      siteExpr? c.fd.name s = some (e, rebuild) → holeSelf c.fd.name st.rv e = (e', some args) →
      c.sites[i]? = some st → st.cont = rebuild e' :: rest →
      (∀ x ∈ refsB st.cont, x ∈ bound → x ≠ st.rv → x ∈ st.saved) →
      (∀ x ∈ st.saved, x ∈ bound) → st.saved.Nodup →
      ends st.cont = true → selfCallsBlock c.fd.name st.cont = some 0 →
      Rewrites c bound (s :: rest) (siteCode c i st args)
  | tail {bound : List String} {s : Stmt} {e : Expr} {rebuild : Expr → Stmt} {rv : String}
      {args : List Expr} :
      siteExpr? c.fd.name s = some (e, rebuild) → holeSelf c.fd.name rv e = (.var rv, some args) →
      rebuild (.var rv) = .return_ (.var rv) →
      Rewrites c bound [s] (rebind (c.fd.params.map (·.1)) args ++ [.continue_])
  | if_ {bound : List String} {x : Expr} {t t' e e' rest rest' : List Stmt} :
      selfCallsExpr c.fd.name x = some 0 → Rewrites c bound t t' → Rewrites c bound e e' →
      Rewrites c bound rest rest' → Rewrites c bound (.if_ x t e :: rest) (.if_ x t' e' :: rest')
  | match_ {bound : List String} {sc : Expr} {ty : Ty} {arms arms' : List Arm}
      {d d' : Option (List Stmt)} {rest rest' : List Stmt} :
      selfCallsExpr c.fd.name sc = some 0 → RewritesArms c bound arms arms' → RewritesOpt c bound d d' →
      Rewrites c bound rest rest' → Rewrites c bound (.match_ sc ty arms d :: rest) (.match_ sc ty arms' d' :: rest')
  | plain {bound : List String} {s : Stmt} {s' rest rest' : List Stmt} :
      selfCallsStmt c.fd.name s = some 0 → BaseS c s s' → Rewrites c (bindsOf s ++ bound) rest rest' →
      Rewrites c bound (s :: rest) (s' ++ rest')

inductive RewritesArms (c : Ctx) : List String → List Arm → List Arm → Prop
  | nil {bound : List String} : RewritesArms c bound [] []
  | cons {bound : List String} {k : String} {bs : List (String × String)} {b b' : List Stmt}
      {arms arms' : List Arm} : Rewrites c (bs.map (·.2) ++ bound) b b' → RewritesArms c bound arms arms' →
      RewritesArms c bound (.mk k bs b :: arms) (.mk k bs b' :: arms')

inductive RewritesOpt (c : Ctx) : List String → Option (List Stmt) → Option (List Stmt) → Prop
  | none {bound : List String} : RewritesOpt c bound none none
  | some {bound : List String} {b b' : List Stmt} : Rewrites c bound b b' → RewritesOpt c bound (some b) (some b')
end

end Correctness.Passes.UR
