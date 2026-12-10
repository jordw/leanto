import Leanto
import CorpusHard.Policy.Rbac

/-! # Policy: matching permissions (hard corpus, program 11, second module)

The matching half of the RBAC policy: a wildcard pattern covers a permission
name, and the checks built on it (the effective permissions, `allowed`, the
roles that grant a permission, the decision word). `covers` takes the prefix of a
wildcard pattern with `String.length`, which leanto does not yet lower (see
the report), so these definitions are in their own module; the role graph and
its cycle check stay in `CorpusHard.Policy.Rbac`.

The rules are the ones `Rbac` states: a grant covers a name when the pattern is
the name, `*`, or `prefix.*` with the name's rest being one segment; denies
override grants; a user with no roles is refused. -/

namespace Rbac

open Std

/-- Whether a permission pattern covers a permission name. -/
def covers (pat perm : String) : Bool :=
  if pat == "*" then true
  else if pat.endsWith ".*" then
    let prefixName := pat.dropEnd 1
    perm.startsWith prefixName && !(perm.drop prefixName.length).contains '.'
  else pat == perm

/-- The effective permissions of a user: the grants of the effective roles,
minus the permissions a deny covers, as a sorted set. -/
@[leanto] def effectivePerms (rules : List (String × Rule)) (inherits : List (String × String))
    (roles : List String) : List String :=
  let eff := effectiveRoles inherits roles
  let mine := rulesOf rules eff
  let grants := mine.filter (fun r => !r.deny) |>.map (·.perm)
  let denies := mine.filter (fun r => r.deny) |>.map (·.perm)
  let kept : TreeSet String := grants.foldl (fun s g =>
    if denies.any (fun d => covers d g) then s else s.insert g) {}
  kept.toList

/-- Whether a user may perform `perm`: some effective role grants a pattern
that covers it, and no effective role denies it. -/
@[leanto] def allowed (rules : List (String × Rule)) (inherits : List (String × String))
    (roles : List String) (perm : String) : Bool :=
  let eff := effectiveRoles inherits roles
  let mine := rulesOf rules eff
  let granted := mine.any (fun r => !r.deny && covers r.perm perm)
  let denied := mine.any (fun r => r.deny && covers r.perm perm)
  granted && !denied

/-- The roles that grant a permission directly (no inheritance), by name, in the
order listed. -/
@[leanto] def grantingRoles (rules : List (String × Rule)) (perm : String) : List String :=
  (rules.filter fun (_, r) => !r.deny && covers r.perm perm).map (·.1) |>.eraseDups

/-- The access decision as a word, for the audit log: `allow`, `deny`, or
`no-roles` for a user with no roles at all. -/
@[leanto] def decisionWord (rules : List (String × Rule)) (inherits : List (String × String))
    (roles : List String) (perm : String) : String :=
  if roles.isEmpty then "no-roles"
  else if allowed rules inherits roles perm then "allow" else "deny"

/-- Whether two users with the same role lists get the same permissions:
always true, since effective permissions depend on the roles only. A host
asserts this before caching by role set. -/
@[leanto] def sameRolesSamePerms (rules : List (String × Rule)) (inherits : List (String × String))
    (a b : List String) : Bool :=
  if a.eraseDups.length == b.eraseDups.length && a.all (fun r => b.contains r) then
    effectivePerms rules inherits a == effectivePerms rules inherits b
  else true

end Rbac
