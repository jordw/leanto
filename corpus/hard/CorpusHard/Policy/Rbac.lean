import Leanto
import Std.Data.TreeSet
import Std.Data.HashMap

/-! # Policy: role-based access control (hard corpus, program 11)

Access is granted to roles, and users have roles. Roles inherit from other
roles: an `editor` inherits from `viewer`, so an editor has every permission a
viewer has. A permission is a dotted name, `invoice.read`. Three rules decide
an access check, and they are the ones an audit asks about:

1. **Inheritance is transitive and finite.** A role's effective grants are its
   own grants plus the effective grants of every role it inherits from, all the
   way up. A cycle in the inheritance graph is a configuration error: it is
   reported (`hasCycle`), and the closure stops at the cycle's edge instead of
   looping. The closure is bounded by the number of roles.
2. **Denies override grants.** A `deny` on a permission, held by any of the
   user's effective roles, refuses the permission even when another role
   grants it. A deny on `invoice.*` covers `invoice.read`.
3. **Unknown is refusal.** A permission no role grants is refused, and so is
   a user with no roles.

The effective permissions of a user are returned as a sorted set, so the
audit report lists them in the same order every time.

Wildcards are one level only: `invoice.*` matches `invoice.` followed by any
single name, and `*` on its own matches everything. A pattern never matches a
name it does not cover.
-/

namespace Rbac

open Std

/-- A grant or a deny: the permission pattern it names. -/
structure Rule where
  perm : String
  deny : Bool
  deriving Repr

/-- One step of the inheritance closure: the roles reached from `frontier`
through `inherits` (a list of (child, parent) pairs), not yet in `seen`. -/
def step (inherits : List (String × String)) (frontier seen : List String) : List String :=
  (inherits.filterMap fun (child, parent) =>
    if frontier.contains child && !seen.contains parent then some parent else none).eraseDups

/-- All the roles a set of roles reaches through inheritance, bounded by
`fuel` rounds (the number of roles is always enough). -/
def closure (inherits : List (String × String)) : Nat → List String → List String → List String
  | 0, _, seen => seen
  | _ + 1, [], seen => seen
  | fuel + 1, frontier, seen =>
    let next := step inherits frontier seen
    closure inherits fuel next (seen ++ next)

/-- The roles a user holds, with everything they inherit. -/
def effectiveRoles (inherits : List (String × String)) (roles : List String) : List String :=
  let start := roles.eraseDups
  closure inherits (inherits.length + roles.length + 1) start start

/-- The rules of every effective role, in the order the roles are listed. -/
def rulesOf (rules : List (String × Rule)) (roles : List String) : List Rule :=
  rules.filterMap fun (role, r) => if roles.contains role then some r else none

/-- The number of effective roles of a user. -/
@[leanto] def effectiveRoleCount (inherits : List (String × String)) (roles : List String) : Nat :=
  (effectiveRoles inherits roles).length

/-- Whether the inheritance graph has a cycle through `role`: `role` is
reachable from its own parents. -/
def reachesItself (inherits : List (String × String)) (role : String) : Bool :=
  let parents := inherits.filterMap fun (c, p) => if c == role then some p else none
  (closure inherits (inherits.length + 1) parents parents).contains role

/-- Whether any role in the graph inherits from itself, directly or not. -/
@[leanto] def hasCycle (inherits : List (String × String)) : Bool :=
  (inherits.map (·.1)).any (reachesItself inherits)

/-- A map from each role to the number of its direct grants, for a report.
Looked up by role name; roles with no grants are absent (0). -/
@[leanto] def grantCount (rules : List (String × Rule)) (role : String) : Nat :=
  let m : HashMap String Nat := rules.foldl (fun m (r, rule) =>
    if rule.deny then m else m.insert r (m.getD r 0 + 1)) {}
  m.getD role 0

/-- Whether a permission pattern is well formed: a name, `*`, or a name ending
in `.*`. Anything else (an empty name, a wildcard in the middle) is refused at
configuration time. -/
@[leanto] def wellFormedPattern (pat : String) : Bool :=
  if pat == "*" then true
  else if pat.endsWith ".*" then
    let base := pat.dropEnd 2
    !base.isEmpty && !base.contains '*' && !base.contains ' '
  else !pat.isEmpty && !pat.contains '*' && !pat.contains ' '

end Rbac
