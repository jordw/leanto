import Leanto

/-! # Policy: attribute-based access control (hard corpus, program 12)

A document system decides each request from the attributes of the user, the
document and the request. The policy is a list of rules; each rule has an
effect (`permit` or `deny`), an action it applies to, and a condition: a
boolean expression over attributes. Three rules of the combining algorithm are
the business's:

1. **Deny overrides.** If any applicable rule denies, the request is denied,
   even when another rule permits it.
2. **Permit needs a permit.** A request is permitted only when some applicable
   rule permits it and none denies it.
3. **Not applicable is refusal.** A request no rule applies to is refused, and
   the answer says why (`not-applicable`), so an audit can tell the two apart.

Attributes are strings, as they arrive in the request: `role`, `dept`,
`classification` (a number from 0 to 4, read as a word), `frozen` (`true` or
`false`), `owner` (the user's id) and `creator`. A condition that names an
attribute the request does not carry is false, not an error: a missing
attribute never grants anything.

Conditions are expressions:

* `attr k` the value of attribute `k` (none if missing);
* `lit s` a string literal;
* `eq a b`, `in a [s, ...]` (membership in a list of strings);
* `le a b` for two classifications, compared as numbers;
* `and`, `or`, `not`.

Every expression is evaluated by one recursive function, so an audit can
replay any decision from its inputs.
-/

namespace Abac

/-- The value an expression produces: a string, a boolean, or nothing (an
attribute that is missing). -/
inductive Val where
  | str (s : String)
  | bool (b : Bool)
  | none
  deriving Repr

/-- A condition over the request's attributes. -/
inductive Expr where
  | attr (key : String)
  | lit (s : String)
  | eq (a b : Expr)
  | le (a b : Expr)
  | inList (a : Expr) (choices : List String)
  | and (a b : Expr)
  | or (a b : Expr)
  | not (a : Expr)
  deriving Repr

/-- The effect of a rule. -/
inductive Effect where
  | permit
  | deny
  deriving DecidableEq, Repr

/-- A rule: its effect, the action it covers (`*` for all), and its
condition. -/
structure Rule where
  name : String
  effect : Effect
  action : String
  cond : Expr

/-- The attributes of a request, by name. -/
abbrev Attrs := List (String × String)

/-- The string value of an attribute, if the request carries it. -/
def lookup (attrs : Attrs) (key : String) : Val :=
  match attrs.find? (fun p => p.1 == key) with
  | some (_, v) => .str v
  | none => .none

/-- The numeric value of a string value, if it is a whole number. -/
def numOf : Val → Option Nat
  | .str s => s.toNat?
  | _ => none

/-- Evaluates an expression over the attributes. Comparisons on missing values
are false; `not` of a missing value is true, which is why `attr` rules must
check presence first. -/
def eval (attrs : Attrs) : Expr → Val
  | .attr k => lookup attrs k
  | .lit s => .str s
  | .eq a b =>
    match eval attrs a, eval attrs b with
    | .str x, .str y => .bool (x == y)
    | _, _ => .bool false
  | .le a b =>
    match numOf (eval attrs a), numOf (eval attrs b) with
    | some x, some y => .bool (x ≤ y)
    | _, _ => .bool false
  | .inList a choices =>
    match eval attrs a with
    | .str x => .bool (choices.contains x)
    | _ => .bool false
  | .and a b =>
    match eval attrs a, eval attrs b with
    | .bool x, .bool y => .bool (x && y)
    | _, _ => .bool false
  | .or a b =>
    match eval attrs a, eval attrs b with
    | .bool x, .bool y => .bool (x || y)
    | .bool true, _ => .bool true
    | _, .bool true => .bool true
    | _, _ => .bool false
  | .not a =>
    match eval attrs a with
    | .bool x => .bool (!x)
    | _ => .bool false

/-- Whether an expression holds for the attributes. -/
def holds (attrs : Attrs) (e : Expr) : Bool :=
  match eval attrs e with
  | .bool b => b
  | _ => false

/-- Whether a rule applies to a request's action. -/
def appliesTo (r : Rule) (action : String) : Bool :=
  r.action == "*" || r.action == action

/-- The built-in document policy. The order of rules is the order the audit
prints them in. -/
def documentPolicy : List Rule := [
  { name := "viewers-read-low-class", effect := .permit, action := "read",
    cond := .and (.inList (.attr "role") ["viewer", "editor", "owner"])
      (.le (.attr "classification") (.lit "2")) },
  { name := "editors-read-any-class", effect := .permit, action := "read",
    cond := .and (.eq (.attr "role") (.lit "editor")) (.le (.attr "classification") (.lit "4")) },
  { name := "frozen-blocks-writes", effect := .deny, action := "write",
    cond := .eq (.attr "frozen") (.lit "true") },
  { name := "same-dept-writes", effect := .permit, action := "write",
    cond := .and (.inList (.attr "role") ["editor", "owner"])
      (.eq (.attr "dept") (.attr "docDept")) },
  { name := "owners-delete", effect := .permit, action := "delete",
    cond := .eq (.attr "role") (.lit "owner") },
  { name := "frozen-blocks-delete", effect := .deny, action := "delete",
    cond := .eq (.attr "frozen") (.lit "true") },
  { name := "nobody-touches-classified-5", effect := .deny, action := "*",
    cond := .eq (.attr "classification") (.lit "5") }
]

/-- The outcome of a decision. -/
inductive Decision where
  | permit
  | deny
  | notApplicable
  deriving DecidableEq, Repr

/-- The decision name for an audit log. -/
def Decision.name : Decision → String
  | .permit => "permit"
  | .deny => "deny"
  | .notApplicable => "not-applicable"

/-- The rules that apply to the request and hold for it, with their effects. -/
def matching (policy : List Rule) (action : String) (attrs : Attrs) : List Rule :=
  policy.filter fun r => appliesTo r action && holds attrs r.cond

/-- The combining algorithm: deny overrides, then permit, else not applicable. -/
def combine (rs : List Rule) : Decision :=
  if rs.any (fun r => r.effect == .deny) then .deny
  else if rs.any (fun r => r.effect == .permit) then .permit
  else .notApplicable

/-- The decision for a request under a policy. -/
def decide (policy : List Rule) (action : String) (attrs : Attrs) : Decision :=
  combine (matching policy action attrs)

/-- The decision for a request under the document policy, as a word. -/
@[leanto] def decideDocument (action : String) (attrs : Attrs) : String :=
  (decide documentPolicy action attrs).name

/-- The names of the rules that decided a request, in policy order: the
explanation an audit records. -/
@[leanto] def explainDocument (action : String) (attrs : Attrs) : List String :=
  (matching documentPolicy action attrs).map (·.name)

/-- Whether a request is permitted under the document policy (permit needs a
permit and no deny). -/
@[leanto] def permitted (action : String) (attrs : Attrs) : Bool :=
  decide documentPolicy action attrs == .permit

/-- The number of rules that apply to an action, regardless of the request. -/
@[leanto] def rulesForAction (action : String) : Nat :=
  (documentPolicy.filter fun r => appliesTo r action).length

/-- The value of an attribute as a whole number, or 0 when it is missing or not
a number. -/
@[leanto] def classOf (attrs : Attrs) : Nat :=
  (numOf (lookup attrs "classification")).getD 0

/-- Whether a request's classification is within the reader's clearance: the
clearance is the reader's `clearance` attribute; a missing one is zero. -/
@[leanto] def withinClearance (attrs : Attrs) : Bool :=
  let clearance := (numOf (lookup attrs "clearance")).getD 0
  classOf attrs ≤ clearance

/-- The effect a policy's first matching rule has, for a request: `permit`,
`deny`, or `none` when no rule matches. Used by hosts that show one reason. -/
@[leanto] def firstEffect (action : String) (attrs : Attrs) : String :=
  match matching documentPolicy action attrs with
  | [] => "none"
  | r :: _ => match r.effect with
    | .permit => "permit"
    | .deny => "deny"

/-- Whether an expression is satisfied by a request that has no attributes at
all. Such a request must not be granted anything by an `attr` test. -/
@[leanto] def holdsWithoutAttributes : Bool :=
  documentPolicy.any fun r => holds [] r.cond

end Abac
