import Leanto

/-! # Text: arithmetic expressions (hard corpus, program 18)

The pricing sheet lets an analyst write a rule such as `(base + 2 * extra) % 7`
or `-(3 - 10) * 4`. The rule is text, read at run time, and it must give the
same number on every host. This module tokenizes and evaluates such text.

The grammar, lowest precedence first:

    expr   := term (('+' | '-') term)*
    term   := factor (('*' | '/' | '%') factor)*
    factor := '-' factor | '(' expr ')' | number

Rules:

* **Integers only.** Numbers are whole, written in decimal, without a sign (the
  sign is the unary `-`). Arithmetic is over `Int`.
* **Division by zero is an error.** A `/` or `%` whose right side is zero makes
  the whole expression an error (`none`); it is not zero, and it is not
  skipped.
* **Trailing text is an error.** `1 2` and `(1)) ` are refused: an expression is
  everything that was written, and nothing else.
* **Spaces separate, they do not add.** `1 2` is two numbers, not `12`; a
  number is a run of digits with no spaces inside.
* **Anything else is an error.** A letter, a `^`, an unbalanced parenthesis, an
  empty text.

The parser is recursive descent over the tokens, with fuel that bounds the
recursion by the number of tokens, so it always finishes.
-/

namespace Expr

/-- A token of an expression. -/
inductive Tok where
  | num (n : Nat)
  | op (c : Char)
  | lp
  | rp
  deriving DecidableEq, Repr

/-- The value of a decimal digit character (0 for anything else). -/
def digitValue (c : Char) : Nat := c.toNat - '0'.toNat

/-- Tokenizes the text. The fuel is the text's length, so the walk always
finishes. `none` for a character that is not part of the grammar. -/
def tokenize : Nat → List Char → List Tok → Option (List Tok)
  | 0, _, _ => none
  | _ + 1, [], acc => some acc.reverse
  | fuel + 1, c :: cs, acc =>
    if c == ' ' then tokenize fuel cs acc
    else if c.isDigit then
      let (ds, rest) := (c :: cs).span Char.isDigit
      let n := ds.foldl (fun a d => a * 10 + digitValue d) 0
      tokenize fuel rest (.num n :: acc)
    else if c == '(' then tokenize fuel cs (.lp :: acc)
    else if c == ')' then tokenize fuel cs (.rp :: acc)
    else if c == '+' || c == '-' || c == '*' || c == '/' || c == '%' then
      tokenize fuel cs (.op c :: acc)
    else none

/-- The result of parsing a prefix: the value and the tokens not yet read. -/
abbrev Parsed := Int × List Tok

mutual
/-- `expr := term (('+' | '-') term)*` -/
def expr : Nat → List Tok → Option Parsed
  | 0, _ => none
  | fuel + 1, ts => do
    let (t, rest) ← term fuel ts
    sumRest fuel t rest

/-- The `+` and `-` tail of an expression, left to right. -/
def sumRest : Nat → Int → List Tok → Option Parsed
  | 0, acc, ts => some (acc, ts)
  | fuel + 1, acc, .op '+' :: ts => do
    let (t, rest) ← term fuel ts
    sumRest fuel (acc + t) rest
  | fuel + 1, acc, .op '-' :: ts => do
    let (t, rest) ← term fuel ts
    sumRest fuel (acc - t) rest
  | _, acc, ts => some (acc, ts)

/-- `term := factor (('*' | '/' | '%') factor)*` -/
def term : Nat → List Tok → Option Parsed
  | 0, _ => none
  | fuel + 1, ts => do
    let (v, rest) ← factor fuel ts
    prodRest fuel v rest

/-- The `*`, `/` and `%` tail of a term, left to right. A zero divisor is an
error. -/
def prodRest : Nat → Int → List Tok → Option Parsed
  | 0, acc, ts => some (acc, ts)
  | fuel + 1, acc, .op '*' :: ts => do
    let (v, rest) ← factor fuel ts
    prodRest fuel (acc * v) rest
  | fuel + 1, acc, .op '/' :: ts => do
    let (v, rest) ← factor fuel ts
    if v == 0 then none else prodRest fuel (acc / v) rest
  | fuel + 1, acc, .op '%' :: ts => do
    let (v, rest) ← factor fuel ts
    if v == 0 then none else prodRest fuel (acc % v) rest
  | _, acc, ts => some (acc, ts)

/-- `factor := '-' factor | '(' expr ')' | number` -/
def factor : Nat → List Tok → Option Parsed
  | 0, _ => none
  | _ + 1, .num n :: ts => some (n, ts)
  | fuel + 1, .op '-' :: ts => do
    let (v, rest) ← factor fuel ts
    pure (-v, rest)
  | fuel + 1, .lp :: ts => do
    let (v, rest) ← expr fuel ts
    match rest with
    | .rp :: after => pure (v, after)
    | _ => none
  | _, _ => none
end

/-- The value of a text, if it is a well-formed expression with no division by
zero. -/
@[leanto] def evalText (src : String) : Option Int := do
  let ts ← tokenize (src.length + 1) src.toList []
  let (v, rest) ← expr (ts.length + 1) ts
  if rest.isEmpty then pure v else none

/-- The number of tokens in a text, if it tokenizes. -/
@[leanto] def tokenCount (src : String) : Option Nat :=
  (tokenize (src.length + 1) src.toList []).map List.length

/-- Whether a text is a well-formed expression, without evaluating it for a
zero divisor. -/
@[leanto] def wellFormed (src : String) : Bool :=
  (evalText src).isSome

/-- The value of a text, or 0 when it is not an expression (the pricing sheet's
default for a blank cell). -/
@[leanto] def valueOrZero (src : String) : Int :=
  (evalText src).getD 0

/-- The sum of several expression cells, each evaluated; `none` if any cell is
not an expression. -/
@[leanto] def sumCells (cells : List String) : Option Int :=
  cells.foldl (fun acc c => do
    let total ← acc
    let v ← evalText c
    pure (total + v)) (some 0)

/-- The largest value among expression cells that evaluate; cells that do not
are skipped. `none` if none evaluate. -/
@[leanto] def maxCell (cells : List String) : Option Int :=
  (cells.filterMap evalText).foldl (fun best v =>
    match best with
    | none => some v
    | some b => some (if v > b then v else b)) none

/-- Whether an expression's value is non-negative (a price cannot be negative). -/
@[leanto] def nonNegative (src : String) : Bool :=
  match evalText src with
  | some v => v ≥ 0
  | none => false

end Expr
