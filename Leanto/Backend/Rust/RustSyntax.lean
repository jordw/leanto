import Leanto.Backend.Rust.RustRead
/-!
# The text of a Rust tree

`RE.text`, `St.lines` and `Fn.body.lines` write the trees that RustRead.lean reads, laid out as gen's files are: parentheses
only where the operators need them, and one line where that isn't too long.
-/
namespace Leanto.Backend.Rust.Read

def paren (want : Nat) (x : String × Nat) : String := if x.2 < want then s!"({x.1})" else x.1
def charText (quote c : Char) : String :=
  let n := c.toNat
  if c == quote then "\\" ++ c.toString else if c == '\\' then "\\\\" else if c == '\n' then "\\n" else if c == '\r' then "\\r" else if c == '\t' then "\\t"
  else if 32 ≤ n && n < 127 then c.toString else "\\u{" ++ String.ofList (Nat.toDigits 16 n) ++ "}"
def quote (s : String) : String := "\"" ++ String.join (s.toList.map (charText '"')) ++ "\""
def indent (s : String) : String := s.replace "\n" "\n    "
def inner (b : List String) : List String := b.map fun l => if l.isEmpty then l else "    " ++ l
def lines (s : String) : List String := s.splitOn "\n"
/-- `a, b` between `l` and `r`, on one line if that is not long. -/
def list (head l r : String) (args : List String) (pad : String := "") : String :=
  let one := s!"{head}{l}{pad}{", ".intercalate args}{pad}{r}"
  if args.isEmpty then s!"{head}{l}{r}"
  else if one.length ≤ 100 && !one.contains '\n' then one
  else s!"{head}{l}\n" ++ String.join (args.map fun a => "    " ++ indent a ++ (if a.startsWith ".." then "\n" else ",\n")) ++ r
def typeText (ws : List String) : String := String.join (ws.map fun | "," => ", " | "->" => " -> " | w => w)

def Pat.text : Pat → String
  | .wild => "_"
  | .path p => "::".intercalate p
  | .struct p fs more =>
    s!"{"::".intercalate p} \{ {", ".intercalate ((fs.map fun (f, x) => if f == x then f else s!"{f}: {x}") ++ if more then [".."] else [])} }"
  | .tuple p x => s!"{"::".intercalate p}({x.getD "_"})"
def patsText (ps : List Pat) : String := " | ".intercalate (ps.map Pat.text)

/-- The variables that statements give new values, but for those that they declare without one. -/
partial def assigned : List St → List String
  | [] => []
  | .assign x e :: r => x :: inE e ++ assigned r
  | .letS _ _ (some e) :: r | .run e :: r => inE e ++ assigned r
  | .letElse _ e b :: r => inE e ++ inB b ++ assigned r
  | _ :: r => assigned r
where
  inB : B → List String | .mk ss e => assigned ss ++ (e.map inE).getD []
  inE : RE → List String
    | .ifE _ a b | .ifLet _ _ a b => inB a ++ (b.map inB).getD []
    | .matchE _ as => as.flatMap (inE ·.2)
    | .block b => inB b
    | _ => []

mutual
/-- The text of an expression, and how tightly it binds: 0 `if`, 1 `||`, 2 `&&`, 3 comparisons, 5 `^`, 6 `&`, 7 `>>`, 8 `+`,
9 `*`, 10 `as`, 11 `&` `*` `!` `-`, 12 anything closed. -/
partial def RE.text : RE → String × Nat
  | .path p => ("::".intercalate p, 12)
  | .int n s => (match s with | none => toString n | some w => s!"{n}u{w}", 12)
  | .chr n => (s!"'{charText '\'' (Char.ofNat n)}'", 12)
  | .str s => (quote s, 12)
  | .un o e => (o ++ paren 11 e.text, 11)
  | .bin o a b =>
    let p := (level o).getD 0
    (s!"{paren (if p == 3 then 4 else p) a.text} {o} {paren (p + 1) b.text}", p)
  | .cast e t => (s!"{paren 10 e.text} as {t}", 10)
  | .call f es => (list (paren 12 f.text) "(" ")" (es.map (·.text.1)), 12)
  | .method e m es => (list s!"{paren 12 e.text}.{m}" "(" ")" (es.map (·.text.1)), 12)
  | .field e f => (s!"{paren 12 e.text}.{f}", 12)
  | .index e i => (s!"{paren 12 e.text}[{i.text.1}]", 12)
  | .tuple es => (list "" "(" ")" (es.map (·.text.1)), 12)
  | .struct p fs base =>
    let part (f : String × RE) : String := let v := f.2.text.1; if v == f.1 then v else s!"{f.1}: {v}"
    (list ("::".intercalate p ++ " ") "{" "}" (fs.map part ++ (base.map fun e => s!"..{e.text.1}").toList) " ", 12)
  | .isMatch e ps => (s!"matches!({e.text.1}, {patsText ps})", 12)
  | .unreachable => ("unreachable!()", 12)
  | .ret e => (s!"return {e.text.1}", 0)
  | .cont => ("continue", 0)
  | .block b => ("\n".intercalate (["{"] ++ inner b.lines ++ ["}"]), 0)
  | e@(.ifE _ (.mk [] (some a)) (some (.mk [] (some b)))) =>
    let one := s!"{e.head} \{ {a.text.1} } else \{ {b.text.1} }"
    (if one.length ≤ 100 && !one.contains '\n' then one else "\n".intercalate e.lines, 0)
  | e@(.ifLet _ _ (.mk [] (some a)) (some (.mk [] (some b)))) =>
    let one := s!"{e.head} \{ {a.text.1} } else \{ {b.text.1} }"
    (if one.length ≤ 100 && !one.contains '\n' then one else "\n".intercalate e.lines, 0)
  | e => ("\n".intercalate e.lines, 0)
partial def RE.head : RE → String
  | .ifE q _ _ => s!"if {q.text.1}"
  | .ifLet p e _ _ => s!"if let {p.text} = {e.text.1}"
  | _ => ""
/-- What has blocks, over several lines. -/
partial def RE.lines : RE → List String
  | e@(.ifE _ a b) | e@(.ifLet _ _ a b) => s!"{e.head} \{" :: inner a.lines ++ (match b with
    | none => ["}"]
    | some (.mk [] (some e@(.ifE ..))) | some (.mk [] (some e@(.ifLet ..))) => match e.lines with | h :: r => ("} else " ++ h) :: r | [] => []
    | some b => "} else {" :: inner b.lines ++ ["}"])
  | .matchE e as =>
    let arm : List Pat × RE → List String := fun (ps, e) =>
      let h := patsText ps
      match e with
      | .block b => s!"{h} => \{" :: inner b.lines ++ ["}"]
      | e => Read.lines s!"{h} => {e.text.1},"
    s!"match {e.text.1} \{" :: inner (as.flatMap arm) ++ ["}"]
  | e => Read.lines e.text.1
partial def St.lines (later : List St) : St → List String
  | .letS x ty e =>
    let m := if e.isSome && (assigned later).contains x then "mut " else ""
    let t := if ty.isEmpty then "" else s!": {typeText ty}"
    Read.lines (match e with | some e => s!"let {m}{x}{t} = {e.text.1};" | none => s!"let {m}{x}{t};")
  | .letElse p e b =>
    match b with
    | .mk [] (some .unreachable) => Read.lines s!"let {p.text} = {e.text.1} else \{ unreachable!() };"
    | b => s!"let {p.text} = {e.text.1} else \{" :: inner b.lines ++ ["};"]
  | .assign x e => Read.lines s!"{x} = {e.text.1};"
  | .run e => match e with
    | .ifE .. | .ifLet .. | .matchE .. | .block _ => e.lines
    | e => Read.lines (e.text.1 ++ ";")
partial def B.lines : B → List String
  | .mk ss last =>
    let rec go : List St → List String | [] => [] | s :: r => s.lines r ++ go r
    go ss ++ (match last with | some e => Read.lines e.text.1 | none => [])
end
/-- What is between the braces of a function. -/
def Fn.lines (f : Fn) : List String := if f.loop then "loop {" :: inner f.body.lines ++ ["}"] else f.body.lines

end Leanto.Backend.Rust.Read
