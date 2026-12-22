/-!
# Code that does something else

`mutants`: a function's text with one word of its body changed, in every way that this knows, for the tests that such code is refused.
-/

def symbols : List String := ["===", "!==", ">>>", "==", "!=", "<=", ">=", "&&", "||", ">>", "::", ":=", "->", "=>", "//", "..."]
/-- A text in pieces: words, literals, operators and spaces. -/
partial def pieces (acc : Array String) : List Char → Array String
  | [] => acc
  | '"' :: r =>
    let rec go (s : List Char) : List Char → List Char × List Char
      | '\\' :: c :: r => go (c :: '\\' :: s) r
      | '"' :: r => (('"' :: s).reverse, r)
      | c :: r => go (c :: s) r
      | [] => (s.reverse, [])
    let (s, r) := go ['"'] r
    pieces (acc.push (String.ofList s)) r
  | c :: r =>
    let inWord (c : Char) : Bool := c.isAlphanum || c == '_'
    if inWord c then pieces (acc.push (String.ofList ((c :: r).takeWhile inWord))) ((c :: r).dropWhile inWord)
    else match symbols.find? (·.toList.isPrefixOf (c :: r)) with
      | some s => pieces (acc.push s) ((c :: r).drop s.length)
      | none => pieces (acc.push c.toString) r

def words : List String :=
  ["return", "continue", "next", "if", "else", "elif", "elsif", "end", "while", "case", "when", "switch", "default", "const", "let", "var", "function", "def",
   "func", "for", "and", "or", "not", "is", "in", "unless", "true", "false", "True", "False", "None", "null", "nil", "rt", "Rt", "new", "instanceof", "isinstance",
   "ok", "type", "static", "private", "public", "do", "as", "n"]
/-- The pieces that are in comments, or say a type: a compiler checks those, and the check doesn't look at them. -/
def unread (lang : String) (ps : Array String) : Array Bool := Id.run do
  let at' (i : Nat) : String := ps[i]?.getD ""
  let isWord (w : String) : Bool := w != "" && (w.front.isAlphanum || w.front == '_')
  let mut out := #[]
  let mut comment := false
  let mut declared := false -- after Go's `var x `, and Python's `x:`
  let mut depth := 0 -- in type arguments
  for i in List.range ps.size do
    let w := ps[i]!
    if w == "/" && at' (i + 1) == "*" then comment := true
    if w == "\n" || w == "=" then declared := false
    let opens := match lang with
      | "java" => w == "<" && i > 0 && isWord (at' (i - 1))
      | "go" => w == "[" && (at' (i - 1)).front.isUpper && (at' (i - 2) != "." || at' (i - 3) == "rt")
      | _ => false
    if opens || (depth > 0 && w == (if lang == "go" then "[" else "<")) then depth := depth + 1
    let typed := match lang with
      | "java" => isWord w && !words.contains w && at' (i + 1) == " " && isWord (at' (i + 2)) && !["instanceof"].contains (at' (i + 2)) || (at' (i + 1) == "<")
      | "typescript" => i ≥ 2 && at' (i - 2) == "as"
      | _ => false
    out := out.push (comment || declared || depth > 0 || typed)
    if depth > 0 && w == (if lang == "go" then "]" else ">") then depth := depth - 1
    if comment && w == "/" && at' (i - 1) == "*" then comment := false
    if lang == "python" && w == ":" && at' (i + 1) == " " && i ≥ 1 && !words.contains (at' (i - 1)) then
      if at' ((((List.range (i - 1)).reverse.find? fun j => at' j != " ").getD 0)) == "\n" then declared := true
    if lang == "go" && w == " " && i ≥ 3 && at' (i - 3) == "var" then declared := true
  return out
/-- `ps` with one piece changed, in each way that this knows. -/
def mutants (lang : String) (ps : Array String) : List (Nat × String × Array String) :=
  -- (types before the body are the compiler's to check)
  let skip := unread lang ps
  let start := ((List.range ps.size).find? fun i => ps[i]! == "\n" && ["{", ":", ")"].contains (ps[i - 1]?.getD "")).getD 0
  let body := ps.toList.drop start
  let isName (upper : Bool) (w : String) : Bool := (if upper then w.front.isUpper else w.front.isLower) && !words.contains w
  let names (upper : Bool) : List String := (body.filter (isName upper)).eraseDups
  let (low, up) := (names false, names true)
  let other (xs : List String) (w : String) : List String := ((xs.dropWhile (· != w)).drop 1 ++ xs.takeWhile (· != w)).take 2
  let swaps : List (String × List String) :=
    [("<", ["<="]), ("<=", ["<"]), (">", [">="]), (">=", [">"]), ("==", ["!="]), ("!=", ["=="]), ("===", ["!=="]), ("!==", ["==="]), ("&&", ["||"]), ("||", ["&&"]),
     ("and", ["or"]), ("or", ["and"]), ("+", ["-", "*"]), ("-", ["+"]), ("*", ["+"]), ("/", ["%"]), ("%", ["/"]), ("//", ["%"]), ("!", [""]), ("not", [""]),
     ("is", ["is not"]), ("if", ["unless"]), ("unless", ["if"]), ("true", ["false"]), ("false", ["true"]), ("True", ["False"]), ("False", ["True"]),
     ("continue", ["pass"]), ("return", [""])]
  (List.range ps.size).drop (start + 1) |>.flatMap fun i =>
    let w := ps[i]!
    let news :=
      if skip[i]! then []
      else if let some ws := swaps.lookup w then ws
      else if w.front == '"' then ["\"x" ++ (w.drop 1).toString]
      else if w.front.isDigit then
        let ds := (w.takeWhile Char.isDigit).toString
        [toString (ds.toNat! + 1) ++ (w.drop ds.length).toString]
      else if isName false w then other low w
      else if isName true w then other up w
      else []
    news.map fun x => (i, s!"{w} to {x}", ps.set! i x)
