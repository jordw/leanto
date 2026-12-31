/-!
# Small TOML helpers for `leanto.toml`, `lakefile.toml`, and `pyproject.toml`

Shared parsing primitives used by `leanto models`, `leanto machines`, and `leanto init`.
-/
namespace Leanto.Toml

inductive Value where
  | s (v : String)
  | arr (v : List String)
  | b (v : Bool)
  | n (v : Nat)

/-- Strip a `# ...` comment outside double-quoted strings. -/
def stripComment (line : String) : String :=
  let rec go : List Char → Bool → List Char → List Char
    | [], _, acc => acc.reverse
    | '#' :: _, false, acc => acc.reverse
    | '"' :: rest, inStr, acc => go rest (!inStr) ('"' :: acc)
    | '\\' :: c :: rest, true, acc => go rest true (c :: '\\' :: acc)
    | c :: rest, inStr, acc => go rest inStr (c :: acc)
  String.ofList (go line.toList false [])

/-- Parse a TOML basic string token (already comment-stripped and trimmed). -/
def parseStringLit (tok : String) : Except String String :=
  let cs := tok.toList
  let rec go : List Char → List Char → Except String String
    | [], _ => .error s!"unterminated string {tok}"
    | '"' :: rest, acc =>
      if rest.all (·.isWhitespace) then .ok (String.ofList acc.reverse)
      else .error s!"trailing characters after string {tok}"
    | '\\' :: c :: rest, acc =>
      let ch := match c with
        | 'n' => some '\n' | 't' => some '\t' | '"' => some '"' | '\\' => some '\\' | _ => none
      match ch with
      | some ch => go rest (ch :: acc)
      | none => .error s!"unsupported escape in string {tok}"
    | c :: rest, acc => go rest (c :: acc)
  match cs with
  | '"' :: rest => go rest []
  | _ => .error s!"expected a quoted string, got {tok}"

/-- Split comma-separated tokens outside double-quoted strings. -/
def splitCommas (s : String) : List String :=
  let rec go : List Char → Bool → List Char → List String → List String
    | [], _, acc, done => (done ++ [String.ofList acc.reverse]).reverse
    | ',' :: rest, false, acc, done => go rest false [] ((String.ofList acc.reverse) :: done)
    | '"' :: rest, inStr, acc, done => go rest (!inStr) ('"' :: acc) done
    | '\\' :: c :: rest, true, acc, done => go rest true (c :: '\\' :: acc) done
    | c :: rest, inStr, acc, done => go rest inStr (c :: acc) done
  (go s.toList false [] []).reverse

/-- Parse a TOML scalar (string, nat, bool) or string array. -/
def parseValue (tok : String) : Except String Value :=
  let t := tok.trimAscii.toString
  if t.startsWith "\"" then (parseStringLit t).map Value.s
  else if t.toNat?.isSome then .ok (.n t.toNat?.get!)
  else if t == "true" then .ok (.b true)
  else if t == "false" then .ok (.b false)
  else if t.startsWith "[" && t.endsWith "]" then
    let inner := (t.drop 1).dropEnd 1 |>.toString.trimAscii.toString
    if inner.isEmpty then .ok (.arr [])
    else
      let parts := (splitCommas inner).map (·.trimAscii.toString) |>.filter (· != "")
      parts.foldl (fun acc p => acc.bind fun xs => (parseStringLit p).map fun x => xs ++ [x]) ((.ok [] : Except String (List String)))
        |>.map Value.arr
  else .error s!"expected a string, boolean or array of strings, got {t}"

/-- A TOML string value `key = "v"` in `text` (after `[section]` if given,
before the next table). -/
def stringVal (text key : String) (sect : Option String := none) : Option String :=
  let lines := text.splitOn "\n"
  let lines := match sect with
    | none => lines.takeWhile (fun (l : String) => !l.trimAscii.toString.startsWith "[")
    | some s => match lines.findIdx? (fun (l : String) => l.trimAscii.toString == s) with
      | some i => (lines.drop (i + 1)).takeWhile (fun (l : String) => !l.trimAscii.toString.startsWith "[")
      | none => []
  lines.findSome? fun (l : String) =>
    let l := l.trimAscii.toString
    match l.splitOn "=" with
    | k :: rest@(_ :: _) =>
      let v := ("=".intercalate rest).trimAscii.toString
      if k.trimAscii.toString == key && v.startsWith "\"" then
        some ((v.drop 1).takeWhile (· != '"')).toString
      else none
    | _ => none

end Leanto.Toml
