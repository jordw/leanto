import Examples.FeatureFlags

/-! Conformance vectors for `Examples.FeatureFlags`: Lean's FNV-1a hash,
bucket and rollout decisions for many flags and user ids (ASCII, empty,
non-ASCII in every UTF-8 length, separators inside ids), as JSON (§3.5:
naturals as strings). Every language must put every user in the same
bucket as Lean. -/

open Lean Examples.FeatureFlags

def nat (n : Nat) : Json := .str (toString n)

def percents : List Nat := [0, 1, 10, 25, 50, 75, 99, 100, 101, 1000]

def flags : List String := ["new-checkout", "dark-mode", "", "a:b", "flag-ß", "🚀launch"]

def userIds : List String :=
  ["", "0", "1", "alice", "bob", "Alice", "ALICE", " ", "a b", ":", "user:42", "x:", ":x",
   "café", "naïve", "Ζεύς", "Москва", "日本語", "中文用户", "한국어", "עברית", "عربي",
   "é", "😀", "🎉🎉", "𝄞", "tab\there", "line\nbreak", "\"quoted\"", "back\\slash",
   "very-long-user-id-0123456789-abcdefghijklmnopqrstuvwxyz-ABCDEFGHIJKLMNOPQRSTUVWXYZ"] ++
  -- the edges of each UTF-8 length (1-4 bytes), NUL included
  [0, 0x7f, 0x80, 0x7ff, 0x800, 0xd7ff, 0xe000, 0xffff, 0x10000, 0x10ffff].map
    (fun n => "id" ++ String.singleton (Char.ofNat n)) ++
  (List.range 150).map (s!"user-{·}") ++
  (List.range 30).map fun i => s!"{1000003 * i % 99991}@example.com"

def caseJson (flag userId : String) : Json :=
  Json.mkObj [
    ("flag", .str flag), ("userId", .str userId),
    ("hash", nat (fnv1a (flag ++ ":" ++ userId).toUTF8).toNat),
    ("bucket", nat (bucket flag userId)),
    ("inRollout", .arr (percents.map fun p => .bool (inRollout flag userId p)).toArray)]

def main : IO Unit := do
  let cases := flags.flatMap fun f => userIds.map (caseJson f)
  IO.println (Json.mkObj [
    ("percents", .arr (percents.map nat).toArray),
    ("cases", .arr cases.toArray)]).pretty
