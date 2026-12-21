import tests.fixtures.small.Ops
import Examples.Cart
/-! Lean's own answers for the functions of tests/fixtures/small/Ops.lean and Cart, as JSON. -/
open Lean Leanto Leanto.Frontend Leanto.Core Small.Test
class J (α : Type) where j : α → Json
open J
instance : J Nat := ⟨fun n => .str (toString n)⟩
instance : J Int := ⟨fun n => .str (toString n)⟩
instance : J UInt8 := ⟨fun n => .str (toString n)⟩
instance : J UInt16 := ⟨fun n => .str (toString n)⟩
instance : J UInt32 := ⟨fun n => .str (toString n)⟩
instance : J UInt64 := ⟨fun n => .str (toString n)⟩
instance : J Char := ⟨fun c => .str (toString c.toNat)⟩
instance : J String := ⟨fun s => .str s⟩
instance : J Bool := ⟨.bool⟩
instance [J α] [J β] : J (α × β) := ⟨fun p => .arr #[j p.1, j p.2]⟩
instance [J α] : J (Array α) := ⟨fun a => .arr (a.map j)⟩
instance : J Nat53 := ⟨fun q => .obj (Std.TreeMap.Raw.ofList [("val", j q.val)])⟩
instance : J Int53 := ⟨fun q => .obj (Std.TreeMap.Raw.ofList [("val", j q.val)])⟩
instance [J α] : J (List α) := ⟨fun a => .arr (a.map j).toArray⟩
instance [J α] [J β] : J (Map α β) := ⟨fun m => j m.toList⟩
def row [J α] (f : String) (args : List Json) (r : α) : Json := .arr #[.str f, .arr args.toArray, j r]
def ns : List Nat := [0, 1, 2, 7, 8, 31, 255, 256, 65535, 65536, 4294967295, 4294967296, 2^53 + 1, 2^64 - 1, 2^64, 10^30]
def is : List Int := ns.flatMap fun (n : Nat) => [Int.ofNat n, -Int.ofNat n]
def ss : List String := ["", "a", "ab", "b", "B", "é", "z\u0301", "\uFFFD", "\uE000", "😀", "😀a", "a😀", "0", "42", "4x", "\n\"\\"]
def texts : List String := ss ++ ["abab", "aaa", "ab--cd----e", "--", "a=b=c", "=", " \t a b \r\n", "12", "-12", "1_000", "_1", "1_", "1__0", "-", "--1",
  "x42", "007", "a,b,,c", ",", "😀😀", "é=é", "Straße ÀÉ", "a b\tc\nd"]
/-- JSON text, well formed or not: every run of up to three of these, and every character in and out of a string. -/
def jsonTexts : List String :=
  let bits := ["\"", "\\", "\\u", "\\\"", "\\n", "\\ud83d", "\\uDE00", "\\u00e9", "\\u0000", "\\x", "a", "é", "😀", " ", "\n", "\u00A0", "\x01", "[", ",", "!", "-1.5e3", "12"]
  let two := bits.flatMap fun a => bits.map fun b => a ++ b
  bits ++ two ++ two.map (fun s => "\"" ++ s ++ "\"") ++ two.map (fun s => "\"\\" ++ s) ++ two.map (fun s => "\"\\ud83d" ++ s ++ "\"") ++
  (List.range 300).flatMap (fun n => let c := (Char.ofNat n).toString; [c, "\"" ++ c ++ "\"", "\"\\" ++ c ++ "\"", "\"\\u00" ++ c ++ "1\"", "a" ++ c ++ "b"]) ++
  ["{\"a\": [1, true, null, \"x\\\\\"], \"b\" : {}}", "\"\\ud83d\\ude0\"", "\"\\ud83d\\ud83d\\ude00\"", "\"\\ude00\\ud83d\"", "\"\\udbff\\udfff\"", "\"\\ud800\\udc00\"",
   "\"\\uD7FF\\uE000\\uFFFF\"", "\"\\u+123\"", "\"\\u 123\"", "\"\\u12\"", "\"abc", "\"abc\\", "\"\\u١٢٣٤\"", "\x7f\u2028\u2029\uFEFF", "[\"\\q\"]", "\"a\"\"b\"", "tru\"x\""]
def mkMap (n : Nat) : Map String Nat := (ss.take n).foldl (fun m s => m.insert s s.length) Map.empty
def rows : List Json :=
  (ns.flatMap fun a => ns.map fun b => row "nats" [j a, j b] (nats a b)) ++
  (is.flatMap fun a => is.map fun b => row "ints" [j a, j b] (ints a b)) ++
  (is.flatMap fun a => (ns.take 4).map fun n => row "intConv" [j a, j n] (intConv a n)) ++
  (ns.flatMap fun a => ns.flatMap fun b => [
    row "u8" [j (UInt8.ofNat a), j (UInt8.ofNat b)] (u8 (.ofNat a) (.ofNat b)),
    row "u16" [j (UInt16.ofNat a), j (UInt16.ofNat b)] (u16 (.ofNat a) (.ofNat b)),
    row "u32" [j (UInt32.ofNat a), j (UInt32.ofNat b)] (u32 (.ofNat a) (.ofNat b)),
    row "u64" [j (UInt64.ofNat a), j (UInt64.ofNat b)] (u64 (.ofNat a) (.ofNat b)),
    row "uConv" [j (UInt8.ofNat a), j b] (uConv (.ofNat a) b)]) ++
  (texts ++ jsonTexts).map (fun s => row "json" [j s] (json s)) ++
  (ss.flatMap fun a => ss.map fun b => row "strs" [j a, j b] (strs a b)) ++
  (List.range 17).map (fun n => row "initials" [j (ss.take n)] (initials (ss.take n))) ++
  ss.map (fun s => row "digits" [j s] (digits s)) ++
  ns.map (fun n => row "total" [j n] (total n)) ++
  ["a", (Char.ofNat 0xD7FF).toString, (Char.ofNat 0x10FFFF).toString, "\uFFFF"].map (fun s => row "shift" [j s.front] (shift s.front)) ++
  ((List.range 6).flatMap fun a => [0, 1, 3, 4, 2 ^ 70].map fun b => row "slices" [j #[5, 6, 7, 8], j #[1, 2], j a, j b] (slices #[5, 6, 7, 8] #[1, 2] a b)) ++
  (List.range 5).map (fun i => row "arrs" [j #[5, 6, 7], j i, j 9] (arrs #[5, 6, 7] i 9)) ++
  [row "noNats" [] noNats, row "bigSum" [] bigSum, row "mulN53" [j 250, j 3] (mulN53 250 3), row "addN53" [j 40, j 2] (addN53 40 2), row "mulI53" [j (-6), j 7] (mulI53 (-6) 7), row "cmp53" [j (-5), j 2] (cmp53 (-5) 2), row "cmp53" [j 3, j 3] (cmp53 3 3), row "bigMap" [] bigMap, row "bigFilter" [] bigFilter, row "bigFoldr" [] bigFoldr, row "bigAppend" [] bigAppend, row "bigFlatMap" [] bigFlatMap, row "bigSumR" [] bigSumR, row "bigDblR" [] bigDblR, row "bigFilterR" [] bigFilterR, row "bigIdsR" [] bigIdsR, row "bigCountR" [] bigCountR, row "bigPickR" [] bigPickR, row "bigStock" [j 100000] (bigStock 100000)] ++
  [0, 1, 10, 1000, 100000].map (fun n => row "sumDown" [j n, j 0] (sumDown n 0)) ++
  (List.range 17).flatMap (fun n => [
    row "stockUp" [j (ss.take n ++ ss.take 3)] (stockUp (ss.take n ++ ss.take 3)).toList, row "notes" [j (ss.take n)] (notes (ss.take n)),
    row "lists" [j (ns.take n), j (ns.drop n)] (lists (ns.take n) (ns.drop n)), row "arrays" [j (ns.take n).toArray] (arrays (ns.take n).toArray)]) ++
  (texts.flatMap fun a => ["", "a", "ab", "--", "=", "😀"].flatMap fun b => [row "text" [j a, j b] (text a b), row "splits" [j a, j b] (splits a b)]) ++
  ((List.range 8).flatMap fun n => [0, 8, 300].map fun k => row "checked" [j (ns.take n), j k] (checked (ns.take n) k)) ++
  ns.map (fun n => row "narrow" [j n] (narrow n)) ++
  (["checked"].map fun f => row f [j [1, 7], j 9] (checked [1, 7] 9)) ++
  ["", "()", "(())()", "((", "())", "(()(()))x", ")(", "((((((((((()))))"].map (fun s => row "depth" [j s] (depth s)) ++
  -- larger maps: keys in order, in reverse, and scattered; half of them removed again
  ([1, 7, 11, 37].map fun k =>
    let m := (List.range 200).foldl (fun m i => stock m (toString (i * k % 211)) (i + 1)) noStock
    let m := (List.range 100).foldl (fun m i => m.erase (toString (i * k % 211))) m
    row "churn" [j k] m.toList) ++
  ([0, 1, 5, 16].flatMap fun k => row "stockTotal" [j (mkMap k)] (stockTotal (mkMap k)) ::
    ss.flatMap fun s => [0, 3].map fun n => row "stock" [j (mkMap k), j s, j n] (stock (mkMap k) s n)) ++
  (List.range 6).map (fun n =>
    let xs := (ns.take (3 * n)).map fun u => ({ sku := "x", unitCents := u, qty := u + 1 } : Examples.Cart.LineItem)
    row "subtotal" [.arr (xs.map fun x => Json.mkObj [("unitCents", j x.unitCents), ("qty", j x.qty)]).toArray] (Examples.Cart.subtotal xs)) ++
  [row "tierPct" [.str "basic"] (Examples.Cart.tierPct .basic), row "tierPct" [.str "silver"] (Examples.Cart.tierPct .silver),
   row "tierPct" [.str "gold"] (Examples.Cart.tierPct .gold)]
def main : IO Unit := IO.println (Json.arr rows.toArray).compress
