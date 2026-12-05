import Probe
open Probe.Rb Probe.Big
def M := "Probe::Big"
def B : Nat := 2^70
def checks : List String := Id.run do
  let mut out := []
  for n in [B, 2^64, 2^63, 2^62] do
    out := out ++ [chk s!"strTake {n}" s!"{M}.str_take(\"héllo\", {n})" (strTake "héllo" n),
      chk s!"strDrop {n}" s!"{M}.str_drop(\"héllo\", {n})" (strDrop "héllo" n),
      chk s!"strGet {n}" s!"{M}.str_get(\"héllo\", {n})" (strGet "héllo" n),
      chk s!"strExtract 0 {n}" s!"{M}.str_extract(\"héllo\", 0, {n})" (strExtract "héllo" 0 n),
      chk s!"strExtract {n} {n}" s!"{M}.str_extract(\"héllo\", {n}, {n+1})" (strExtract "héllo" n (n+1)),
      chk s!"strNext {n}" s!"{M}.str_next(\"héllo\", {n})" (strNext "héllo" n),
      chk s!"strPrev {n}" s!"{M}.str_prev(\"héllo\", {n})" (strPrev "héllo" n),
      chk s!"listGet? {n}" s!"{M}.list_get_([1, 2], {n})" (listGet? [1, 2] n),
      chk s!"arrGet? {n}" s!"{M}.arr_get_([1, 2], {n})" (arrGet? #[1, 2] n),
      chk s!"arrGetD {n}" s!"{M}.arr_get_d([1, 2], {n})" (arrGetD #[1, 2] n),
      chk s!"arrSet {n}" s!"{M}.arr_set([1, 2], {n})" (arrSet #[1, 2] n),
      chk s!"listSet {n}" s!"{M}.list_set([1, 2], {n})" (listSet [1, 2] n),
      chk s!"rot {n}" s!"{M}.rot([1, 2, 3], {n})" (rot [1, 2, 3] n),
      chk s!"eraseIdx {n}" s!"{M}.erase_idx([1, 2, 3], {n})" (eraseIdx [1, 2, 3] n),
      chk s!"extract 0 {n}" s!"{M}.extract([1, 2, 3], 0, {n})" (extract #[1, 2, 3] 0 n),
      chk s!"extract {n} {n}" s!"{M}.extract([1, 2, 3], {n}, {n})" (extract #[1, 2, 3] n n),
      chk s!"drop {n}" s!"{M}.drop([1, 2, 3], {n})" (drop [1, 2, 3] n),
      chk s!"take {n}" s!"{M}.take([1, 2, 3], {n})" (take [1, 2, 3] n),
      chk s!"testBit {n}" s!"{M}.test_bit(5, {n})" (testBit 5 n),
      chk s!"shr {n}" s!"{M}.shr(5, {n})" (shr 5 n),
      chk s!"pow 0 {n}" s!"{M}.pow(0, {n})" (pow 0 n),
      chk s!"pow 1 {n}" s!"{M}.pow(1, {n})" (pow 1 n),
      chk s!"ipow -1 {n}" s!"{M}.ipow(-1, {n})" (ipow (-1) n),
      chk s!"ipow -1 {n+1}" s!"{M}.ipow(-1, {n+1})" (ipow (-1) (n+1)),
      chk s!"u8OfBig {n+3}" s!"{M}.u8_of_big({n+3})" (u8OfBig (n+3)),
      chk s!"charOf {n}" s!"{M}.char_of({n})" (charOf n),
      chk s!"zipIdx {n}" s!"{M}.zip_idx([\"a\", \"b\"], {n})" (zipIdx ["a", "b"] n)]
  out := out ++ [chk "digits 10^5000" s!"{M}.digits(10 ** 5000)" (digits (10^5000)),
    chk "ofDigits 1x5000" s!"{M}.of_digits(\"1\" * 5000)" (ofDigits (String.ofList (List.replicate 5000 '1')))]
  return out
#eval emit checks
