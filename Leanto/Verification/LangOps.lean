import Leanto.Verification.ToJSOps
/-!
# The operations, once for every language

`LangOps`: what each operation gives on values as a language holds them. It is all that is to be proved of a language's operations:
`op_ok` has the rest, that on values of the types it takes each gives what the core's gives.
-/
namespace Leanto.Verification.ToJS
open Leanto.Verification Leanto.Core

variable [Lang]

class LangOps : Prop where
  natAdd (a b : Nat) : Lang.op .natAdd [Lang.nat a, Lang.nat b] = some (Lang.nat (a + b))
  natSub (a b : Nat) : Lang.op .natSub [Lang.nat a, Lang.nat b] = some (Lang.nat (a - b))
  natMul (a b : Nat) : Lang.op .natMul [Lang.nat a, Lang.nat b] = some (Lang.nat (a * b))
  natDiv (a b : Nat) : Lang.op .natDiv [Lang.nat a, Lang.nat b] = some (Lang.nat (a / b))
  natMod (a b : Nat) : Lang.op .natMod [Lang.nat a, Lang.nat b] = some (Lang.nat (a % b))
  natLt (a b : Nat) : Lang.op .natLt [Lang.nat a, Lang.nat b] = some (.bool (decide (a < b)))
  natLe (a b : Nat) : Lang.op .natLe [Lang.nat a, Lang.nat b] = some (.bool (decide (a ≤ b)))
  natEq (a b : Nat) : Lang.op .natEq [Lang.nat a, Lang.nat b] = some (.bool (decide (a = b)))
  intAdd (a b : Int) : Lang.op .intAdd [Lang.int a, Lang.int b] = some (Lang.int (a + b))
  intSub (a b : Int) : Lang.op .intSub [Lang.int a, Lang.int b] = some (Lang.int (a - b))
  intMul (a b : Int) : Lang.op .intMul [Lang.int a, Lang.int b] = some (Lang.int (a * b))
  intDiv (a b : Int) : Lang.op .intDiv [Lang.int a, Lang.int b] = some (Lang.int (a / b))
  intMod (a b : Int) : Lang.op .intMod [Lang.int a, Lang.int b] = some (Lang.int (a % b))
  intLt (a b : Int) : Lang.op .intLt [Lang.int a, Lang.int b] = some (.bool (decide (a < b)))
  intLe (a b : Int) : Lang.op .intLe [Lang.int a, Lang.int b] = some (.bool (decide (a ≤ b)))
  intEq (a b : Int) : Lang.op .intEq [Lang.int a, Lang.int b] = some (.bool (decide (a = b)))
  intOfNat (a : Nat) : Lang.op .intOfNat [Lang.nat a] = some (Lang.int a)
  intToNat (a : Int) : Lang.op .intToNat [Lang.int a] = some (Lang.nat a.toNat)
  uOfNat {w} (hw : width w = true) (a : Nat) : Lang.op (.uOfNat w) [Lang.nat a] = some (Lang.u w (a % 2 ^ w))
  uToNat {w a} (hw : width w = true) (ha : a < 2 ^ w) : Lang.op (.uToNat w) [Lang.u w a] = some (Lang.nat a)
  uAdd {w a b} (hw : width w = true) (ha : a < 2 ^ w) (hb : b < 2 ^ w) : Lang.op (.uAdd w) [Lang.u w a, Lang.u w b] = some (Lang.u w ((a + b) % 2 ^ w))
  uSub {w a b} (hw : width w = true) (ha : a < 2 ^ w) (hb : b < 2 ^ w) : Lang.op (.uSub w) [Lang.u w a, Lang.u w b] = some (Lang.u w ((2 ^ w - b + a) % 2 ^ w))
  uMul {w a b} (hw : width w = true) (ha : a < 2 ^ w) (hb : b < 2 ^ w) : Lang.op (.uMul w) [Lang.u w a, Lang.u w b] = some (Lang.u w (a * b % 2 ^ w))
  uXor {w a b} (hw : width w = true) (ha : a < 2 ^ w) (hb : b < 2 ^ w) : Lang.op (.uXor w) [Lang.u w a, Lang.u w b] = some (Lang.u w (a ^^^ b))
  uShr {w a b} (hw : width w = true) (ha : a < 2 ^ w) (hb : b < 2 ^ w) : Lang.op (.uShr w) [Lang.u w a, Lang.u w b] = some (Lang.u w (a >>> (b % w)))
  strEq (a b : String) : Lang.op .strEq [.str a, .str b] = some (.bool (decide (a = b)))
  strLt (a b : String) : Lang.op .strLt [.str a, .str b] = some (.bool (decide (a < b)))
  strAppend (a b : String) : Lang.op .strAppend [.str a, .str b] = some (.str (a ++ b))
  strChars (a : String) : Lang.op .strChars [.str a] = some (jlist (a.toList.map fun c => .num c.toNat))
  strOfChars {l js ns} : l.list? = some js → J.nums? js = some ns → (ns.all fun n => decide n.isValidChar) = true →
    Lang.op .strOfChars [l] = some (.str (String.ofList (ns.map Char.ofNat)))
  natRepr (a : Nat) : Lang.op .natRepr [Lang.nat a] = some (.str (Nat.repr a))
  charToNat {a : Nat} (h : a.isValidChar) : Lang.op .charToNat [.num a] = some (Lang.nat a)
  charOfNat (a : Nat) : Lang.op .charOfNat [Lang.nat a] = some (.num (Char.ofNat a).toNat)
  arrEmpty (t) : Lang.op (.arrEmpty t) [] = some (.arr [])
  arrSize (xs) : Lang.op .arrSize [.arr xs] = some (Lang.nat xs.length)
  arrGet (xs) (i : Nat) : Lang.op .arrGet [.arr xs, Lang.nat i] = xs[i]?
  arrSet {xs} {i : Nat} (x) (h : i < xs.length) : Lang.op .arrSet [.arr xs, Lang.nat i, x] = some (.arr (xs.set i x))
  arrPush (xs x) : Lang.op .arrPush [.arr xs, x] = some (.arr (xs ++ [x]))
  arrOfList {l xs} : l.list? = some xs → Lang.op .arrOfList [l] = some (.arr xs)
  arrToList (xs) : Lang.op .arrToList [.arr xs] = some (jlist xs)
  arrAppend (xs ys) : Lang.op .arrAppend [.arr xs, .arr ys] = some (.arr (xs ++ ys))
  arrSlice (xs) (a b : Nat) : Lang.op .arrSlice [.arr xs, Lang.nat a, Lang.nat b] = some (.arr ((xs.drop a).take (b - a)))
  listRevAppend {l k xs ys} : l.list? = some xs → k.list? = some ys → Lang.op .listRevAppend [l, k] = some (jlist (xs.reverse ++ ys))

variable [JHost] {D : Types}

theorem bin_u {o : Op} {w v1 v2 j1 j2 v} {f : Nat → Nat → Nat}
    (h1 : Rep D (.u w) v1 j1) (h2 : Rep D (.u w) v2 j2) (hr : o.run [v1, v2] = some v)
    (hf : ∀ a b, a < 2 ^ w → b < 2 ^ w → f a b < 2 ^ w)
    (run : ∀ a b, o.run [.nat a, .nat b] = some (.nat (f a b)))
    (n : ∀ {a b}, a < 2 ^ w → b < 2 ^ w → Lang.op o [Lang.u w a, Lang.u w b] = some (Lang.u w (f a b))) :
    ∃ r, Lang.op o [j1, j2] = some r ∧ Rep D (.u w) v r := by
  obtain ⟨x, rfl, hx, rfl⟩ := rep_u h1
  obtain ⟨y, rfl, hy, rfl⟩ := rep_u h2
  rw [run] at hr; cases hr
  exact ⟨_, n hx hy, .u (hf _ _ hx hy)⟩

theorem op_ok [L : LangOps] {o ts τ vs js v} (h : opTy D o ts = some τ) (hr : RepL D ts vs js) (hv : o.run vs = some v) :
    ∃ w, Lang.op o js = some w ∧ Rep D τ v w := by
  unfold opTy at h
  split at h
  -- two naturals
  iterate 8
    · cases h
      obtain ⟨_, _, _, _, rfl, rfl, h1, h2⟩ := repL2 hr
      obtain ⟨a, rfl, rfl⟩ := rep_nat h1
      obtain ⟨b, rfl, rfl⟩ := rep_nat h2
      simp only [Op.run, Option.some.injEq] at hv; subst hv
      first
        | exact ⟨_, L.natAdd _ _, .nat⟩
        | exact ⟨_, L.natSub _ _, .nat⟩
        | exact ⟨_, L.natMul _ _, .nat⟩
        | exact ⟨_, L.natDiv _ _, .nat⟩
        | exact ⟨_, L.natMod _ _, .nat⟩
        | exact ⟨_, L.natLt _ _, rep_bool _⟩
        | exact ⟨_, L.natLe _ _, rep_bool _⟩
        | exact ⟨_, L.natEq _ _, rep_bool _⟩
  iterate 8
    · cases h
      obtain ⟨_, _, _, _, rfl, rfl, h1, h2⟩ := repL2 hr
      obtain ⟨a, rfl, rfl⟩ := rep_int h1
      obtain ⟨b, rfl, rfl⟩ := rep_int h2
      simp only [Op.run, Option.some.injEq] at hv; subst hv
      first
        | exact ⟨_, L.intAdd _ _, .int⟩
        | exact ⟨_, L.intSub _ _, .int⟩
        | exact ⟨_, L.intMul _ _, .int⟩
        | exact ⟨_, L.intDiv _ _, .int⟩
        | exact ⟨_, L.intMod _ _, .int⟩
        | exact ⟨_, L.intLt _ _, rep_bool _⟩
        | exact ⟨_, L.intLe _ _, rep_bool _⟩
        | exact ⟨_, L.intEq _ _, rep_bool _⟩
  · -- intOfNat
    cases h
    obtain ⟨_, _, rfl, rfl, h1⟩ := repL1 hr
    obtain ⟨a, rfl, rfl⟩ := rep_nat h1
    simp only [Op.run, Option.some.injEq] at hv; subst hv
    exact ⟨_, L.intOfNat a, .int⟩
  · -- intToNat
    cases h
    obtain ⟨_, _, rfl, rfl, h1⟩ := repL1 hr
    obtain ⟨a, rfl, rfl⟩ := rep_int h1
    simp only [Op.run, Option.some.injEq] at hv; subst hv
    exact ⟨_, L.intToNat a, .nat⟩
  · -- uOfNat
    split at h
    · cases h
      obtain ⟨_, _, rfl, rfl, h1⟩ := repL1 hr
      obtain ⟨a, rfl, rfl⟩ := rep_nat h1
      simp only [Op.run, Option.some.injEq] at hv; subst hv
      rename_i w hw
      exact ⟨_, L.uOfNat hw a, .u (Nat.mod_lt a (Nat.two_pow_pos w))⟩
    · cases h
  · -- uToNat
    split at h
    · rename_i hw; cases h; obtain ⟨hw, rfl⟩ := hw
      obtain ⟨_, _, rfl, rfl, h1⟩ := repL1 hr
      obtain ⟨a, rfl, ha, rfl⟩ := rep_u h1
      simp only [Op.run, Option.some.injEq] at hv; subst hv
      exact ⟨_, L.uToNat hw ha, .nat⟩
    · cases h
  · -- uAdd
    split at h
    · rename_i hw; cases h; obtain ⟨hw, rfl, rfl⟩ := hw
      obtain ⟨_, _, _, _, rfl, rfl, h1, h2⟩ := repL2 hr
      exact bin_u (f := fun a b => (a + b) % 2 ^ _) h1 h2 hv (fun _ _ _ _ => Nat.mod_lt _ (Nat.two_pow_pos _))
        (fun _ _ => rfl) (L.uAdd hw)
    · cases h
  · -- uSub
    split at h
    · rename_i hw; cases h; obtain ⟨hw, rfl, rfl⟩ := hw
      obtain ⟨_, _, _, _, rfl, rfl, h1, h2⟩ := repL2 hr
      exact bin_u (f := fun a b => (2 ^ _ - b + a) % 2 ^ _) h1 h2 hv (fun _ _ _ _ => Nat.mod_lt _ (Nat.two_pow_pos _))
        (fun _ _ => rfl) (L.uSub hw)
    · cases h
  · -- uMul
    split at h
    · rename_i hw; cases h; obtain ⟨hw, rfl, rfl⟩ := hw
      obtain ⟨_, _, _, _, rfl, rfl, h1, h2⟩ := repL2 hr
      exact bin_u (f := fun a b => a * b % 2 ^ _) h1 h2 hv (fun _ _ _ _ => Nat.mod_lt _ (Nat.two_pow_pos _))
        (fun _ _ => rfl) (L.uMul hw)
    · cases h
  · -- uXor
    split at h
    · rename_i hw; cases h; obtain ⟨hw, rfl, rfl⟩ := hw
      obtain ⟨_, _, _, _, rfl, rfl, h1, h2⟩ := repL2 hr
      exact bin_u (f := fun a b => a ^^^ b) h1 h2 hv (fun _ _ => Nat.xor_lt_two_pow)
        (fun _ _ => rfl) (L.uXor hw)
    · cases h
  · -- uShr
    split at h
    · rename_i hw; cases h; obtain ⟨hw, rfl, rfl⟩ := hw
      obtain ⟨_, _, _, _, rfl, rfl, h1, h2⟩ := repL2 hr
      exact bin_u (f := fun a b => a >>> (b % _)) h1 h2 hv (fun _ _ h _ => shr_lt _ h)
        (fun _ _ => rfl) (L.uShr hw)
    · cases h
  iterate 3
    · cases h
      obtain ⟨_, _, _, _, rfl, rfl, h1, h2⟩ := repL2 hr
      obtain ⟨a, rfl, rfl⟩ := rep_str h1
      obtain ⟨b, rfl, rfl⟩ := rep_str h2
      simp only [Op.run, Option.some.injEq] at hv; subst hv
      first
        | exact ⟨_, L.strEq _ _, rep_bool _⟩
        | exact ⟨_, L.strLt _ _, rep_bool _⟩
        | exact ⟨_, L.strAppend _ _, .str⟩
  · -- strChars
    obtain ⟨l, rfl, hl⟩ := list_of h
    obtain ⟨_, _, rfl, rfl, h1⟩ := repL1 hr
    obtain ⟨a, rfl, rfl⟩ := rep_str h1
    simp only [Op.run, Option.some.injEq] at hv; subst hv
    refine ⟨_, L.strChars a, ?_⟩
    rw [enc_chars]
    exact list_rep hl (chars_rep _)
  · -- strOfChars
    split at h
    · rename_i hl; cases h
      obtain ⟨_, _, rfl, rfl, h1⟩ := repL1 hr
      simp only [Op.run, Option.map_eq_some_iff] at hv
      obtain ⟨cs, hc, rfl⟩ := hv
      obtain ⟨ns, hn, rfl⟩ := chars_list hc
      obtain ⟨js, hj, hr⟩ := rep_list (list_def hl) hn h1
      have := nums_rep hr
      exact ⟨_, L.strOfChars hj this.1 this.2, .str⟩
    · cases h
  · -- natRepr
    cases h
    obtain ⟨_, _, rfl, rfl, h1⟩ := repL1 hr
    obtain ⟨a, rfl, rfl⟩ := rep_nat h1
    simp only [Op.run, Option.some.injEq] at hv; subst hv
    exact ⟨_, L.natRepr a, .str⟩
  · -- charToNat
    cases h
    obtain ⟨_, _, rfl, rfl, h1⟩ := repL1 hr
    obtain ⟨a, rfl, rfl, hc⟩ := rep_char h1
    simp only [Op.run, Option.some.injEq] at hv; subst hv
    exact ⟨_, L.charToNat hc, .nat⟩
  · -- charOfNat
    cases h
    obtain ⟨_, _, rfl, rfl, h1⟩ := repL1 hr
    obtain ⟨a, rfl, rfl⟩ := rep_nat h1
    simp only [Op.run, Option.some.injEq] at hv; subst hv
    exact ⟨_, L.charOfNat a, .char (valid_char _)⟩
  · -- arrEmpty
    cases h; obtain ⟨rfl, rfl⟩ := repL0 hr
    simp only [Op.run, Option.some.injEq] at hv; subst hv
    exact ⟨_, L.arrEmpty _, .arr .nil⟩
  · -- arrSize
    cases h
    obtain ⟨_, _, rfl, rfl, h1⟩ := repL1 hr
    obtain ⟨xs, ys, rfl, rfl, h2⟩ := rep_arr h1
    simp only [Op.run, Option.some.injEq] at hv; subst hv
    refine ⟨_, L.arrSize ys, ?_⟩
    rw [← h2.length.2]; exact Rep.nat (n := xs.length)
  · -- arrGet
    cases h
    obtain ⟨_, _, _, _, rfl, rfl, h1, h2⟩ := repL2 hr
    obtain ⟨xs, ys, rfl, rfl, h3⟩ := rep_arr h1
    obtain ⟨i, rfl, rfl⟩ := rep_nat h2
    simp only [Op.run] at hv
    have hi := (List.getElem?_eq_some_iff.mp hv).1
    obtain ⟨v', j, a, b, c⟩ := h3.get (i := i) (t := τ) (by simp [hi])
    rw [hv] at a; cases a
    exact ⟨j, (L.arrGet ys i).trans b, c⟩
  · -- arrSet
    split at h
    · cases h; subst_vars
      obtain ⟨_, _, _, _, _, j, rfl, rfl, h1, h2, h3⟩ := repL3 hr
      obtain ⟨xs, ys, rfl, rfl, h4⟩ := rep_arr h1
      obtain ⟨i, rfl, rfl⟩ := rep_nat h2
      simp only [Op.run] at hv
      split at hv
      · rename_i hi; cases hv
        have hi' : i < ys.length := by rw [← h4.length.2]; exact hi
        exact ⟨_, L.arrSet j hi', .arr (replicate_set h4 h3 i)⟩
      · cases hv
    · cases h
  · -- arrPush
    split at h
    · cases h; subst_vars
      obtain ⟨_, _, _, _, rfl, rfl, h1, h2⟩ := repL2 hr
      obtain ⟨xs, ys, rfl, rfl, h3⟩ := rep_arr h1
      simp only [Op.run, Option.some.injEq] at hv; subst hv
      exact ⟨_, L.arrPush _ _, .arr (replicate_push h3 h2)⟩
    · cases h
  · -- arrOfList
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨t, ht, rfl⟩ := h
    obtain ⟨_, _, rfl, rfl, h1⟩ := repL1 hr
    simp only [Op.run, Option.map_eq_some_iff] at hv
    obtain ⟨xs, hx, rfl⟩ := hv
    obtain ⟨js, hj, hr⟩ := rep_list (list_def ht) hx h1
    exact ⟨_, L.arrOfList hj, .arr hr⟩
  · -- arrToList
    obtain ⟨l, rfl, hl⟩ := list_of h
    obtain ⟨_, _, rfl, rfl, h1⟩ := repL1 hr
    obtain ⟨xs, ys, rfl, rfl, h2⟩ := rep_arr h1
    simp only [Op.run, Option.some.injEq] at hv; subst hv
    exact ⟨_, L.arrToList _, list_rep hl h2⟩
  · -- arrAppend
    split at h
    · cases h; subst_vars
      obtain ⟨_, _, _, _, rfl, rfl, h1, h2⟩ := repL2 hr
      obtain ⟨xs, js, rfl, rfl, h3⟩ := rep_arr h1
      obtain ⟨ys, ks, rfl, rfl, h4⟩ := rep_arr h2
      simp only [Op.run, Option.some.injEq] at hv; subst hv
      exact ⟨_, L.arrAppend _ _, .arr (replicate_append h3 h4)⟩
    · cases h
  · -- arrSlice
    cases h
    obtain ⟨_, _, _, _, _, _, rfl, rfl, h1, h2, h3⟩ := repL3 hr
    obtain ⟨xs, js, rfl, rfl, h4⟩ := rep_arr h1
    obtain ⟨a, rfl, rfl⟩ := rep_nat h2
    obtain ⟨b, rfl, rfl⟩ := rep_nat h3
    simp only [Op.run, Option.some.injEq] at hv; subst hv
    exact ⟨_, L.arrSlice _ a b, .arr (replicate_take (replicate_drop h4 a) (b - a))⟩
  · -- listRevAppend
    split at h
    · rename_i hl; cases h; obtain ⟨rfl, hl⟩ := hl
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hl
      obtain ⟨_, _, _, _, rfl, rfl, h1, h2⟩ := repL2 hr
      simp only [Op.run, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hv
      obtain ⟨xs, hx, ys, hy, rfl⟩ := hv
      obtain ⟨js, hj, h3⟩ := rep_list (list_def ht) hx h1
      obtain ⟨ks, hk, h4⟩ := rep_list (list_def ht) hy h2
      exact ⟨_, L.listRevAppend hj hk, list_rep (list_def ht) (replicate_append (replicate_reverse h3) h4)⟩
    · cases h
  · cases h

/-- What the rest of the proof takes for granted of a language. -/
theorem LangOps.ok [L : LangOps] (hn : ∀ n, (Lang.nat n).isNull = false) (hi : ∀ n, (Lang.int n).isNull = false) (hu : ∀ w n, (Lang.u w n).isNull = false)
    (hc : ∀ {v w}, Lang.op .charToNat [v] = some w → ∃ n : Nat, v = .num n ∧ w = Lang.nat n)
    (hw : ∀ {k v w}, k ≠ 64 → Lang.op (.uToNat k) [v] = some w → ∃ n : Nat, v = .num n ∧ w = Lang.nat n) : LangOK where
  nat_null := hn
  int_null := hi
  u_null := hu
  op_ok := op_ok
  charToNat := hc
  uToNat := hw
  cmp {o c m n w} hc h := by
    cases o <;> simp only [cmpOf, Option.some.injEq, reduceCtorEq] at hc <;> subst hc
    · rw [L.natLt] at h; cases h; rfl
    · rw [L.natLe] at h; cases h; rfl
    · rw [L.natEq] at h; cases h; rfl
  charOfNat {n w} hv h := by
    rw [L.charOfNat] at h; cases h; exact congrArg J.num (Correctness.Runtime.TSString.ofNat_val_valid n hv)

end Leanto.Verification.ToJS
