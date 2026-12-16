/-!
# The small core (trial)

A first-order language with a big-step meaning. No function values, no
assignment, no loops. `Ev P ρ e v`: in program `P` and environment `ρ`, `e`
evaluates (and so terminates) to `v`.
-/
namespace Small
noncomputable section

/-- A value: a number, a string, or a constructor by its index. -/
inductive V where
  | nat (n : Nat) | str (s : String) | con (tag : Nat) (args : List V) | arr (xs : List V)
  | int (i : Int) | map (es : List (V × V))
  deriving Inhabited

/-- How a Lean type's values are core values. -/
class Enc (α : Type) where
  enc : α → V
export Enc (enc)

instance : Enc Nat := ⟨.nat⟩
instance : Enc String := ⟨.str⟩
instance : Enc Bool := ⟨fun b => Bool.casesOn b (.con 0 []) (.con 1 [])⟩
instance {α} [Enc α] : Enc (Option α) := ⟨fun o => Option.casesOn o (.con 0 []) (fun a => .con 1 [enc a])⟩
instance {α β} [Enc α] [Enc β] : Enc (α × β) := ⟨fun p => Prod.casesOn p fun a b => .con 0 [enc a, enc b]⟩
instance {α} [Enc α] : Enc (List α) :=
  ⟨fun xs => List.rec (.con 0 []) (fun x _ r => .con 1 [enc x, r]) xs⟩
instance {α} [Enc α] : Enc (Array α) := ⟨fun xs => .arr (xs.toList.map enc)⟩

instance : Enc Int := ⟨.int⟩
instance : Enc Char := ⟨fun c => .nat c.toNat⟩
instance : Enc UInt8 := ⟨fun x => .nat x.toNat⟩
instance : Enc UInt16 := ⟨fun x => .nat x.toNat⟩
instance : Enc UInt32 := ⟨fun x => .nat x.toNat⟩
instance : Enc UInt64 := ⟨fun x => .nat x.toNat⟩

/-! ## Maps, in key order -/

/-- The order of keys: numbers and strings. -/
def V.lt : V → V → Bool
  | .nat a, .nat b => decide (a < b)
  | .str a, .str b => decide (a < b)
  | _, _ => false

/-- A type that can be a map's key. -/
class Key (α : Type) extends Enc α where
  lt : α → α → Bool
  lt_ok : ∀ a b, V.lt (enc a) (enc b) = lt a b

instance : Key Nat := ⟨fun a b => decide (a < b), fun _ _ => rfl⟩
instance : Key String := ⟨fun a b => decide (a < b), fun _ _ => rfl⟩

/-- Entries in key order, over any order: the same functions serve Lean's maps and the core's. -/
def Ents.get {α β} (lt : α → α → Bool) (k : α) : List (α × β) → Option β
  | [] => none
  | (a, b) :: t => if lt k a then none else if lt a k then Ents.get lt k t else some b
def Ents.insert {α β} (lt : α → α → Bool) (k : α) (v : β) : List (α × β) → List (α × β)
  | [] => [(k, v)]
  | (a, b) :: t =>
    if lt k a then (k, v) :: (a, b) :: t else if lt a k then (a, b) :: Ents.insert lt k v t else (k, v) :: t
def Ents.erase {α β} (lt : α → α → Bool) (k : α) : List (α × β) → List (α × β)
  | [] => []
  | (a, b) :: t => if lt k a then (a, b) :: t else if lt a k then (a, b) :: Ents.erase lt k t else t

/-- A map whose entries are in key order. Made only by `empty`, `insert` and `erase`. -/
structure Map (α β : Type) where
  private mk ::
  ents : List (α × β)

namespace Map
variable {α β : Type} [Key α]
def empty : Map α β := ⟨[]⟩
def get? (m : Map α β) (k : α) : Option β := Ents.get Key.lt k m.ents
def insert (m : Map α β) (k : α) (v : β) : Map α β := ⟨Ents.insert Key.lt k v m.ents⟩
def erase (m : Map α β) (k : α) : Map α β := ⟨Ents.erase Key.lt k m.ents⟩
def size (m : Map α β) : Nat := m.ents.length
def toList (m : Map α β) : List (α × β) := m.ents
end Map

def encEnt {α β} [Enc α] [Enc β] (p : α × β) : V × V := (enc p.1, enc p.2)
instance {α β} [Enc α] [Enc β] : Enc (Map α β) := ⟨fun m => .map (m.ents.map encEnt)⟩

/-! ## Operations -/

/-- The operations a language provides. `w`: 8, 16, 32 or 64 bits, unsigned. -/
inductive Op where
  | natAdd | natSub | natMul | natDiv | natMod | natLt | natLe | natEq
  | intAdd | intSub | intMul | intDiv | intMod | intLt | intLe | intEq | intOfNat | intToNat
  | uOfNat (w : Nat) | uToNat (w : Nat) | uAdd (w : Nat) | uSub (w : Nat) | uMul (w : Nat)
  | uXor (w : Nat) | uShr (w : Nat)
  | strEq | strLt | strAppend | strChars | strOfChars | natRepr | charToNat | charOfNat
  | arrEmpty | arrSize | arrGet | arrSet | arrPush
  | mapEmpty | mapGet | mapInsert | mapErase | mapSize | mapToList
  deriving Repr, DecidableEq, Inhabited

def vBool (b : Bool) : V := enc b
def vList (vs : List V) : V := List.rec (.con 0 []) (fun x _ r => .con 1 [x, r]) vs
def vOpt (o : Option V) : V := Option.casesOn o (.con 0 []) (fun a => .con 1 [a])

/-- The characters of a core list of character codes. -/
def V.chars? : V → Option (List Char)
  | .con 0 [] => some []
  | .con 1 [.nat n, t] => (V.chars? t).map (Char.ofNat n :: ·)
  | _ => none

/-- What each operation returns; on other arguments, nothing. -/
def Op.run : Op → List V → Option V
  | .natAdd, [.nat a, .nat b] => some (.nat (a + b))
  | .natSub, [.nat a, .nat b] => some (.nat (a - b))
  | .natMul, [.nat a, .nat b] => some (.nat (a * b))
  | .natDiv, [.nat a, .nat b] => some (.nat (a / b))
  | .natMod, [.nat a, .nat b] => some (.nat (a % b))
  | .natLt, [.nat a, .nat b] => some (vBool (decide (a < b)))
  | .natLe, [.nat a, .nat b] => some (vBool (decide (a ≤ b)))
  | .natEq, [.nat a, .nat b] => some (vBool (decide (a = b)))
  | .intAdd, [.int a, .int b] => some (.int (a + b))
  | .intSub, [.int a, .int b] => some (.int (a - b))
  | .intMul, [.int a, .int b] => some (.int (a * b))
  | .intDiv, [.int a, .int b] => some (.int (a / b))
  | .intMod, [.int a, .int b] => some (.int (a % b))
  | .intLt, [.int a, .int b] => some (vBool (decide (a < b)))
  | .intLe, [.int a, .int b] => some (vBool (decide (a ≤ b)))
  | .intEq, [.int a, .int b] => some (vBool (decide (a = b)))
  | .intOfNat, [.nat a] => some (.int (Int.ofNat a))
  | .intToNat, [.int a] => some (.nat a.toNat)
  | .uOfNat w, [.nat a] => some (.nat (a % 2 ^ w))
  | .uToNat _, [.nat a] => some (.nat a)
  | .uAdd w, [.nat a, .nat b] => some (.nat ((a + b) % 2 ^ w))
  | .uSub w, [.nat a, .nat b] => some (.nat ((2 ^ w - b + a) % 2 ^ w))
  | .uMul w, [.nat a, .nat b] => some (.nat (a * b % 2 ^ w))
  | .uXor _, [.nat a, .nat b] => some (.nat (a ^^^ b))
  | .uShr w, [.nat a, .nat b] => some (.nat (a >>> (b % w)))
  | .strEq, [.str a, .str b] => some (vBool (decide (a = b)))
  | .strLt, [.str a, .str b] => some (vBool (decide (a < b)))
  | .strAppend, [.str a, .str b] => some (.str (a ++ b))
  | .strChars, [.str a] => some (enc a.toList)
  | .strOfChars, [v] => v.chars?.map fun cs => .str (String.ofList cs)
  | .natRepr, [.nat a] => some (.str (Nat.repr a))
  | .charToNat, [.nat a] => some (.nat a)
  | .charOfNat, [.nat a] => some (.nat (Char.ofNat a).toNat)
  | .arrEmpty, [] => some (.arr [])
  | .arrSize, [.arr xs] => some (.nat xs.length)
  | .arrGet, [.arr xs, .nat i] => xs[i]?
  | .arrSet, [.arr xs, .nat i, x] => if i < xs.length then some (.arr (xs.set i x)) else none
  | .arrPush, [.arr xs, x] => some (.arr (xs ++ [x]))
  | .mapEmpty, [] => some (.map [])
  | .mapGet, [.map es, k] => some (vOpt (Ents.get V.lt k es))
  | .mapInsert, [.map es, k, v] => some (.map (Ents.insert V.lt k v es))
  | .mapErase, [.map es, k] => some (.map (Ents.erase V.lt k es))
  | .mapSize, [.map es] => some (.nat es.length)
  | .mapToList, [.map es] => some (vList (es.map fun p => .con 0 [p.1, p.2]))
  | _, _ => none

inductive E where
  | var (x : String)
  | lit (v : V)
  | let_ (x : String) (e b : E)
  /-- A value of type `ty`. Here and below `ty` is a name for printers; the meaning ignores it. -/
  | con (ty : String) (tag : Nat) (args : List E)
  /-- Field `i` of a value of a type with one constructor. -/
  | field (ty : String) (i : Nat) (e : E)
  | call (f : String) (args : List E)
  | prim (op : Op) (args : List E)
  | case (ty : String) (e : E) (arms : List (List String × E))

instance : Inhabited E := ⟨.lit (.nat 0)⟩

abbrev Prog := List (String × List String × E)
abbrev Env := List (String × V)

mutual
inductive Ev (P : Prog) : Env → E → V → Prop where
  | var {ρ x v} : ρ.lookup x = some v → Ev P ρ (.var x) v
  | lit {ρ v} : Ev P ρ (.lit v) v
  | let_ {ρ x e b v w} : Ev P ρ e v → Ev P ((x, v) :: ρ) b w → Ev P ρ (.let_ x e b) w
  | con {ρ ty t es vs} : Evs P ρ es vs → Ev P ρ (.con ty t es) (.con t vs)
  | field {ρ ty i e t vs v} : Ev P ρ e (.con t vs) → vs[i]? = some v → Ev P ρ (.field ty i e) v
  | call {ρ f es vs ps b v} : Evs P ρ es vs → P.lookup f = some (ps, b) → ps.length = vs.length →
      Ev P (ps.zip vs) b v → Ev P ρ (.call f es) v
  | prim {ρ op es vs v} : Evs P ρ es vs → op.run vs = some v → Ev P ρ (.prim op es) v
  | case {ρ ty e t vs arms xs b v} : Ev P ρ e (.con t vs) → arms[t]? = some (xs, b) → xs.length = vs.length →
      Ev P (xs.zip vs ++ ρ) b v → Ev P ρ (.case ty e arms) v
inductive Evs (P : Prog) : Env → List E → List V → Prop where
  | nil {ρ} : Evs P ρ [] []
  | cons {ρ e es v vs} : Ev P ρ e v → Evs P ρ es vs → Evs P ρ (e :: es) (v :: vs)
end

/-! ## One rule per operation: what it returns is what Lean's function returns -/

theorem Op.natAdd_ok (a b : Nat) : Op.natAdd.run [enc a, enc b] = some (enc (a + b)) := rfl
theorem Op.natSub_ok (a b : Nat) : Op.natSub.run [enc a, enc b] = some (enc (a - b)) := rfl
theorem Op.natMul_ok (a b : Nat) : Op.natMul.run [enc a, enc b] = some (enc (a * b)) := rfl
theorem Op.natDiv_ok (a b : Nat) : Op.natDiv.run [enc a, enc b] = some (enc (a / b)) := rfl
theorem Op.natMod_ok (a b : Nat) : Op.natMod.run [enc a, enc b] = some (enc (a % b)) := rfl
theorem Op.natLt_ok (a b : Nat) [i : Decidable (a < b)] : Op.natLt.run [enc a, enc b] = some (enc (decide (a < b))) := by
  rw [Subsingleton.elim i (Nat.decLt a b)]; rfl
theorem Op.natLe_ok (a b : Nat) [i : Decidable (a ≤ b)] : Op.natLe.run [enc a, enc b] = some (enc (decide (a ≤ b))) := by
  rw [Subsingleton.elim i (Nat.decLe a b)]; rfl
theorem Op.natEq_ok (a b : Nat) [i : Decidable (a = b)] : Op.natEq.run [enc a, enc b] = some (enc (decide (a = b))) := by
  rw [Subsingleton.elim i (instDecidableEqNat a b)]; rfl
theorem Op.strEq_ok (a b : String) [i : Decidable (a = b)] : Op.strEq.run [enc a, enc b] = some (enc (decide (a = b))) := by
  rw [Subsingleton.elim i (instDecidableEqString a b)]; rfl
theorem Op.strAppend_ok (a b : String) : Op.strAppend.run [enc a, enc b] = some (enc (a ++ b)) := rfl
theorem Op.natRepr_ok (a : Nat) : Op.natRepr.run [enc a] = some (enc (Nat.repr a)) := rfl
theorem Op.intAdd_ok (a b : Int) : Op.intAdd.run [enc a, enc b] = some (enc (a + b)) := rfl
theorem Op.intSub_ok (a b : Int) : Op.intSub.run [enc a, enc b] = some (enc (a - b)) := rfl
theorem Op.intMul_ok (a b : Int) : Op.intMul.run [enc a, enc b] = some (enc (a * b)) := rfl
theorem Op.intDiv_ok (a b : Int) : Op.intDiv.run [enc a, enc b] = some (enc (a / b)) := rfl
theorem Op.intMod_ok (a b : Int) : Op.intMod.run [enc a, enc b] = some (enc (a % b)) := rfl
theorem Op.intOfNat_ok (a : Nat) : Op.intOfNat.run [enc a] = some (enc (Int.ofNat a)) := rfl
theorem Op.intToNat_ok (a : Int) : Op.intToNat.run [enc a] = some (enc a.toNat) := rfl
theorem Op.intLt_ok (a b : Int) [i : Decidable (a < b)] : Op.intLt.run [enc a, enc b] = some (enc (decide (a < b))) := by
  simp only [Op.run, enc, vBool]; congr
theorem Op.intLe_ok (a b : Int) [i : Decidable (a ≤ b)] : Op.intLe.run [enc a, enc b] = some (enc (decide (a ≤ b))) := by
  simp only [Op.run, enc, vBool]; congr
theorem Op.intEq_ok (a b : Int) [i : Decidable (a = b)] : Op.intEq.run [enc a, enc b] = some (enc (decide (a = b))) := by
  simp only [Op.run, enc, vBool]; congr
theorem Op.uOfNat8_ok (a : Nat) : (Op.uOfNat 8).run [enc a] = some (enc (UInt8.ofNat a)) := by simp [Op.run, enc]
theorem Op.uToNat8_ok (a : UInt8) : (Op.uToNat 8).run [enc a] = some (enc a.toNat) := rfl
theorem Op.uAdd8_ok (a b : UInt8) : (Op.uAdd 8).run [enc a, enc b] = some (enc (a + b)) := by
  simp [Op.run, enc, UInt8.toNat_add]
theorem Op.uSub8_ok (a b : UInt8) : (Op.uSub 8).run [enc a, enc b] = some (enc (a - b)) := by
  simp [Op.run, enc, UInt8.toNat_sub]
theorem Op.uMul8_ok (a b : UInt8) : (Op.uMul 8).run [enc a, enc b] = some (enc (a * b)) := by
  simp [Op.run, enc, UInt8.toNat_mul]
theorem Op.uXor8_ok (a b : UInt8) : (Op.uXor 8).run [enc a, enc b] = some (enc (a ^^^ b)) := by
  simp [Op.run, enc, UInt8.toNat_xor]
theorem Op.uShr8_ok (a b : UInt8) : (Op.uShr 8).run [enc a, enc b] = some (enc (a >>> b)) := by
  simp [Op.run, enc, UInt8.toNat_shiftRight]
theorem Op.uOfNat16_ok (a : Nat) : (Op.uOfNat 16).run [enc a] = some (enc (UInt16.ofNat a)) := by simp [Op.run, enc]
theorem Op.uToNat16_ok (a : UInt16) : (Op.uToNat 16).run [enc a] = some (enc a.toNat) := rfl
theorem Op.uAdd16_ok (a b : UInt16) : (Op.uAdd 16).run [enc a, enc b] = some (enc (a + b)) := by
  simp [Op.run, enc, UInt16.toNat_add]
theorem Op.uSub16_ok (a b : UInt16) : (Op.uSub 16).run [enc a, enc b] = some (enc (a - b)) := by
  simp [Op.run, enc, UInt16.toNat_sub]
theorem Op.uMul16_ok (a b : UInt16) : (Op.uMul 16).run [enc a, enc b] = some (enc (a * b)) := by
  simp [Op.run, enc, UInt16.toNat_mul]
theorem Op.uXor16_ok (a b : UInt16) : (Op.uXor 16).run [enc a, enc b] = some (enc (a ^^^ b)) := by
  simp [Op.run, enc, UInt16.toNat_xor]
theorem Op.uShr16_ok (a b : UInt16) : (Op.uShr 16).run [enc a, enc b] = some (enc (a >>> b)) := by
  simp [Op.run, enc, UInt16.toNat_shiftRight]
theorem Op.uOfNat32_ok (a : Nat) : (Op.uOfNat 32).run [enc a] = some (enc (UInt32.ofNat a)) := by simp [Op.run, enc]
theorem Op.uToNat32_ok (a : UInt32) : (Op.uToNat 32).run [enc a] = some (enc a.toNat) := rfl
theorem Op.uAdd32_ok (a b : UInt32) : (Op.uAdd 32).run [enc a, enc b] = some (enc (a + b)) := by
  simp [Op.run, enc, UInt32.toNat_add]
theorem Op.uSub32_ok (a b : UInt32) : (Op.uSub 32).run [enc a, enc b] = some (enc (a - b)) := by
  simp [Op.run, enc, UInt32.toNat_sub]
theorem Op.uMul32_ok (a b : UInt32) : (Op.uMul 32).run [enc a, enc b] = some (enc (a * b)) := by
  simp [Op.run, enc, UInt32.toNat_mul]
theorem Op.uXor32_ok (a b : UInt32) : (Op.uXor 32).run [enc a, enc b] = some (enc (a ^^^ b)) := by
  simp [Op.run, enc, UInt32.toNat_xor]
theorem Op.uShr32_ok (a b : UInt32) : (Op.uShr 32).run [enc a, enc b] = some (enc (a >>> b)) := by
  simp [Op.run, enc, UInt32.toNat_shiftRight]
theorem Op.uOfNat64_ok (a : Nat) : (Op.uOfNat 64).run [enc a] = some (enc (UInt64.ofNat a)) := by simp [Op.run, enc]
theorem Op.uToNat64_ok (a : UInt64) : (Op.uToNat 64).run [enc a] = some (enc a.toNat) := rfl
theorem Op.uAdd64_ok (a b : UInt64) : (Op.uAdd 64).run [enc a, enc b] = some (enc (a + b)) := by
  simp [Op.run, enc, UInt64.toNat_add]
theorem Op.uSub64_ok (a b : UInt64) : (Op.uSub 64).run [enc a, enc b] = some (enc (a - b)) := by
  simp [Op.run, enc, UInt64.toNat_sub]
theorem Op.uMul64_ok (a b : UInt64) : (Op.uMul 64).run [enc a, enc b] = some (enc (a * b)) := by
  simp [Op.run, enc, UInt64.toNat_mul]
theorem Op.uXor64_ok (a b : UInt64) : (Op.uXor 64).run [enc a, enc b] = some (enc (a ^^^ b)) := by
  simp [Op.run, enc, UInt64.toNat_xor]
theorem Op.uShr64_ok (a b : UInt64) : (Op.uShr 64).run [enc a, enc b] = some (enc (a >>> b)) := by
  simp [Op.run, enc, UInt64.toNat_shiftRight]
theorem Op.strLt_ok (a b : String) [i : Decidable (a < b)] : Op.strLt.run [enc a, enc b] = some (enc (decide (a < b))) := by
  simp only [Op.run, enc, vBool]; congr
theorem Op.strChars_ok (a : String) : Op.strChars.run [enc a] = some (enc a.toList) := rfl
theorem V.chars?_enc : ∀ cs : List Char, V.chars? (enc cs) = some cs
  | [] => rfl
  | c :: cs => by
    show (V.chars? (enc cs)).map (Char.ofNat c.toNat :: ·) = _
    rw [V.chars?_enc cs]; simp
theorem Op.strOfChars_ok (cs : List Char) : Op.strOfChars.run [enc cs] = some (enc (String.ofList cs)) := by
  show (V.chars? (enc cs)).map _ = _
  rw [V.chars?_enc]; rfl
theorem Op.charToNat_ok (c : Char) : Op.charToNat.run [enc c] = some (enc c.toNat) := rfl
theorem Op.charOfNat_ok (n : Nat) : Op.charOfNat.run [enc n] = some (enc (Char.ofNat n)) := rfl

section Maps
variable {α β : Type} [Key α] [Enc β]
theorem get_enc (k : α) : ∀ es : List (α × β), Ents.get V.lt (enc k) (es.map encEnt) = (Ents.get Key.lt k es).map enc
  | [] => rfl
  | (a, b) :: t => by
    simp only [List.map, encEnt, Ents.get, Key.lt_ok]
    have := get_enc k t
    cases Key.lt k a <;> cases Key.lt a k <;> simp_all
theorem insert_enc (k : α) (v : β) : ∀ es : List (α × β),
    Ents.insert V.lt (enc k) (enc v) (es.map encEnt) = (Ents.insert Key.lt k v es).map encEnt
  | [] => rfl
  | (a, b) :: t => by
    simp only [List.map, encEnt, Ents.insert, Key.lt_ok]
    have := insert_enc k v t
    cases Key.lt k a <;> cases Key.lt a k <;> simp_all [encEnt]
theorem erase_enc (k : α) : ∀ es : List (α × β),
    Ents.erase V.lt (enc k) (es.map encEnt) = (Ents.erase Key.lt k es).map encEnt
  | [] => rfl
  | (a, b) :: t => by
    simp only [List.map, encEnt, Ents.erase, Key.lt_ok]
    have := erase_enc k t
    cases Key.lt k a <;> cases Key.lt a k <;> simp_all [encEnt]

theorem Op.mapEmpty_ok : Op.mapEmpty.run [] = some (enc (Map.empty : Map α β)) := rfl
theorem Op.mapGet_ok (m : Map α β) (k : α) : Op.mapGet.run [enc m, enc k] = some (enc (m.get? k)) := by
  show some (vOpt (Ents.get V.lt (enc k) (m.ents.map encEnt))) = _
  rw [get_enc]; unfold Map.get?; cases Ents.get Key.lt k m.ents <;> rfl
theorem Op.mapInsert_ok (m : Map α β) (k : α) (v : β) :
    Op.mapInsert.run [enc m, enc k, enc v] = some (enc (m.insert k v)) := by
  show some (V.map (Ents.insert V.lt (enc k) (enc v) (m.ents.map encEnt))) = _
  rw [insert_enc]; rfl
theorem Op.mapErase_ok (m : Map α β) (k : α) : Op.mapErase.run [enc m, enc k] = some (enc (m.erase k)) := by
  show some (V.map (Ents.erase V.lt (enc k) (m.ents.map encEnt))) = _
  rw [erase_enc]; rfl
theorem Op.mapSize_ok (m : Map α β) : Op.mapSize.run [enc m] = some (enc m.size) := by
  show some (V.nat (m.ents.map encEnt).length) = _
  rw [List.length_map]; rfl
theorem Op.mapToList_ok (m : Map α β) : Op.mapToList.run [enc m] = some (enc m.toList) := by
  show some (vList _) = _
  unfold Map.toList
  congr 1
  induction m.ents with
  | nil => rfl
  | cons p t ih => exact congrArg (fun r => V.con 1 [enc p, r]) ih
end Maps
theorem Op.arrEmpty_ok {α} [Enc α] : Op.arrEmpty.run [] = some (enc (#[] : Array α)) := rfl
theorem Op.arrSize_ok {α} [Enc α] (xs : Array α) : Op.arrSize.run [enc xs] = some (enc xs.size) := by
  simp [Op.run, enc]
theorem Op.arrGet_ok {α} [Enc α] (xs : Array α) (i : Nat) (h : i < xs.size) :
    Op.arrGet.run [enc xs, enc i] = some (enc xs[i]) := by
  simp [Op.run, enc, h]
theorem Op.arrSet_ok {α} [Enc α] (xs : Array α) (i : Nat) (x : α) (h : i < xs.size) :
    Op.arrSet.run [enc xs, enc i, enc x] = some (enc (xs.set i x h)) := by
  simp [Op.run, enc, h]
theorem Op.arrPush_ok {α} [Enc α] (xs : Array α) (x : α) :
    Op.arrPush.run [enc xs, enc x] = some (enc (xs.push x)) := by
  simp [Op.run, enc]

/-- `if h : c then x else y`. -/
theorem Ev.dite {P ρ t e0 e1} {α : Type} [Enc α] {c : Prop} [inst : Decidable c] {x : c → α} {y : ¬c → α}
    (h : Ev P ρ t (enc (decide c))) (h1 : ∀ hc, Ev P ρ e1 (enc (x hc))) (h0 : ∀ hc, Ev P ρ e0 (enc (y hc))) :
    Ev P ρ (.case "Bool" t [([], e0), ([], e1)]) (enc (if hc : c then x hc else y hc)) := by
  by_cases hc : c
  · rw [dif_pos hc]; rw [decide_eq_true hc] at h; exact .case h rfl rfl (h1 hc)
  · rw [dif_neg hc]; rw [decide_eq_false hc] at h; exact .case h rfl rfl (h0 hc)

/-- `if c then x else y`, from the Bool the condition decides. -/
theorem Ev.ite {P ρ t e0 e1} {α : Type} [Enc α] {c : Prop} [inst : Decidable c] {x y : α}
    (h : Ev P ρ t (enc (decide c))) (h1 : Ev P ρ e1 (enc x)) (h0 : Ev P ρ e0 (enc y)) :
    Ev P ρ (.case "Bool" t [([], e0), ([], e1)]) (enc (if c then x else y)) := by
  by_cases hc : c
  · rw [ite_eq_left hc]; rw [decide_eq_true hc] at h; exact .case h rfl rfl h1
  · rw [ite_eq_right hc]; rw [decide_eq_false hc] at h; exact .case h rfl rfl h0

/-- The condition `b = true` of a Bool is the Bool. -/
theorem Ev.eqTrue {P ρ t} {b : Bool} [Decidable (b = true)] (h : Ev P ρ t (enc b)) :
    Ev P ρ t (enc (decide (b = true))) := by
  have : decide (b = true) = b := by cases b <;> simp
  rw [this]; exact h

end
end Small
