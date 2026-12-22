import Leanto.Backend.Check.Compare
import Leanto.Backend.Rust.RustRead
/-!
# Whether generated Rust is the program it was written from

`check` reads the text of a function (RustRead.lean), runs it on unknown arguments, and compares that with the proved tree
(Compare.lean says how), without looking at how the printer (RustPrint.lean) chose what to write.

Values never change, so a reference, a copy and the value are one here (rustc checks who owns what), and a name that a
pattern gives a field is that field. Types are not checked: rustc does that.
-/
namespace Leanto.Backend.Rust
open Lean Leanto.Core Leanto.Verification Leanto.Verification.ToJS
open Leanto.Backend.Go (Data Kind)
namespace Check
open Leanto.Backend.Check
open Read (RE St B Pat)

/-- The type whose Rust name is `n`. -/
def typeNamed (n : String) : M (String × Data) := do
  match (← read).types.find? (·.2.base == n) with | some d => return d | none => throw s!"no type {n}"
def ctorNamed (d : Data) (k : String) : M (String × List (String × Ty)) := do
  let w ← read
  match d.ctors.filter (w.variant ·.1 == k) with | [c] => return c | _ => throw s!"no one constructor {k} of {d.base}"
def fieldNamed (fs : List (String × Ty)) (f : String) : M (String × Ty) := do
  let w ← read
  match fs.filter (w.field ·.1 == f) with | [c] => return c | _ => throw s!"no one field {f}"

/-- The test that a pattern is, and the names it gives. -/
def matching (e : Id) : Pat → M (Id × (M Vars))
  | .wild => do return (← mk (.bool true) bool, pure [])
  | .path ["None"] => do return (← isNull e, pure [])
  | .tuple ["Some"] x => do
    return (← not (← isNull e), match x with | none => pure [] | some x => do return [(x, ← mem e "val")])
  | .path [t, k] => do
    let (_, d) ← typeNamed t
    let (k, _) ← ctorNamed d k
    let of ← if d.shape == .enum then pure e else tag e
    return (← eqs of k, pure [])
  | .struct [t, k] fs => do
    let (_, d) ← typeNamed t
    let (k, all) ← ctorNamed d k
    unless d.shape == .union do throw s!"a pattern of {t}"
    return (← eqs (← tag e) k, fs.mapM fun (f, x) => do return (x, ← mem e (← fieldNamed all f).1 (some k)))
  | p => throw s!"the pattern {repr p}"
/-- Any of some patterns; more than one give no names. -/
def matchingAny (e : Id) (ps : List Pat) : M (Id × (M Vars)) := do
  match ps with
  | [p] => matching e p
  | ps => do
    let mut q ← mk (.bool false) bool
    for p in ps do
      if p matches .struct _ (_ :: _) | .tuple _ (some _) then throw "names in one of several patterns"
      let (t, _) ← matching e p
      q ← either q (again t)
    return (q, pure [])

partial def assigns : List St → List String
  | [] => []
  | .assign x e :: r => x :: inE e ++ assigns r
  | .letS _ _ (some e) :: r | .run e :: r => inE e ++ assigns r
  | .letElse _ e b :: r => inE e ++ inB b ++ assigns r
  | _ :: r => assigns r
where
  inB : B → List String | .mk ss e => assigns ss ++ (e.map inE).getD []
  inE : RE → List String
    | .ifE _ a b | .ifLet _ _ a b => inB a ++ (b.map inB).getD []
    | .matchE _ as => as.flatMap (inE ·.2)
    | .block b => inB b
    | _ => []

def rtCalls : List (String × (Op × List Nat)) :=
  [("str_lt", .strLt, [0, 1]), ("chars", .strChars, [0]), ("string", .strOfChars, [0]), ("json_tokens", .jsonTokens, [0]), ("json_quote", .jsonQuote, [0]),
   ("char_of_nat", .charOfNat, [0]), ("set", .arrSet, [2, 0, 1]), ("push", .arrPush, [1, 0]), ("append", .arrAppend, [0, 1]), ("slice", .arrSlice, [0, 1, 2]),
   ("array", .arrOfList, [0]), ("list_of", .arrToList, [0]), ("reverse_onto", .listRevAppend, [0, 1])]

mutual
/-- `want`: the type that is due, for a number that doesn't say its own. -/
partial def rexpr (ρ : Vars) (e : RE) (want : Option Ty := none) : M Id := do
  let go (e : RE) (want : Option Ty := none) : M Id := rexpr ρ e want
  let nat (e : RE) : M Id := go e (some .nat)
  match e with
  | .path [x] =>
    if let some e := ρ.lookup x then return e
    match x with
    | "true" => mk (.bool true) bool | "false" => mk (.bool false) bool | "None" => mk .null
    | x => do
      let (_, d) ← typeNamed x
      unless d.shape == .struct && d.ctors.all (·.2.isEmpty) do throw s!"{x} without its fields"
      obj []
  | .path ["Nat", "ZERO"] => mk (.lit 0 .nat) (some .nat) | .path ["Int", "ZERO"] => mk (.lit 0 .int) (some .int)
  | .path [t, k] => do
    let (l, d) ← typeNamed t
    let (k, fs) ← ctorNamed d k
    unless fs.isEmpty do throw s!"{t}::{k} without its fields"
    if d.shape == .enum then mk (.str k) else obj [("tag", ← mk (.str k))] (some (.data l))
  | .int n (some w) => if n < 2 ^ w then mk (.lit n (.u w)) (some (.u w)) else throw "a number too large"
  | .int n none => match want with
    | some (.u w) => if n < 2 ^ w then mk (.lit n (.u w)) want else throw "a number too large"
    | some .nat | some .int => mk (.lit n want.get!) want
    | _ => throw s!"the number {n}, of no known type"
  | .un "-" (.int n none) => match want with | some .int => mk (.lit (-n) .int) want | _ => throw s!"-{n}, of no known type"
  | .chr n => mk (.lit n .char) (some .char)
  | .str s => mk (.str s) (some .str)
  | .un "&" e | .un "*" e => go e want
  | .un "!" e => do not (← go e)
  | .bin "&&" a b => do both (← go a) (go b)
  | .bin "||" a b => do either (← go a) (go b)
  | .bin ">>" a b => do
    let x ← go a want
    let some (.u w) ← ty? x | throw ">> of another type"
    let y ← match b with
      | .int n none => mk (.lit n (.u w)) (some (.u w))
      | .bin "&" y (.int m none) => if m + 1 == w then go y (some (.u w)) else throw s!"& {m}"
      | _ => throw "a shift that may be too far"
    prim (.uShr w) [x, y]
  | .bin o a b => do
    -- a number takes its type from the other side
    let plain : RE → Bool | .int _ none | .un "-" (.int _ none) => true | _ => false
    let (x, y) ← if plain a then (do let y ← go b want; return (← go a (← ty? y), y)) else (do let x ← go a want; return (x, ← go b (← ty? x)))
    let t := (← ty? x) <|> (← ty? y)
    let cmp (n i : Op) : M Id := do
      match t with
      | some .int => prim i [x, y]
      | _ => prim n [← toNat x, ← toNat y]
    match o, t with
    | "==", some .str => prim .strEq [x, y]
    | "!=", some .str => do not (← prim .strEq [x, y])
    | "==", some (.data _) => do
      let .str k ← node y | throw "== of data"
      eqs x k
    | "!=", some (.data _) => do
      let .str k ← node y | throw "!= of data"
      not (← eqs x k)
    | "==", _ => cmp .natEq .intEq | "!=", _ => do not (← cmp .natEq .intEq)
    | "<", _ => cmp .natLt .intLt | ">=", _ => do not (← cmp .natLt .intLt)
    | "<=", _ => cmp .natLe .intLe | ">", _ => do not (← cmp .natLe .intLe)
    | "+", some .str => prim .strAppend [x, y]
    | "+", some .nat => prim .natAdd [x, y] | "-", some .nat => prim .natSub [x, y] | "*", some .nat => prim .natMul [x, y]
    | "/", some .nat => prim .natDiv [x, y] | "%", some .nat => prim .natMod [x, y]
    | "+", some .int => prim .intAdd [x, y] | "-", some .int => prim .intSub [x, y] | "*", some .int => prim .intMul [x, y]
    | "/", some .int => prim .intDiv [x, y] | "%", some .int => prim .intMod [x, y]
    | "^", some (.u w) => prim (.uXor w) [x, y]
    | o, t => throw s!"{o} of {repr t}"
  | .cast e t => do
    let w ← match t with | "u8" => pure 8 | "u16" => pure 16 | "u32" => pure 32 | "u64" => pure 64 | t => throw s!"as {t}"
    prim (.uOfNat w) [← toNat (← go e)]
  | .tuple es => do mk (.tup (← es.mapM go))
  | .field (.method e "node" []) f => do mem (← go e) f
  | .field e f => do
    let x ← go e
    if f.toList.all Char.isDigit then return ← idx x f.toNat!
    match ← node x with
    | .obj fs => do let w ← read; match fs.filter (w.field ·.1 == f) with | [(_, x)] => return x | _ => throw s!"no one field {f}"
    | _ =>
      let d ← dataAt x
      let (.struct, [(_, fs)]) := (d.shape, d.ctors) | throw s!".{f} of {d.base}"
      mem x (← fieldNamed fs f).1
  | .index a i => do
    let a ← go a
    let i ← match i with | .call (.path ["rt", "index"]) [i] => nat i | .int n none => nat (.int n none) | _ => throw "an index"
    prim .arrGet [a, i]
  | .isMatch e ps => do return (← matchingAny (← go e) ps).1
  | .struct [t] fs base => do
    let (l, d) ← typeNamed t
    let (.struct, [(_, all)]) := (d.shape, d.ctors) | throw s!"{t} is no structure"
    fields ρ l all [] fs base
  | .struct ["rt", t] fs base => do
    let (l, d) ← typeNamed s!"rt::{t}"
    let (.struct, [(_, all)]) := (d.shape, d.ctors) | throw s!"{t} is no structure"
    fields ρ l all [] fs base
  | .struct [t, k] fs none => do
    let (l, d) ← typeNamed t
    let (k, all) ← ctorNamed d k
    unless d.shape == .union do throw s!"{t} has no such constructors"
    fields ρ l all [("tag", ← mk (.str k))] fs none
  | .method (.method e "as_ref" []) "unwrap" [] => do mem (← go e) "val"
  | .method e m es => do
    let x ← go e
    let t ← ty? x
    let tail (n : Nat) : M Id := (List.range n).foldlM (fun x _ => mem x "tail") x
    match m, es, t with
    | "clone", [], _ | "to_owned", [], _ => return x
    | "to_string", [], some .str => return x
    | "to_string", [], some .nat => prim .natRepr [x]
    | "is_empty", [], some .str => do prim .strEq [x, ← mk (.str "") (some .str)]
    | "is_empty", [], _ | "is_none", [], _ => isNull x
    | "is_some", [], _ => do not (← isNull x)
    | "head", [], _ => mem x "head"
    | "tail", [], _ => mem x "tail"
    | "nth", [.int n none], _ => do mem (← tail n) "head"
    | "ends_at", [.int n none], _ => do isNull (← tail n)
    | "size", [], _ => prim .arrSize [x]
    | "to_nat", [], _ => prim .intToNat [x]
    | "to_u8_wrapping", [], _ => prim (.uOfNat 8) [x] | "to_u16_wrapping", [], _ => prim (.uOfNat 16) [x]
    | "to_u32_wrapping", [], _ => prim (.uOfNat 32) [x] | "to_u64_wrapping", [], _ => prim (.uOfNat 64) [x]
    | "wrapping_add", [y], some (.u w) => do prim (.uAdd w) [x, ← go y t]
    | "wrapping_sub", [y], some (.u w) => do prim (.uSub w) [x, ← go y t]
    | "wrapping_mul", [y], some (.u w) => do prim (.uMul w) [x, ← go y t]
    | m, _, t => throw s!".{m}() of {repr t}"
  | .call (.path p) es => match p, es with
    | ["Some"], [e] => do obj [("val", ← go e want)]
    | ["Nat", "from"], [.int n none] => nat (.int n none)
    | ["Nat", "from"], [e] => do toNat (← go e)
    | ["Int", "from"], [.int n none] => go (.int n none) (some .int)
    | ["Int", "from"], [.un "-" (.int n none)] => go (.un "-" (.int n none)) (some .int)
    | ["Int", "from"], [e] => do
      let x ← go e
      if (← ty? x) != some .nat then throw "Int::from"
      prim .intOfNat [x]
    | ["Nat", "lit"], [.str s] => match s.toNat? with | some n => mk (.lit n .nat) (some .nat) | none => throw "Nat::lit"
    | ["Int", "lit"], [.str s] => match s.toInt? with | some n => mk (.lit n .int) (some .int) | none => throw "Int::lit"
    | ["rt", "List", "new"], [] | ["rt", "Map", "new"], [] => mk .null
    | ["rt", "Array", "new"], [] => prim (.arrEmpty .nat) []
    | ["rt", "cons"], [x, y] => do let x ← go x; obj [("head", x), ("tail", ← go y)]
    | ["rt", "node"], es => do
      let some (_, d) := (← read).types.find? (·.2.kind == .map) | throw "no map"
      let some (_, fs) := d.ctors[1]? | throw "no map"
      if fs.length ≠ es.length then throw "rt::node"
      obj ((fs.map (·.1)).zip (← (fs.zip es).mapM fun ((_, t), e) => go e (match t with | .nat => some .nat | _ => none)))
    | ["rt", "reverse"], [x] => do prim .listRevAppend [← go x, ← mk .null]
    | ["rt", f], es => do
      let some (o, order) := rtCalls.lookup f | throw s!"rt::{f}"
      if order.length ≠ es.length then throw s!"rt::{f}"
      let xs ← es.mapM (go · (some .nat))
      prim o (order.map (xs[·]!))
    | [f], es => do
      if let some g := ρ.lookup f then
        let some t ← ty? g | throw s!"{f} is no function"
        if t.uncurry.1.length ≠ es.length then throw s!"{f}: arguments"
        return ← hostCall g (← (t.uncurry.1.zip es).mapM fun (t, e) => go e t)
      let w ← read
      let [(g, _)] := w.fns.filter (·.2 == f) | throw s!"no one function {f}"
      let some (ts, r) := w.sigs.lookup g | throw s!"no function {g}"
      if ts.length ≠ es.length then throw s!"{f}: arguments"
      mk (.call g (← (ts.zip es).mapM fun (t, e) => go e t)) r
    | p, _ => throw s!"a call of {"::".intercalate p}"
  -- a value that depends on a test
  | .ifE q a (some b) => do pick (← go q) (rblock ρ a want) (rblock ρ b want)
  | .ifLet p e a (some b) => do
    let (q, names) ← matching (← go e) p
    pick q (do rblock ((← names) ++ ρ) a want) (rblock ρ b want)
  | .matchE e as => do
    let x ← go e
    let rec arms : List (List Pat × RE) → M Id
      | [] => throw "a match that may find nothing"
      | (ps, e) :: r => do
        let (q, names) ← matchingAny x ps
        pick (← again q) (do rexpr ((← names) ++ ρ) e want) (arms r)
    arms as
  | .block b => rblock ρ b want
  | .unreachable => throw "unreachable!() that may be reached"
  | _ => throw "not a value"
partial def rblock (ρ : Vars) (b : B) (want : Option Ty) : M Id := match b with | .mk [] (some e) => rexpr ρ e want | _ => throw "statements in a value"
partial def fields (ρ : Vars) (l : String) (all : List (String × Ty)) (more : List (String × Id)) (fs : List (String × RE)) (base : Option RE) : M Id := do
  let fs ← fs.mapM fun (f, e) => do let (f, t) ← fieldNamed all f; return (f, ← rexpr ρ e t)
  match base with
  | some b => spread (← rexpr ρ b) fs
  | none =>
    if fs.length ≠ all.length then throw "fields that are missing"
    obj (more ++ fs) (some (.data l))
end

/-- What a function's code needs to know of it. -/
structure Of where
  args : Nat
  ret : Ty
mutual
partial def rtest (o : Of) (ρ : Vars) (q : RE) (yes no : M T) : M T := do
  match q with
  | .un "!" q => rtest o ρ q no yes
  | .bin "&&" a b => rtest o ρ a (rtest o ρ b yes no) no
  | .bin "||" a b => rtest o ρ a yes (rtest o ρ b yes no)
  | q => test (← rexpr ρ q) yes no
/-- What `e` does; `k` gets the variables after it, and its value if it has one. -/
partial def rtree (o : Of) (ρ : Vars) (e : RE) (want : Option Ty) (k : Vars → Option Id → M T) : M T := do
  match e with
  | .ifE q a b => rtest o ρ q (rrun o ρ a want k) (match b with | some b => rrun o ρ b want k | none => k ρ none)
  | .ifLet p e a b => do
    let (q, names) ← matching (← rexpr ρ e) p
    test q (do rrun o ((← names) ++ ρ) a want fun ρ' v => k (outer ρ ρ') v) (match b with | some b => rrun o ρ b want k | none => k ρ none)
  | .matchE e as => do
    let x ← rexpr ρ e
    let rec arms : List (List Pat × RE) → M T
      | [] => throw "a match that may find nothing"
      | (ps, e) :: r => do
        let (q, names) ← matchingAny x ps
        test q (do rtree o ((← names) ++ ρ) e want fun ρ' v => k (outer ρ ρ') v) (arms r)
    arms as
  | .block b => rrun o ρ b want k
  | .ret e => rtree o ρ e o.ret fun _ v => match v with | some v => leaf .ret v | none => throw "return of nothing"
  | .cont => return .cont ((ρ.drop (ρ.length - o.args)).map (·.2)) (← get).trace
  | .unreachable => return .unreachable
  | .bin "&&" .. | .bin "||" .. => do
    match ← branching (rexpr ρ e) with
    | some v => k ρ v
    | none => rtest o ρ e (do k ρ (← mk (.bool true) bool)) (do k ρ (← mk (.bool false) bool))
  | e => do k ρ (← rexpr ρ e want)
partial def rrun (o : Of) (ρ : Vars) (b : B) (want : Option Ty) (k : Vars → Option Id → M T) : M T := do
  let .mk ss last := b
  stmts o ρ ss fun ρ' => match last with
    | some e => rtree o ρ' e want fun ρ' v => k (outer ρ ρ') v
    | none => k (outer ρ ρ') none
partial def stmts (o : Of) (ρ : Vars) (ss : List St) (k : Vars → M T) : M T := do
  let given (v : Option Id) (k : Id → M T) : M T := match v with | some v => k v | none => throw "no value"
  match ss with
  | [] => k ρ
  | .letS x ty (some e) :: r =>
    let want : Option Ty := match ty with
      | ["u8"] => some (.u 8) | ["u16"] => some (.u 16) | ["u32"] => some (.u 32) | ["u64"] => some (.u 64) | ["Nat"] => some .nat | ["Int"] => some .int | _ => none
    if (assigns [.run e]).isEmpty then
      return .bind none (← rtree o ρ e want fun _ v => given v (leaf .val)) fun v => stmts o ((x, v) :: ρ) r k
    rtree o ρ e want fun ρ v => given v fun v => stmts o ((x, v) :: ρ) r k
  | .letS x _ none :: s :: r => do
    let ρ := (x, ← mk .undef) :: ρ
    if (assigns [s]).all (· == x) then
      return .bind none (← stmts o ρ [s] fun ρ => do leaf .val (← get' ρ x)) fun v => stmts o (put ρ x v) r k
    stmts o ρ (s :: r) k
  | .letS _ _ none :: [] => throw "a variable without a use"
  | .letElse p e b :: r => do
    let (q, names) ← matching (← rexpr ρ e) p
    test q (do stmts o ((← names) ++ ρ) r k) (rrun o ρ b none fun _ _ => throw "let-else that goes on")
  | .assign x e :: r => do
    let t ← ty? (← get' ρ x)
    return .bind none (← rtree o ρ e t fun _ v => given v (leaf .val)) fun v => stmts o (put ρ x v) r k
  | .run e :: r => rtree o ρ e none fun ρ _ => stmts o ρ r k
end

/-- `text` does what `f` does, or why it might not. -/
def checkFn (w : World) (name : String) (f : JFn) (g : Read.Fn) : Except String Unit := do
  if some g.name != w.fns.lookup name then throw s!"the function is {g.name}"
  let some (ts, r) := w.sigs.lookup name | throw s!"no function {name}"
  if g.params.length ≠ f.params.length || ts.length ≠ f.params.length then throw "another number of arguments"
  if g.loop != f.loop then throw "a loop"
  let go : M Unit := do
    let args ← ts.mapM fun t => fresh (some t)
    let a ← jrun f.params.length (f.params.zip args).reverse f.body fun _ => throw "proved code without an end"
    modify ({ · with trace := [] })
    let ρ := (g.params.zip args).reverse
    let o : Of := ⟨args.length, r⟩
    let b ← rrun o ρ g.body (if g.loop then none else some r) fun ρ' v =>
      if g.loop then (match v with | none => return .cont (ρ'.map (·.2)) (← get).trace | some _ => throw "a loop with a value")
      else match v with | some v => leaf .ret v | none => throw "no result"
    compare a b
  discard <| (go.run w).run {}
def check (w : World) (name : String) (f : JFn) (text : String) : Except String Unit := do checkFn w name f (← Read.readFn text)

end Check
end Leanto.Backend.Rust
