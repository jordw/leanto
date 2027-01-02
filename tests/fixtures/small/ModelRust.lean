import Leanto.Backend.Rust.RustPrint
import Leanto.Backend.Rust.RustModel
import tests.fixtures.small.Ops
import tests.fixtures.small.Fixtures.Lists
import tests.fixtures.small.Fixtures.Unions
import Examples.Cart
import Examples.Money
import Examples.Semver
import Examples.Validators
import Examples.FeatureFlags
import Examples.Paxos
/-!
# The model of Rust, on the Rust that gen writes

`#rust_runs f on xs, ys` runs the text of `f` and of what it calls in the model (RustModel.lean), at each `x` and `y`, and
compares what comes out with Lean's `f x y`.
-/
open Lean Meta Elab Command Term Leanto.Core Leanto.Frontend Leanto.Verification
open Leanto.Backend.Rust Leanto.Backend.Rust.Model
open Leanto.Backend.Check (World)

namespace Small.ModelRust

/-- `enc`, as something that runs. -/
class Shown (α : Type) where
  v : α → V
instance : Shown Nat := ⟨.nat⟩
instance : Shown Int := ⟨.int⟩
instance : Shown String := ⟨.str⟩
instance : Shown Char := ⟨(.nat ·.toNat)⟩
instance : Shown Bool := ⟨fun b => .con (if b then 1 else 0) []⟩
instance : Shown UInt8 := ⟨(.nat ·.toNat)⟩
instance : Shown UInt16 := ⟨(.nat ·.toNat)⟩
instance : Shown UInt32 := ⟨(.nat ·.toNat)⟩
instance : Shown UInt64 := ⟨(.nat ·.toNat)⟩
instance {α} [Shown α] : Shown (List α) := ⟨fun xs => xs.foldr (fun x v => .con 1 [Shown.v x, v]) (.con 0 [])⟩
instance {α} [Shown α] : Shown (Array α) := ⟨fun xs => .arr (xs.toList.map Shown.v)⟩
instance {α} [Shown α] : Shown (Option α) := ⟨fun | none => .con 0 [] | some x => .con 1 [Shown.v x]⟩
instance {α β} [Shown α] [Shown β] : Shown (α × β) := ⟨fun (a, b) => .con 0 [Shown.v a, Shown.v b]⟩
def shownMap {α β} [Shown α] [Shown β] : Leanto.Map α β → V
  | .leaf => .con 0 [] | .node n k v l r => .con 1 [.nat n, Shown.v k, Shown.v v, shownMap l, shownMap r]
instance {α β} [Shown α] [Shown β] : Shown (Leanto.Map α β) := ⟨shownMap⟩
open Small.Fixtures.Unions Examples.Semver
instance : Shown Examples.Cart.Tier := ⟨fun | .basic => .con 0 [] | .silver => .con 1 [] | .gold => .con 2 []⟩
instance : Shown Inner := ⟨fun i => .con 0 [Shown.v i.tags, Shown.v i.n]⟩
instance : Shown Cmd := ⟨fun | .login s => .con 0 [Shown.v s] | .ping => .con 1 [] | .store i => .con 2 [Shown.v i]⟩
instance : Shown Examples.Semver.Ident := ⟨fun | .num n => .con 0 [.nat n] | .alnum s => .con 1 [.str s]⟩
instance : Shown Version := ⟨fun v => .con 0 [.nat v.major, .nat v.minor, .nat v.patch, Shown.v v.pre, Shown.v v.build]⟩

/-- How Rust holds a core value of type `t`. -/
partial def held (w : World) (t : Ty) (v : V) : Except String Val := do
  match t, v with
  | .nat, .nat n => return .nat n
  | .int, .int i => return .int i
  | .u k, .nat n => return .u k n
  | .char, .nat n => return .chr n
  | .str, .str s => return .str s
  | .arr t, .arr vs => return .arr (← vs.mapM (held w t))
  | .data l, .con tag vs => do
    let some d := w.types.lookup l | throw s!"no type {l}"
    let some (k, fs) := d.ctors[tag]? | throw s!"no constructor {tag} of {l}"
    let vs : List (String × Val) ← (fs.zip vs).mapM fun ((f, t), v) => return (w.field f, ← held w t v)
    match d.kind, vs with
    | .bool, _ => return .bool (tag == 1)
    | .list, [] | .chars, [] => return .list []
    | .list, [(_, x), (_, .list xs)] | .chars, [(_, x), (_, .list xs)] => return .list (x :: xs)
    | .opt, [] => return .none
    | .opt, [(_, x)] => return .some x
    | .pair, vs => return .tuple (vs.map (·.2))
    | .map, [] => return .leaf
    | .map, vs => return .data ["rt", "Node"] vs
    | _, vs => return .data (d.base.splitOn "::" ++ (if d.shape == .struct then [] else [w.variant k])) vs
  | t, _ => throw s!"a value that isn't of type {repr t}"

/-- Whether two values are one: fields in any order, and a literal of any type. -/
partial def same (a b : Val) : Bool := match a, b with
  | .lit i, .nat n | .lit i, .u _ n | .nat n, .lit i | .u _ n, .lit i => i == n
  | .lit i, .int j | .int j, .lit i => i == j
  | .some a, .some b => same a b
  | .tuple xs, .tuple ys | .list xs, .list ys | .arr xs, .arr ys => xs.length == ys.length && (xs.zip ys).all fun (a, b) => same a b
  | .data p fs, .data q gs => p == q && fs.length == gs.length && fs.all fun (f, a) => (gs.lookup f).any (same a)
  | a, b => a == b

unsafe def evalRuns (e : Expr) (t : Expr) : MetaM (List (List V × V)) := evalExpr (List (List V × V)) t e

/-- `writing "a" for "b"`: with a mistake in the text, which has to come out. -/
elab "#rust_runs " id:ident wrong:(" writing " str " for " str)? " on " xss:term,+ : command => liftTermElabM <| withoutModifyingEnv do
  let wrong ← match wrong with
    | some w => match w.raw[1].isStrLit?, w.raw[3].isStrLit? with | some a, some b => pure (some (a, b)) | _, _ => throwUnsupportedSyntax
    | none => pure none
  let root ← realizeGlobalConstNoOverloadWithInfo id.raw
  let (st, _) ← Leanto.Frontend.HostTwin.translateWith (root ++ `modelRust) [root] true
  let fns ← IO.mkRef ([] : List Read.Fn)
  let world ← IO.mkRef (none : Option World)
  let changed ← IO.mkRef 0
  discard <| moduleText st [root] fun w name _ f => do
    let text := f.text
    let text ← match wrong with
      | some (a, b) => do changed.modify (· + (text.splitOn b).length - 1); pure (text.replace b a)
      | none => pure text
    match if wrong.isNone then .ok f.fn else Read.readFn text with
    | .ok f => fns.modify (f :: ·); world.set (some w)
    | .error e => throwError "{name}: {e}\n{text}"
  let some w ← world.get | throwError "no function"
  let M : Model.Module := { fns := ← fns.get }
  let some f := st.plain.toList.lookup root | throwError "no function {root}"
  let some (ts, r) := w.sigs.lookup f | throwError "no function {f}"
  let some rust := w.fns.lookup f | throwError "no function {f}"
  -- the runs, as Lean does them
  let names := (List.range xss.getElems.size).map fun i => mkIdent (.mkSimple s!"x{i}")
  let args ← names.toArray.mapM fun x => `(Shown.v $x)
  let mut text ← `([([$args,*], Shown.v ($id $(names.toArray)*))])
  for (x, xs) in (names.zip xss.getElems.toList).reverse do text ← `(($xs).flatMap fun $x => $text)
  let t ← elabType (← `(List (List V × V)))
  let e ← elabTermEnsuringType text t
  synthesizeSyntheticMVarsNoPostponing
  let runs ← (unsafe evalRuns) (← instantiateMVars e) t
  if runs.isEmpty then throwError "no runs"
  if wrong.isSome && (← changed.get) != 1 then throwError "the mistake is made {← changed.get} times"
  let mut bad := 0
  for (vs, v) in runs do
    let vs ← Lean.ofExcept ((ts.zip vs).mapM (m := Except String) fun (t, v) => held w t v)
    let v ← Lean.ofExcept (held w r v)
    let out := call 100000 M rust vs
    if wrong.isSome then
      unless out.any (same v) do bad := bad + 1
      continue
    match out with
    | .some v' => unless same v v' do throwError "{rust} of {repr vs}\ngives {repr v'}\nand in Lean {repr v}"
    | .none => throwError "{rust} of {repr vs}: the model gives nothing"
  if wrong.isSome then
    if bad == 0 then throwError "the mistake doesn't come out"
  else if runs.length < 3 then throwError "only {runs.length} runs"

def nums : List Nat := [0, 1, 2, 3, 7, 10, 255, 256, 65535, 2 ^ 32 - 1, 2 ^ 32, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 70 + 3]
def wholes : List Int := nums.flatMap fun (n : Nat) => [Int.ofNat n, -Int.ofNat n]
def words : List String := ["", "a", "b", "ab", "é", "😀", "a😀", "\ufffd", "\ue000", "12", "٣"]
#rust_runs Small.Test.nats on nums, nums
#rust_runs Small.Test.ints on wholes, wholes
#rust_runs Small.Test.intConv on wholes, nums
#rust_runs Small.Test.u8 on nums.map UInt8.ofNat, nums.map UInt8.ofNat
#rust_runs Small.Test.u16 on nums.map UInt16.ofNat, nums.map UInt16.ofNat
#rust_runs Small.Test.u32 on nums.map UInt32.ofNat, nums.map UInt32.ofNat
#rust_runs Small.Test.u64 on nums.map UInt64.ofNat, nums.map UInt64.ofNat
#rust_runs Small.Test.uConv on nums.map UInt8.ofNat, nums
#rust_runs Small.Test.strs on words, words
#rust_runs Small.Test.initials on [words, [], ["x"]]
#rust_runs Small.Test.digits on words
#rust_runs Small.Test.total on nums
#rust_runs Small.Test.shift on ['a', 'z', Char.ofNat 0xd7ff, Char.ofNat 0x10ffff, '😀']
#rust_runs Small.Test.arrs on [#[], #[1, 2, 3]], [0, 1, 2, 3, 2 ^ 70], [0, 5]
#rust_runs Examples.Cart.tierPct on [.basic, .silver, .gold]
#rust_runs Examples.Money.parse on ["", "$", "$1", "$1.0", "$1.00", "$01.00", "$0.00", "-$0.00", "-$0.01", "$1,234.56", "$1234.56", "$12,34.56", "--$1.00", "$1.0a"]
#rust_runs Examples.Money.format on wholes
#rust_runs Examples.Semver.Version.parse on ["1.2.3", "1.2.3-alpha.1", "1.2.3-rc.1+x", "01.2.3", "1.2", "1.2.3-", "1.2.3+a+b", "", "18446744073709551616.0.1"]
#rust_runs Examples.Validators.luhnValid on ["", "0", "18", "79927398713", "79927398710", "12a"]
#rust_runs Examples.Validators.ibanValid on ["GB82WEST12345698765432", "GB82 WEST 1234 5698 7654 32", "GB83WEST12345698765432", ""]
#rust_runs Examples.FeatureFlags.bucket on ["new-checkout", ""], words
#rust_runs cmdSize on [.login none, .login (some words), .ping, .store ⟨["a"], 2 ^ 70⟩]
#rust_runs cmdTotal on [.login none, .login (some words), .ping, .store ⟨["a"], 2 ^ 70⟩]
#rust_runs cmdOf on nums
#rust_runs wrapCmd on nums.map (Inner.mk words)
#rust_runs Small.Fixtures.Lists.shifted on [[], [(1, [2, 3]), (2 ^ 64 - 1, [1])], [(0, [])]]
#rust_runs Small.Test.lists on [[], nums, [5]], [[], nums, [9, 1]]
#rust_runs Small.Test.slices on [#[], #[1, 2, 3]], [#[7]], [0, 1, 5], [0, 2, 2 ^ 65]
#rust_runs Small.Test.notes on [[], words, ["a", "b", "a"]]
#rust_runs Small.Test.narrow on nums
#rust_runs Small.Test.depth on ["", "()", "(()())", "((", "x"]
#rust_runs Small.Test.text on ["", "ab1", " x ", "12"], ["a", "b", "x"]
#rust_runs Small.Test.checked on [[], [1, 2], [3, 5], [9]], [0, 5, 100]
#rust_runs Small.Test.stockUp on [[], words, words ++ words.reverse, nums.map toString]
#rust_runs Small.Test.bigStock on [1, 2, 40, 300]
#rust_runs Small.Test.remove on [Small.Test.stockUp (nums.map toString), .leaf], ["0", "7", "none"]

/-- A cluster of five: what each node chose, and how the run went. -/
def paxos (seed : UInt64) (steps : Nat) : List (Option String) × UInt64 × Nat × Nat :=
  let c := Examples.Paxos.simulate ⟨5, 10, 5⟩ seed steps
  (c.chosen, c.seed, c.delivered, c.dropped)
#guard ((List.range 6).map fun s => paxos s.toUInt64 300).any (·.1.all Option.isSome)
#rust_runs paxos on (List.range 6).map Nat.toUInt64, [0, 1, 50, 300]

-- mistakes come out
#rust_runs Small.Test.checked writing "*limit <= *x" for "*limit < *x" on [[], [1, 2], [3, 5], [9]], [0, 5, 100]
#rust_runs Small.Test.checked writing "t = t.clone();" for "t = a2.clone();" on [[], [1, 2], [3, 5], [9]], [0, 5, 100]
#rust_runs paxos writing "/ 3 + 1" for "/ 2 + 1" on (List.range 6).map Nat.toUInt64, [0, 1, 50, 300]
#rust_runs Small.Test.u8 writing "a >> b" for "a >> (b & 7)" on nums.map UInt8.ofNat, nums.map UInt8.ofNat
end Small.ModelRust
