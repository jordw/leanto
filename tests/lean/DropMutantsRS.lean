import Leanto.Backend.Rust.RustText
import tests.fixtures.small.Fixtures.DeepFree
/-!
# A file whose `impl Drop` isn't the one that gen writes is refused

What frees a value of a type made of itself is not in the model of Rust (Leanto/Backend/Rust/RustFree.lean): a file's items for it have to be the
ones that gen writes for its types. Here each item is left out, written twice, moved and written as an item of another kind, and each statement in
it, however deep, is left out, written twice and put after the next one: `lookAt` has to say of every such file that something isn't as it should be.
-/
open Lean Meta Elab Command Leanto.Frontend Leanto.Verification Leanto.Backend Leanto.Backend.Rust
open Leanto.Backend.Rust.Ast (E Q S B Item)

/-- Each list with one of `xs` changed as `f` does, left out, twice, or after the next. -/
def lists {α} (f : α → List α) (xs : List α) : List (List α) :=
  xs.zipIdx.flatMap fun (x, i) => (f x).map (xs.set i ·) ++ [xs.eraseIdx i, xs.take i ++ [x] ++ xs.drop i] ++
    match xs[i + 1]? with | some y => [(xs.set i y).set (i + 1) x] | none => []
mutual
partial def blocks : B → List B
  | .mk ss last => (lists stmts ss).map (.mk · last) ++ (last.toList.flatMap fun e => .mk ss none :: (exprs e).map (.mk ss ∘ some))
partial def stmts : S → List S
  | .letS p t (some e) => (exprs e).map (.letS p t ∘ some)
  | .letElse p e b => (exprs e).map (.letElse p · b) ++ (blocks b).map (.letElse p e)
  | .set l e => (exprs e).map (.set l) | .setOp o l e => (exprs e).map (.setOp o l)
  | .run e => (exprs e).map .run
  | .whileS qs b => (lists conds qs).map (.whileS · b) ++ (blocks b).map (.whileS qs)
  | .loop b => (blocks b).map .loop
  | _ => []
partial def conds : Q → List Q | .is e => (exprs e).map .is | .isP p e => (exprs e).map (.isP p)
partial def exprs (e : E) : List E := match e with
  | .path p => [.path (p ++ ["other"])]
  | .un o a => a :: (exprs a).map (.un o)
  | .bin o a b => a :: b :: (exprs a).map (.bin o · b) ++ (exprs b).map (.bin o a)
  | .call f es => (exprs f).map (.call · es) ++ (lists exprs es).map (.call f)
  | .method a m ts es => a :: .method a (m ++ "_other") ts es :: (exprs a).map (.method · m ts es) ++ (lists exprs es).map (.method a m ts)
  | .field a f => a :: (exprs a).map (.field · f)
  | .tup es => (lists exprs es).map .tup
  | .fn ps a => (exprs a).map (.fn ps)
  | .ifE qs a b => (lists conds qs).map (.ifE · a b) ++ (blocks a).map (.ifE qs · b) ++ b.toList.flatMap fun b => .ifE qs a none :: (blocks b).map (.ifE qs a ∘ some)
  | .matchE a arms => (exprs a).map (.matchE · arms) ++ (lists (fun (ps, g, e) => (exprs e).map (ps, g, ·)) arms).map (.matchE a)
  | .block b => (blocks b).map .block
  | _ => []
end
def items : Item → List Item
  | .impl doc allow gs tr t types consts fns => .impl doc ("dead_code" :: allow) gs tr t types consts fns :: .impl doc allow gs none t types consts fns ::
      (lists (fun f => { f with allow := ["unused"] } :: (blocks f.body).map fun b => { f with body := b }) fns).map (.impl doc allow gs tr t types consts)
  | .enum doc derive allow pub n gs cs => .enum doc ("Clone" :: derive) allow pub n gs cs :: (lists (fun _ => []) cs).map (.enum doc derive allow pub n gs)
  | _ => []

elab "#drop_mutants " ids:ident+ : command => liftTermElabM <| withoutModifyingEnv do
  let roots ← ids.toList.mapM fun i => realizeGlobalConstNoOverloadWithInfo i.raw
  let (st, _) ← HostTwin.translateWith (roots.head! ++ `module) roots true
  let (file, pub) ← moduleText st roots
  let some js := ToJS.toJS (Rust.cfgOf st) (st.fns.toList.map fun f => (f.name, f.params, f.code)) | throwError "no Rust"
  let some w ← worldOf st roots | throwError "no functions"
  let (free, _) ← freeing {} st (← plan st roots "Rust" (Rust.cfgOf st)).mirrorNames
  let wrong (f : RsFile) : List String := (lookAt f (Rust.cfgOf st) st w js (pub.map fun (f, p, _) => (f, p)) [] free).not
  unless (wrong file).isEmpty do throwError "not covered: {wrong file}\n{file.text}"
  unless free.any (fun | .impl _ _ _ (some (.app ["Drop"] [])) .. => true | _ => false) do throwError "no impl Drop"
  let mut tried : Nat := 0
  for (x, i) in file.items.zipIdx do if let .free item := x then
    let put (new : List RsItem) : RsFile := { file with items := file.items.take i ++ new ++ file.items.drop (i + 1) }
    let changed := [put [], put [x, x], put [.type item]] ++ (items item).map fun y => put [.free y]
    for f in changed do
      tried := tried + 1
      -- (two that are the same, one after the other, are no change)
      if f.text != file.text && (wrong f).isEmpty then throwError "taken:\n{f.text}"
  unless tried > 300 do throwError "only {tried} tried"
  let moved := file.items.filter (!· matches .free _) ++ (file.items.filter (· matches .free _)).reverse
  if (wrong { file with items := moved }).isEmpty then throwError "taken: the items in another order"

#drop_mutants Small.Fixtures.DeepFree.isFile Small.Fixtures.DeepFree.isLast Small.Fixtures.DeepFree.isDone Small.Fixtures.DeepFree.isLeaf
