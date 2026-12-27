import Leanto.Backend.Rust.RustText
import tests.fixtures.small.Fixtures.DeepFree
/-!
# A file whose `impl Drop` isn't the one that gen writes is refused

What frees a value of a type made of itself is not in the model of Rust (Leanto/Backend/Rust/RustFree.lean): the reader takes each
of its items for what it is where every line of it is the one that gen writes for that type. Here each line of each item is changed,
left out and written twice, and each item is left out, written twice and switched off: `readFile` has to say of every such file that
something in it isn't as gen writes it.
-/
open Lean Meta Elab Command Leanto.Core Leanto.Frontend Leanto.Verification Leanto.Backend Leanto.Backend.Rust

elab "#drop_mutants " ids:ident+ : command => liftTermElabM <| withoutModifyingEnv do
  let roots ← ids.toList.mapM fun i => realizeGlobalConstNoOverloadWithInfo i.raw
  let (st, _) ← HostTwin.translateWith (roots.head! ++ `module) roots true
  let (file, pub) ← moduleText st roots
  let some js := ToJS.toJS (Rust.cfgOf st) (st.fns.toList.map fun f => (f.name, f.params, f.code)) | throwError "no Rust"
  let some w ← worldOf st roots | throwError "no functions"
  let (free, _) ← freeing st (← plan st roots "Rust" (Rust.cfgOf st)).mirrorNames
  let wrong (text : String) : List String := (readFile text (Rust.cfgOf st) st w js (pub.map fun (f, p, _) => (f, p)) [] free).not
  unless (wrong file).isEmpty do throwError "not covered: {wrong file}\n{file}"
  unless free.any (·.any fun l => l.startsWith "impl" && (l.splitOn " Drop for ").length == 2) do throwError "no impl Drop"
  let lines := file.splitOn "\n"
  let mut kept : Array String := #[]
  let mut tried : Nat := 0
  for item in free do
    let some at_ := (List.range lines.length).find? fun i => item.isPrefixOf (lines.drop i) | throwError "not in the file:\n{item}"
    let before := lines.take at_
    let after := lines.drop (at_ + item.length)
    let whole (new : List String) := "\n".intercalate (before ++ new ++ after)
    let mut changed : List (String × List String) :=
      [("left out", []), ("written twice", item ++ [""] ++ item), ("switched off", "#[cfg(any())]" :: item),
        ("in a comment", ["/*"] ++ item ++ ["*/"])]
    for (l, i) in item.zipIdx do
      let put (new : List String) := item.take i ++ new ++ item.drop (i + 1)
      let indent := String.ofList (l.toList.takeWhile (· == ' '))
      changed := changed ++ [(s!"without `{l}`", put []), (s!"`{l}` changed", put [indent ++ "loop {} " ++ l.drop indent.length])]
      -- (a comment written twice says the same)
      unless l.startsWith "//" do changed := changed ++ [(s!"`{l}` twice", put [l, l])]
      for (a, b) in [("get_mut", "make_mut"), ("into_inner", "unwrap_or_clone"), ("std::mem::take(", "std::mem::take(&mut "),
          ("return;", "std::process::abort();"), ("parts.push", "drop"), ("pop()", "last()"), ("has_parts()", "has_parts() == false")] do
        if (l.splitOn a).length > 1 then changed := changed ++ [(s!"`{a}` to `{b}` in `{l}`", put [l.replace a b])]
    for (what, new) in changed do
      tried := tried + 1
      if (wrong (whole new)).isEmpty then kept := kept.push what
  unless tried > 500 do throwError "only {tried} tried"
  -- what is said of one line of an `impl Drop` that is changed
  let one := wrong (file.replace "while let Some(part) = parts.pop() {" "while let Some(part) = parts.pop().filter(|_| false) {")
  logInfo ("\n".intercalate (s!"accepted:" :: kept.toList ++ (one.filter (·.startsWith "what frees")).take 1))

/-- info: accepted:
what frees a value, which is not as gen writes it: impl Drop for Folder { -/
#guard_msgs in
#drop_mutants Small.Fixtures.DeepFree.isFile Small.Fixtures.DeepFree.isLast Small.Fixtures.DeepFree.isDone Small.Fixtures.DeepFree.isLeaf
