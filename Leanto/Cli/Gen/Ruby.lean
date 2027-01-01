import LeantoFiles.Ruby
import Leanto.Cli.Gen.Target
import Leanto.Backend.Ruby.RbText
import Leanto.Backend.Ruby.RbSig

/-! `leanto gen --to rb` -/
namespace Leanto.Cli.Gen
open Lean Meta Leanto.Frontend Leanto.Core Leanto.Verification Leanto.Backend

/-- The Ruby files that a file loads, by their paths. -/
def rbPath (m : List String) : String := "/".intercalate (m.map Ruby.snake)
/-- The Ruby modules that what the module `m` has is in. (What is leanto's own is beside `Leanto::Rt`, outside of any namespace.) -/
def rbConsts (o : Opts) (m : List String) : List String := (if m.head? == some "Leanto" then [] else o.rbNamespace) ++ m.map Ruby.constant
/-- The Ruby module that the file of the module `m` defines, as others name it. -/
def rbModule (o : Opts) (m : List String) : String := "::" ++ "::".intercalate (rbConsts o m) ++ "::"

/-- `text` with each occurrence of `path` that ends an identifier (the next
character is not an identifier character) replaced by `repl`. -/
partial def replacePath (text path repl : String) : String :=
  let p := path.toList
  let rec go : List Char → List Char → List Char
    | [], acc => acc.reverse
    | cs@(c :: rest), acc =>
      if cs.take p.length == p && !((cs.drop p.length).head?.map identChar).getD false then
        go (cs.drop p.length) (repl.toList.reverse ++ acc)
      else go rest (c :: acc)
  if p.isEmpty then text else String.ofList (go text.toList [])

/-- Ruby's own classes: `module Data` is an error where `Data` is a class. -/
def rbClasses : List String := ["Array", "BasicObject", "Binding", "Class", "Complex", "ConditionVariable", "Data", "Dir", "Encoding", "Enumerator", "Exception",
  "FalseClass", "Fiber", "File", "Float", "Hash", "IO", "Integer", "Interrupt", "MatchData", "Method", "Module", "Monitor", "Mutex", "NilClass", "Numeric",
  "Object", "Proc", "Queue", "Ractor", "Random", "Range", "Rational", "Refinement", "Regexp", "Set", "SignalException", "SizedQueue", "StopIteration", "String", "Struct", "Symbol",
  "SystemExit", "SystemStackError", "Thread", "ThreadGroup", "Time", "TracePoint", "TrueClass", "UnboundMethod", "Rt",
  "ArgumentError", "ClosedQueueError", "EOFError", "EncodingError", "FiberError", "FloatDomainError", "FrozenError", "IOError", "IndexError", "KeyError", "LoadError",
  "LocalJumpError", "NameError", "NoMatchingPatternError", "NoMatchingPatternKeyError", "NoMemoryError", "NoMethodError", "NotImplementedError", "RangeError", "RegexpError",
  "RuntimeError", "ScriptError", "SecurityError", "StandardError", "SyntaxError", "SystemCallError", "ThreadError", "TypeError", "UncaughtThrowError", "ZeroDivisionError"]
/-- Ruby's own modules, whose functions a module of functions of that name would replace for the whole program: `Math.sqrt`. -/
def rbModules : List String := ["Comparable", "Enumerable", "Errno", "FileTest", "GC", "Gem", "Kernel", "Marshal", "Math", "ObjectSpace", "Process", "RbConfig", "Signal", "Warning"]

/-- Why the Ruby module can't be called `n`. -/
def rbTaken (o : Opts) (n : String) : String :=
  s!"the Ruby module {n} would have the name of a {if rbModules.contains n then "module" else "class"} of {if n == "Rt" then "leanto's" else "Ruby's"} own: rename {if o.rbNamespace.isEmpty then "the Lean module, or put it in a module of yours with --rb-namespace <Name>" else "the one that --rb-namespace gives"}"

def rb : Target where
  code := "rb"; name := "Ruby"; imports := `Leanto.Backend.Ruby.RbText; lang := ``Leanto.Backend.Ruby.rbLang; ok := ``Leanto.Backend.Ruby.rbOK; suffix := `ruby
  trusted := [`Leanto.Backend.Check.Read, `Leanto.Backend.Ruby.RbRead, `Leanto.Backend.Dyn.Model, `Leanto.Backend.Ruby.RbModel, `Leanto.Backend.Ruby.RbRt]; params := .capital
  noModule o m :=
    match o.rbNamespace.find? fun n => !(n.front.isUpper && n.all fun c => c.isAlphanum || c == '_') with
    | some _ => some s!"--rb-namespace {"::".intercalate o.rbNamespace}: a Ruby module's name is of constants, as in Billing::Logic"
    | none => match o.rbNamespace ++ m.map Ruby.constant with
      | [n] => if rbClasses.contains n || rbModules.contains n then some (rbTaken o n) else none
      | n :: _ => if rbClasses.contains n then some (rbTaken o n) else none
      | [] => none
  files o m st roots := do
    let mod := "::".intercalate (rbConsts o m)
    let (text, pub) ← Ruby.moduleTexts st roots mod (up m ++ "rt")
    let depImports : List String := st.deps.map fun (_, dm) =>
      let rel := relParts (m.map Ruby.snake).dropLast ((dm.components.map toString).map Ruby.snake)
      s!"require_relative \"{rel}\""
    let text := if depImports.isEmpty then text else
      "\n".intercalate ((text.splitOn "\n").take 1 ++ depImports ++ (text.splitOn "\n").drop 1)
    let p := path (m.map Ruby.snake)
    return .of ([(p ++ ".rb", text), ("rt.rb", LeantoFiles.Ruby.rt),
      ("sig/" ++ p ++ ".rbs", ← Ruby.moduleSig st roots mod pub), ("sig/rt.rbs", LeantoFiles.Ruby.sig)],
      pub.map fun (f, name) => { fn := f.name, name, passes := List.replicate f.sig.1.length "value" })
  prove f := Ruby.proveText f.text f.cfg f.base f.st f.roots f.pubRoots f.pub (key := f.key) (deps := f.deps) (at_ := rbPath f.m) (look := f.look)
  names _ _ st roots pub := return namesOf (← Ruby.worldOf st roots) (Ruby.usedIn · (pub.map ("", ·)))
  refer _ _ dm := rbPath dm
  qualifier o dep := rbModule o (dep.module.components.map toString)
  ownPath := rbModule
  coreName pub text := if has text s!"def unchecked_{pub}(" then "unchecked_" ++ pub else pub
  callNames plain := [Ruby.fieldName plain, plain]
  -- RBS names every type by its full path under this model's own
  -- namespace (`::…::A::Api::Decision`): a dependency's type is that
  -- path with its own namespace instead. A signature file holds types
  -- only, so the whole path is the token.
  repoint o m reps path text := if path.endsWith ".rbs" then
      let last (r : String) : String := ((r.splitOn "::").getLast?).getD ""
      -- (an enumeration's type is its name in small letters)
      let small (s : String) : String := Ruby.snake (if s.endsWith "_" then (s.dropEnd 1).toString else s)
      reps.foldl (fun acc (w, r) => if r.startsWith "::" then
          let acc := replacePath acc (rbModule o m ++ w) r
          if w.front.isUpper then replacePath acc (rbModule o m ++ small w) ((r.dropEnd (last r).length).toString ++ small (last r)) else acc
        else acc) text
    else text
  publicName := Ruby.fieldName
  typeName c := Ruby.typeName c.getString!
  usage := "[--rb-namespace <A::B>]"
  compile := { run := fun ps =>
    [{ cmds := [("ruby", ["-w", "-e", "ARGV.each { |f| require File.expand_path(f) }"] ++ ps.filter (·.endsWith ".rb"))] },
      { cmds := [("rbs", ["-I", "sig", "validate"])], optional := true }] }
  option
    | "--rb-namespace" :: n :: r, o => some ({ o with rbNamespace := n.splitOn "::" }, r)
    | _, _ => none

end Leanto.Cli.Gen
