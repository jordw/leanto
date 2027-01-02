import LeantoFiles.Ruby
import Leanto.Cli.Gen.Linked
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

/-- How the file of the module `m` loads that of `dm`. -/
def rbRequire (m dm : List String) : String := relParts (m.map Ruby.snake).dropLast (dm.map Ruby.snake)
/-- How the file of the module `m` names what is in those of other models: by their Ruby modules. It loads those that its own model uses. -/
def rbLinks (o : Opts) (m : List String) (st : St) : MetaM Links := do
  let L ← linksOf "rb" id (fun dm => "::" ++ "::".intercalate (rbConsts o dm)) o st (whole := some "::")
  let used := (st.deps.map fun (_, dm) => dm.components.map toString).eraseDups
  return { L with imports := used.map fun dm => ("::" ++ "::".intercalate (rbConsts o dm), rbRequire m dm) }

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
  links := true
  code := "rb"; name := "Ruby"; imports := `Leanto.Backend.Ruby.RbText; lang := ``Leanto.Backend.Ruby.rbLang; ok := ``Leanto.Backend.Ruby.rbOK; suffix := `ruby
  trusted := [`Leanto.Backend.Check.Read, `Leanto.Backend.Ruby.RbSyntax, `Leanto.Backend.Ruby.RbRead, `Leanto.Backend.Dyn.Model, `Leanto.Backend.Ruby.RbModel, `Leanto.Backend.Ruby.RbRtTree, `Leanto.Backend.Ruby.RbRt]; params := .capital
  noModule o m :=
    match o.rbNamespace.find? fun n => !(n.front.isUpper && n.all fun c => c.isAlphanum || c == '_') with
    | some _ => some s!"--rb-namespace {"::".intercalate o.rbNamespace}: a Ruby module's name is of constants, as in Billing::Logic"
    | none => match o.rbNamespace ++ m.map Ruby.constant with
      | [n] => if rbClasses.contains n || rbModules.contains n then some (rbTaken o n) else none
      | n :: _ => if rbClasses.contains n then some (rbTaken o n) else none
      | [] => none
  files o m st roots := do
    let L ← rbLinks o m st
    let (file, pub) ← Ruby.moduleText st roots (rbConsts o m) (up m ++ "rt") (L := L)
    let p := path (m.map Ruby.snake)
    return {
      files := [(p ++ ".rb", file.text), ("rt.rb", Ruby.rtText),
        ("sig/" ++ p ++ ".rbs", ← Ruby.moduleSig st roots ("::".intercalate (rbConsts o m)) pub L), ("sig/rt.rbs", LeantoFiles.Ruby.sig)],
      pub := pub.map fun (f, name) => { fn := f.name, name, passes := List.replicate f.sig.1.length "value" }, source := .rb file }
  prove f := do
    let .rb file := f.source | throwError "no tree of the file"
    Ruby.proveFile file f.cfg f.base f.st f.roots f.pubRoots f.pub (key := f.key) (deps := f.deps) (at_ := rbPath f.m) (look := f.look) (L := ← rbLinks f.o f.m f.st)
  names o m st roots pub := return namesOf (← Ruby.worldOf st roots (← rbLinks o m st)) (Ruby.usedIn · (pub.map ("", ·)))
  refer _ _ dm := rbPath dm
  imported _ := rbRequire
  qualifier o dep := rbModule o (dep.module.components.map toString)
  coreName pub text := if has text s!"def unchecked_{pub}(" then "unchecked_" ++ pub else pub
  callNames plain := [Ruby.fieldName plain, plain]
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
