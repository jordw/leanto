import Lean
import Leanto.Backend.Rust.RustAst
/-!
# The functions of generated Rust

The Rust that function bodies are written in (RustPrint.lean), as the tree that the model (RustModel.lean) and the proofs are about.
RustSyntax.lean says how it is written.
-/
namespace Leanto.Backend.Rust.Code

inductive Pat where
  | wild
  /-- `K`, `T::K`, `None` -/
  | path (p : List String)
  /-- `T::K { f: x, .. }`: fields and the names they get; `more`: with `..` -/
  | struct (p : List String) (fs : List (String × String)) (more : Bool)
  /-- `Some(x)`; `_` is no name -/
  | tuple (p : List String) (x : Option String)
  deriving BEq, Repr, Inhabited

/-- What makes a shared pointer to a value: an operator here, as `&` is. -/
abbrev arcNew : String := "std::sync::Arc::new"

mutual
inductive RE where
  | path (p : List String)
  | int (n : Nat) (suffix : Option Nat)
  | chr (n : Nat)
  | str (s : String)
  /-- `&` `*` `!` `-`, and `arcNew` -/
  | un (o : String) (e : RE)
  | bin (o : String) (a b : RE)
  | cast (e : RE) (ty : String)
  | call (f : RE) (es : List RE)
  | method (e : RE) (m : String) (es : List RE)
  | field (e : RE) (f : String)
  | index (e i : RE)
  | tuple (es : List RE)
  | struct (p : List String) (fs : List (String × RE)) (base : Option RE)
  | isMatch (e : RE) (ps : List Pat)
  | unreachable
  | ifE (q : RE) (a : B) (b : Option B)
  | ifLet (p : Pat) (e : RE) (a : B) (b : Option B)
  | matchE (e : RE) (arms : List (List Pat × RE))
  | block (b : B)
  | ret (e : RE)
  | cont
inductive St where
  /-- `let x: T = e;` -/
  | letS (x : String) (ty : Option Ast.Ty) (e : Option RE)
  | letElse (p : Pat) (e : RE) (b : B)
  | assign (x : String) (e : RE)
  | run (e : RE)
/-- Statements, and the value they end with. -/
inductive B where
  | mk (ss : List St) (last : Option RE)
end
instance : Inhabited RE := ⟨.cont⟩
instance : Inhabited B := ⟨.mk [] none⟩
instance : Inhabited St := ⟨.run .cont⟩

/-- What is a statement with no `;` after it. -/
def blockLike : RE → Bool | .ifE .. | .ifLet .. | .matchE .. | .block _ => true | _ => false

structure Fn where
  name : String
  params : List String
  loop : Bool
  body : B
  deriving Inhabited

/-- The words that are no names. -/
def keywords : List String :=
  ["as", "async", "await", "break", "const", "continue", "crate", "dyn", "else", "enum", "extern", "false", "fn", "for", "gen", "if", "impl", "in", "let",
   "loop", "match", "mod", "move", "mut", "pub", "ref", "return", "self", "static", "struct", "super", "trait", "true", "type", "unsafe", "use", "where", "while",
   "abstract", "become", "box", "do", "final", "macro", "override", "priv", "try", "typeof", "unsized", "virtual", "yield", "Self"]

end Leanto.Backend.Rust.Code
