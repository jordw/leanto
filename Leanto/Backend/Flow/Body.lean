import Leanto.Core.Core
/-!
# How code is put together, in any language

`Lang`: what the proof of statements asks of a language. Variables are told as if every block had its own, and a language whose
blocks have none shows only that its variables hold at least that. A body can end with a value, which most languages never write.
-/
namespace Leanto.Backend.Flow.Body
open Leanto.Core

abbrev Env (V : Type) := List (String × V)
def set {V} : Env V → String → V → Env V
  | [], _, _ => []
  | (y, w) :: σ, x, v => if y = x then (x, v) :: σ else (y, w) :: set σ x v
/-- What is left of `σ'` where a block ends that began in `σ`. -/
def pop {V} (σ σ' : Env V) : Env V := σ'.drop (σ'.length - σ.length)
/-- `σ2`: what may be left where a block ends that began in `σ`, with `σ1`: some of its own variables may be gone. -/
def Left {V} (σ σ1 σ2 : Env V) : Prop :=
  ∀ E, σ1.map (·.1) = E ++ σ.map (·.1) → ∃ F, σ2.map (·.1) = F ++ σ.map (·.1) ∧ (∀ y ∈ F, y ∈ E) ∧ ∀ y, y ∉ E → σ2.lookup y = σ1.lookup y
theorem Left.refl {V} {σ σ1 : Env V} : Left σ σ1 σ1 := fun E h => ⟨E, h, fun _ h => h, fun _ _ => rfl⟩
/-- How code ends: with a value, maybe, and what the variables are then; or it leaves. -/
inductive Ctl (V : Type) where
  | val (v : V) (σ : Env V) | ret (v : V) | cont (σ : Env V)
/-- What `b`, after code that ended so, has to do; where there is no `b`, a value of the code is the whole's. -/
def Then {V} (none : Prop) (unit : V) (run : Env V → Prop) (Q : Ctl V → Prop) : Ctl V → Prop
  | .val v σ1 => none ∧ Q (.val v σ1) ∨ (v = unit ∨ ¬ none) ∧ run σ1
  | r => Q r

/-- What a block that gives a variable its value has to do, for `run` and `Q` to be so of what is after it: its own variables are gone. -/
def Given {V} (σ : Env V) (run : V → Env V → Prop) (Q : Ctl V → Prop) : Ctl V → Prop
  | .val v σ1 => run v (pop σ σ1)
  | .cont σ1 => Q (.cont (pop σ σ1))
  | .ret v => Q (.ret v)

/-- What `P` says of code is so where the block it is in ended, whether or not its variables are gone then. -/
def After {V} (σ : Env V) (P : Ctl V → Prop) : Ctl V → Prop
  | .ret v => P (.ret v)
  | .cont σ1 => ∀ σ2, Left σ σ1 σ2 → P (.cont σ2)
  | .val v σ1 => ∀ σ2, Left σ σ1 σ2 → P (.val v σ2)
theorem After.here {V} {σ : Env V} {P : Ctl V → Prop} : ∀ {r}, After σ P r → P r
  | .ret _, h => h
  | .cont _, h | .val _ _, h => h _ .refl

/-- How code is written: bodies, and expressions. -/
structure Code where
  B : Type
  X : Type
  empty : B
  /-- the names of the variables that an expression needs before it -/
  names : X → List String := fun _ => []
  /-- whether a `continue` can be left out where a loop's body ends inside of a statement -/
  inner : Bool := true
  /-- a new variable of this type, with its value or without, and what comes after it -/
  letE : Ty → String → X → B → B
  letN : Ty → String → B → B
  assign : String → X → B → B
  ret : X → B
  cont : B
  /-- `a`, whose variables have names of their own, and `b` -/
  seq : B → B → B
  /-- whether a body can end with a value, and one that is a value -/
  tail : Bool
  value : X → B
  /-- `let y = { a };`, and then `b`, in a language where a body can -/
  letB : String → B → B → B
/-- What it does. -/
structure Lang (V : Type) extends Code where
  /-- the names that mean something else, which no variable has -/
  R : String → Prop
  /-- what a body gives that ends without a value -/
  unit : V
  /-- what a variable holds that has no value yet -/
  hole : V
  /-- the expression gives a value, one that this says -/
  Ev : Env V → X → (V → Prop) → Prop
  /-- the body ends, with what `Q` says -/
  Runs : Env V → B → (Ctl V → Prop) → Prop
  /-- what is so of every body that is written -/
  Normal : B → Prop
  /-- none of these names is mentioned: names that a pattern could have given, and gave not -/
  Free : List String → B → Prop
  FreeX : List String → X → Prop
  normal_empty : Normal empty
  normal_letE : ∀ {t y x b}, Normal b → Normal (letE t y x b)
  normal_letN : ∀ {t y b}, Normal b → Normal (letN t y b)
  normal_assign : ∀ {y x b}, Normal b → Normal (assign y x b)
  normal_seq : ∀ {a b}, Normal a → Normal b → Normal (seq a b)
  normal_ret : ∀ {x}, Normal (ret x)
  normal_cont : Normal cont
  normal_value : ∀ {x}, Normal (value x)
  normal_letB : ∀ {y a b}, Normal a → Normal b → Normal (letB y a b)
  free_letE : ∀ {D t y x b}, Free D (letE t y x b) → FreeX D x ∧ Free D b
  free_letN : ∀ {D t y b}, Free D (letN t y b) → Free D b
  free_assign : ∀ {D y x b}, Free D (assign y x b) → FreeX D x ∧ Free D b
  free_ret : ∀ {D x}, Free D (ret x) → FreeX D x
  free_value : ∀ {D x}, Free D (value x) → FreeX D x
  free_seq : ∀ {D a b}, Free D (seq a b) → Free D a ∧ Free D b
  free_letB : ∀ {D y a b}, Free D (letB y a b) → Free D a ∧ Free D b
  there : ∀ {γ σ x P}, FreeX (γ.map (·.1)) x → Ev (γ ++ σ) x P → Ev σ x P
  run_mono : ∀ {σ b} {Q Q' : Ctl V → Prop}, (∀ r, Q r → Q' r) → Runs σ b Q → Runs σ b Q'
  run_empty : ∀ {σ Q}, Q (.val unit σ) → Runs σ empty Q
  run_letE : ∀ {σ t y x P b Q}, Normal b → ¬ R y → Ev σ x P → (∀ v new, P v → new.map (·.1) = names x → Runs ((y, v) :: (new ++ σ)) b Q) → Runs σ (letE t y x b) Q
  run_letN : ∀ {σ t y b Q}, Normal b → ¬ R y → Runs ((y, hole) :: σ) b Q → Runs σ (letN t y b) Q
  run_assign : ∀ {σ y x P b Q}, Normal b → ¬ R y → Ev σ x P → (σ.lookup y).isSome → (∀ v new, P v → new.map (·.1) = names x → Runs (set (new ++ σ) y v) b Q) → Runs σ (assign y x b) Q
  run_ret : ∀ {σ x P} {Q : Ctl V → Prop}, Ev σ x P → (∀ v, P v → Q (.ret v)) → Runs σ (ret x) Q
  run_cont : ∀ {σ} {Q : Ctl V → Prop}, Q (.cont σ) → Runs σ cont Q
  run_seq : ∀ {σ a b Q}, Normal b → Runs σ a (After σ (Then (b = empty) unit (Runs · b Q) Q)) → Runs σ (seq a b) Q
  run_value : ∀ {σ x P} {Q : Ctl V → Prop}, tail = true → Ev σ x P → (∀ v, P v → Q (.val v σ)) → Runs σ (value x) Q
  run_letB : ∀ {σ y a b Q}, tail = true → Normal b → ¬ R y → Runs σ a (Given σ (fun v σ1 => Runs ((y, v) :: σ1) b Q) Q) → Runs σ (letB y a b) Q

end Leanto.Backend.Flow.Body
