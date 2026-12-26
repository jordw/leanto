/-!
# How code is put together, in any language

`Lang`: what the proof of statements asks of a language. Variables are told as if every block had its own, and a language whose
blocks have none shows only that its variables hold at least that. A body can end with a value, which most languages never write.
-/
namespace Leanto.Backend.Flow.Body

abbrev Env (V : Type) := List (String × V)
def set {V} : Env V → String → V → Env V
  | [], _, _ => []
  | (y, w) :: σ, x, v => if y = x then (x, v) :: σ else (y, w) :: set σ x v
/-- What is left of `σ'` where a block ends that began in `σ`. -/
def pop {V} (σ σ' : Env V) : Env V := σ'.drop (σ'.length - σ.length)
/-- How code ends: with a value, maybe, and what the variables are then; or it leaves. -/
inductive Ctl (V : Type) where
  | val (v : V) (σ : Env V) | ret (v : V) | cont (σ : Env V)
/-- What `b`, after code that ended so, has to do; where there is no `b`, what came of the code is the whole's. -/
def Then {V} (none : Prop) (run : Env V → Prop) (Q : Ctl V → Prop) : Ctl V → Prop
  | .val v σ1 => (none → Q (.val v σ1)) ∧ (¬ none → run σ1)
  | r => Q r

structure Lang (V : Type) where
  /-- bodies, and expressions -/
  B : Type
  X : Type
  /-- the names that mean something else, which no variable has -/
  R : String → Prop
  /-- what a body gives that ends without a value -/
  unit : V
  /-- what a variable holds that has no value yet -/
  hole : V
  Ev : Env V → X → V → Prop
  /-- the body ends, with what `Q` says -/
  Runs : Env V → B → (Ctl V → Prop) → Prop
  /-- what is so of every body that is written -/
  Normal : B → Prop
  empty : B
  letE : String → X → B → B
  letN : String → B → B
  assign : String → X → B → B
  ret : X → B
  cont : B
  /-- `a`, whose variables have names of their own, and `b` -/
  seq : B → B → B
  normal_empty : Normal empty
  normal_letE : ∀ {y x b}, Normal b → Normal (letE y x b)
  normal_letN : ∀ {y b}, Normal b → Normal (letN y b)
  normal_assign : ∀ {y x b}, Normal b → Normal (assign y x b)
  normal_seq : ∀ {a b}, Normal a → Normal b → Normal (seq a b)
  run_empty : ∀ {σ Q}, Q (.val unit σ) → Runs σ empty Q
  run_letE : ∀ {σ y x v b Q}, Normal b → ¬ R y → Ev σ x v → Runs ((y, v) :: σ) b Q → Runs σ (letE y x b) Q
  run_letN : ∀ {σ y b Q}, Normal b → ¬ R y → Runs ((y, hole) :: σ) b Q → Runs σ (letN y b) Q
  run_assign : ∀ {σ y x v b Q}, Normal b → ¬ R y → Ev σ x v → (σ.lookup y).isSome → Runs (set σ y v) b Q → Runs σ (assign y x b) Q
  run_ret : ∀ {σ x v} {Q : Ctl V → Prop}, Ev σ x v → Q (.ret v) → Runs σ (ret x) Q
  run_cont : ∀ {σ} {Q : Ctl V → Prop}, Q (.cont σ) → Runs σ cont Q
  run_seq : ∀ {σ a b Q}, Normal b → Runs σ a (Then (b = empty) (Runs · b Q) Q) → Runs σ (seq a b) Q

end Leanto.Backend.Flow.Body
