import Leanto
/-! Types called what a target language already calls something of its own. -/
namespace Small.Fixtures.Names

structure Copy where
  value : Nat
  text : String

@[leanto] def bumpCopy (x : Copy) : Copy := { x with value := x.value + 0 }

inductive Clone where
  | one | two (value : Nat) (items : List String)

@[leanto] def sizeClone (x : Clone) : Nat := match x with | .one => 1 | .two v xs => v + xs.length

structure Default where
  value : Nat
  text : String

@[leanto] def bumpDefault (x : Default) : Default := { x with value := x.value + 2 }

inductive Drop where
  | one | two (value : Nat) (items : List String)

@[leanto] def sizeDrop (x : Drop) : Nat := match x with | .one => 3 | .two v xs => v + xs.length

structure Send where
  value : Nat
  text : String

@[leanto] def bumpSend (x : Send) : Send := { x with value := x.value + 4 }

inductive Sync where
  | one | two (value : Nat) (items : List String)

@[leanto] def sizeSync (x : Sync) : Nat := match x with | .one => 5 | .two v xs => v + xs.length

structure From where
  value : Nat
  text : String

@[leanto] def bumpFrom (x : From) : From := { x with value := x.value + 6 }

inductive Iterator where
  | one | two (value : Nat) (items : List String)

@[leanto] def sizeIterator (x : Iterator) : Nat := match x with | .one => 7 | .two v xs => v + xs.length

structure Eq where
  value : Nat
  text : String

@[leanto] def bumpEq (x : Eq) : Eq := { x with value := x.value + 8 }

inductive Data where
  | one | two (value : Nat) (items : List String)

@[leanto] def sizeData (x : Data) : Nat := match x with | .one => 9 | .two v xs => v + xs.length

structure Struct where
  value : Nat
  text : String

@[leanto] def bumpStruct (x : Struct) : Struct := { x with value := x.value + 10 }

inductive Integer where
  | one | two (value : Nat) (items : List String)

@[leanto] def sizeInteger (x : Integer) : Nat := match x with | .one => 11 | .two v xs => v + xs.length

structure Float where
  value : Nat
  text : String

@[leanto] def bumpFloat (x : Float) : Float := { x with value := x.value + 12 }

inductive Object where
  | one | two (value : Nat) (items : List String)

@[leanto] def sizeObject (x : Object) : Nat := match x with | .one => 13 | .two v xs => v + xs.length

structure Record where
  value : Nat
  text : String

@[leanto] def bumpRecord (x : Record) : Record := { x with value := x.value + 14 }

inductive Enum where
  | one | two (value : Nat) (items : List String)

@[leanto] def sizeEnum (x : Enum) : Nat := match x with | .one => 15 | .two v xs => v + xs.length

structure Error where
  value : Nat
  text : String

@[leanto] def bumpError (x : Error) : Error := { x with value := x.value + 16 }

inductive Result where
  | one | two (value : Nat) (items : List String)

@[leanto] def sizeResult (x : Result) : Nat := match x with | .one => 17 | .two v xs => v + xs.length

structure Response where
  value : Nat
  text : String

@[leanto] def bumpResponse (x : Response) : Response := { x with value := x.value + 18 }

inductive Request where
  | one | two (value : Nat) (items : List String)

@[leanto] def sizeRequest (x : Request) : Nat := match x with | .one => 19 | .two v xs => v + xs.length

structure Literal where
  value : Nat
  text : String

@[leanto] def bumpLiteral (x : Literal) : Literal := { x with value := x.value + 20 }

inductive Any where
  | one | two (value : Nat) (items : List String)

@[leanto] def sizeAny (x : Any) : Nat := match x with | .one => 21 | .two v xs => v + xs.length

structure Date where
  value : Nat
  text : String

@[leanto] def bumpDate (x : Date) : Date := { x with value := x.value + 22 }

inductive Time where
  | one | two (value : Nat) (items : List String)

@[leanto] def sizeTime (x : Time) : Nat := match x with | .one => 23 | .two v xs => v + xs.length

structure File where
  value : Nat
  text : String

@[leanto] def bumpFile (x : File) : File := { x with value := x.value + 24 }

inductive Process where
  | one | two (value : Nat) (items : List String)

@[leanto] def sizeProcess (x : Process) : Nat := match x with | .one => 25 | .two v xs => v + xs.length

structure Thread where
  value : Nat
  text : String

@[leanto] def bumpThread (x : Thread) : Thread := { x with value := x.value + 26 }

inductive Class where
  | one | two (value : Nat) (items : List String)

@[leanto] def sizeClass (x : Class) : Nat := match x with | .one => 27 | .two v xs => v + xs.length

structure Module where
  value : Nat
  text : String

@[leanto] def bumpModule (x : Module) : Module := { x with value := x.value + 28 }

inductive Symbol where
  | one | two (value : Nat) (items : List String)

@[leanto] def sizeSymbol (x : Symbol) : Nat := match x with | .one => 29 | .two v xs => v + xs.length

structure Number where
  value : Nat
  text : String

@[leanto] def bumpNumber (x : Number) : Number := { x with value := x.value + 30 }

inductive Promise where
  | one | two (value : Nat) (items : List String)

@[leanto] def sizePromise (x : Promise) : Nat := match x with | .one => 31 | .two v xs => v + xs.length

structure Override where
  value : Nat
  text : String

@[leanto] def bumpOverride (x : Override) : Override := { x with value := x.value + 32 }

inductive Long where
  | one | two (value : Nat) (items : List String)

@[leanto] def sizeLong (x : Long) : Nat := match x with | .one => 33 | .two v xs => v + xs.length

structure Boolean where
  value : Nat
  text : String

@[leanto] def bumpBoolean (x : Boolean) : Boolean := { x with value := x.value + 34 }

inductive Double where
  | one | two (value : Nat) (items : List String)

@[leanto] def sizeDouble (x : Double) : Nat := match x with | .one => 35 | .two v xs => v + xs.length

structure Math where
  value : Nat
  text : String

@[leanto] def bumpMath (x : Math) : Math := { x with value := x.value + 36 }

inductive System where
  | one | two (value : Nat) (items : List String)

@[leanto] def sizeSystem (x : System) : Nat := match x with | .one => 37 | .two v xs => v + xs.length

structure Rt where
  value : Nat
  text : String

@[leanto] def bumpRt (x : Rt) : Rt := { x with value := x.value + 38 }

inductive Ok where
  | one | two (value : Nat) (items : List String)

@[leanto] def sizeOk (x : Ok) : Nat := match x with | .one => 39 | .two v xs => v + xs.length

structure Err where
  value : Nat
  text : String

@[leanto] def bumpErr (x : Err) : Err := { x with value := x.value + 40 }

inductive Vec where
  | one | two (value : Nat) (items : List String)

@[leanto] def sizeVec (x : Vec) : Nat := match x with | .one => 41 | .two v xs => v + xs.length

structure Box where
  value : Nat
  text : String

@[leanto] def bumpBox (x : Box) : Box := { x with value := x.value + 42 }

inductive Some where
  | one | two (value : Nat) (items : List String)

@[leanto] def sizeSome (x : Some) : Nat := match x with | .one => 43 | .two v xs => v + xs.length

structure Node where
  value : Nat
  text : String

@[leanto] def bumpNode (x : Node) : Node := { x with value := x.value + 44 }

inductive Cons where
  | one | two (value : Nat) (items : List String)

@[leanto] def sizeCons (x : Cons) : Nat := match x with | .one => 45 | .two v xs => v + xs.length

structure Event where
  value : Nat
  text : String

@[leanto] def bumpEvent (x : Event) : Event := { x with value := x.value + 46 }

inductive Comparable where
  | one | two (value : Nat) (items : List String)

@[leanto] def sizeComparable (x : Comparable) : Nat := match x with | .one => 47 | .two v xs => v + xs.length

structure Hash where
  value : Nat
  text : String

@[leanto] def bumpHash (x : Hash) : Hash := { x with value := x.value + 48 }

inductive Range where
  | one | two (value : Nat) (items : List String)

@[leanto] def sizeRange (x : Range) : Nat := match x with | .one => 49 | .two v xs => v + xs.length

structure Protocol where
  value : Nat
  text : String

@[leanto] def bumpProtocol (x : Protocol) : Protocol := { x with value := x.value + 50 }

inductive Final where
  | one | two (value : Nat) (items : List String)

@[leanto] def sizeFinal (x : Final) : Nat := match x with | .one => 51 | .two v xs => v + xs.length

structure Sequence where
  value : Nat
  text : String

@[leanto] def bumpSequence (x : Sequence) : Sequence := { x with value := x.value + 52 }

inductive Callable where
  | one | two (value : Nat) (items : List String)

@[leanto] def sizeCallable (x : Callable) : Nat := match x with | .one => 53 | .two v xs => v + xs.length

structure Interface where
  value : Nat
  text : String

@[leanto] def bumpInterface (x : Interface) : Interface := { x with value := x.value + 54 }

inductive Tuple where
  | one | two (value : Nat) (items : List String)

@[leanto] def sizeTuple (x : Tuple) : Nat := match x with | .one => 55 | .two v xs => v + xs.length

structure Exception where
  value : Nat
  text : String

@[leanto] def bumpException (x : Exception) : Exception := { x with value := x.value + 56 }

inductive State where
  | one | two (value : Nat) (items : List String)

@[leanto] def sizeState (x : State) : Nat := match x with | .one => 57 | .two v xs => v + xs.length

end Small.Fixtures.Names
