import Leanto
/-!
A type that has options of itself in lists: alone, beside itself in a pair, in lists of lists, in an option, in an array. The public
functions convert the host's arrays to lists and back, by functions whose proof that they end has to reach through the option.
-/
namespace Small.Fixtures.OptionLists

inductive T where
  | node (v : Nat) (alone : List (Option T)) (beside : List (T × Option T)) (twice : List (List (Option T)))
      (maybe : Option (List (Option T))) (packed : Array (Option T × Option T))

mutual
def T.shown : T → String
  | .node v a b c d e =>
    toString v ++ "(" ++ T.shownA a ++ "|" ++ T.shownB b ++ "|" ++ T.shownC c ++ "|" ++ T.shownD d ++ "|"
      ++ toString e.size ++ ")"
def T.shownO : Option T → String
  | none => "-"
  | some t => t.shown
def T.shownA : List (Option T) → String
  | [] => ""
  | x :: xs => T.shownO x ++ T.shownA xs
def T.shownB : List (T × Option T) → String
  | [] => ""
  | (x, y) :: xs => x.shown ++ T.shownO y ++ T.shownB xs
def T.shownC : List (List (Option T)) → String
  | [] => ""
  | x :: xs => "[" ++ T.shownA x ++ "]" ++ T.shownC xs
def T.shownD : Option (List (Option T)) → String
  | none => "_"
  | some x => "{" ++ T.shownA x ++ "}"
end

@[leanto] def leaf (v : Nat) : T := .node v [] [] [] none #[]
@[leanto] def gather (xs : List (Option T)) : T := .node xs.length xs [] [] none #[]
@[leanto] def wrap (t : T) : T :=
  .node 1 [some t, none] [(t, some t), (t, none)] [[some t], [], [none]] (some [none, some t]) #[(some t, none), (none, some t)]
@[leanto] def shown (t : T) : String := t.shown

end Small.Fixtures.OptionLists
