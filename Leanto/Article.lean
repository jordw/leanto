/-!
# "a" or "an"

The decode errors of every codec (Lean's `Leanto.DecodeJson` and each
language's generated codecs) name the expected type with an article, "a Cart
(an object)" but "an Event (an object with a \"tag\")". One function picks it,
so every language's message text stays the same.
-/

namespace Leanto

/-- `"an "` before a vowel sound, else `"a "`, guessed from the spelling: an
initial a, e, i or o; an initial u unless one consonant and a vowel follow
("a Unit", "a User", but "an Update", "an Undo"). -/
def article (word : String) : String :=
  let cs := word.toList.map Char.toLower
  let vowel (c : Char) : Bool := "aeiou".contains c
  match cs with
  | 'u' :: c :: d :: _ => if !vowel c && vowel d then "a " else "an "
  | 'u' :: _ => "an "
  | c :: _ => if "aeio".contains c then "an " else "a "
  | [] => "a "

/-- `word` with its article: `withArticle "Event" = "an Event"`. -/
def withArticle (word : String) : String := article word ++ word

end Leanto
