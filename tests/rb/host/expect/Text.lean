import Shelf
open Shelf.Rb Shelf.Text

def checks : List String := [loadTree "shelf",
  raw "T = Shelf::Text",
  raw "def latin1(s) = s.encode(Encoding::ISO_8859_1)",
  chk "eq binary" "T.eq(\"café\", \"café\".b)" (eq "café" "café"),
  chk "len binary" "T.len(\"café\".b)" (len "café"),
  chk "drop binary" "T.drop(\"café\".b, 3)" (drop "café" 3),
  chk "push binary" "T.push(\"café\".b, \"é\")" (push "café" 'é'),
  chk "push binary char" "T.push(\"caf\", \"é\".b)" (push "caf" 'é'),
  chk "eq latin-1" "T.eq(latin1(\"café\"), \"café\")" (eq "café" "café"),
  chk "len latin-1" "T.len(latin1(\"naïve\"))" (len "naïve"),
  chk "eq ascii" "T.eq(\"ab\".encode(Encoding::US_ASCII), \"ab\")" (eq "ab" "ab"),
  raises "invalid UTF-8" "ArgumentError" "T.len(\"\\xff\\xfe\".b)",
  raises "invalid UTF-8 tagged UTF-8" "ArgumentError" "T.len(\"a\\xffb\")",
  raises "not a string" "ArgumentError" "T.len(:sym)",
  raises "two code points as a Char" "ArgumentError" "T.push(\"a\", \"bc\")"]

#eval emit checks
