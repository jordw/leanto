import Leanto.Backend.Go.GoPrint
/-!
# A Go literal without fields

gofmt writes `T{}` however long the type is: the printer may not put the braces on two lines.
-/
open Leanto.Backend.Go

#guard !(braces (String.join (List.replicate 20 "generated.")) []).contains '\n'
#guard (braces (String.join (List.replicate 20 "generated.")) [("Val:", "x")]).contains '\n'
