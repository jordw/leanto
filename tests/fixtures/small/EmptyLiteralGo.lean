import Leanto.Backend.Go.GoAst
/-!
# A Go literal is on one line

gofmt writes `T{}` however long the type is: the printer may not put the braces on two lines.
-/
open Leanto.Backend.Go.Ast

def long : Ty := .app (List.replicate 20 "generated") []
#guard (E.lit long []).text.endsWith "generated{}"
#guard !(E.lit long [("Val", .id "x")]).text.contains '\n'
