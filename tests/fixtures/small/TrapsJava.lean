import Leanto.Backend.Java.JavaFile
/-!
# Java that means something else than it seems to

`File.read` says what the names in a file's tree stand for, and what Java does because of the types. Each method here has something that it has
to refuse, since Java would do something else than the proofs' tree says, or refuse the file itself.
-/
open Leanto.Backend.Java Leanto.Backend.Java.File
open Ast (Ty E S Item Method)
namespace Small.TrapsJava

def big : Ty := .name "BigInteger"
def shape (n : String) (fs : List (String × Ty)) : Item := .record [] "record" n [] fs [.name "Shape"] []
def params : List (String × Ty) :=
  [("a", big), ("b", big), ("u", .name "Long"), ("w", .name "Long"), ("c", .name "int"), ("s", .name "String"), ("q", .name "boolean"), ("xs", .app "Rt.Array" [big]), ("h", .name "Shape"), ("p", .name "Plain")]
def other : At := ⟨"Other", { path := "a.Other", outer := "Other", enums := [("E", ["X"])], fns := [{ mods := "public static", gives := big, name := "g", params := [], body := [.ret (.id "a")] }] }⟩
/-- What is said of the method `m` with the body `b`. -/
def said (gives : Ty) (b : List S) (params := params) (others : List At := []) : List String :=
  let file : Ast.File := { package := "gen", imports := importsOf, name := "M", has := [.enum [] "Plain" ["A", "B"], .union [] "Shape" [] [shape "Dot" [], shape "Circle" [("r", big)]],
    .method { mods := "public static", gives, name := "m", params, body := b }] }
  (read ⟨"", partsOf file⟩ others).not
def refused (gives : Ty) (b : List S) (others : List At := []) : Bool := said gives b params others == [] |> not
def taken (gives : Ty) (b : List S) : Bool := said gives b == []

def bool : Ty := .name "boolean"
def eq (x y : String) : List S := [.ret (.bin "==" (.id x) (.id y))]
def circle (y : String) : E := .is (.id "h") (.name "Shape.Circle") (some y)
def r (y : String) : S := .ret (.call (.mem (.id y) "r") [])
def dot : S := .set (.id "h") (.new "Shape.Dot" false [])
def no : S := .ret (.id "a")

-- `==` of two objects asks whether they are one
#guard refused bool (eq "a" "b") && refused bool (eq "u" "w") && refused bool (eq "s" "s") && refused bool (eq "h" "h")
#guard taken bool (eq "u" "c") && taken bool (eq "p" "p")
-- a number is never `null`, and is no object
#guard refused bool [.ret (.bin "==" (.id "c") (.id "null"))]
#guard taken bool [.ret (.bin "==" (.id "u") (.id "null"))]
-- an array's index is an `int`
#guard refused big [.ret (.call (.mem (.id "xs") "get") [.call (.mem (.id "u") "intValue") []])] && refused big [.ret (.call (.mem (.id "xs") "get") [.id "u"])]
#guard taken big [.ret (.call (.mem (.id "xs") "get") [.call (.mem (.id "a") "intValue") []])]
-- `y` is the `h` that was asked, and no later one: after it is set, in a block, a branch or a loop, or by the next turn of the loop
#guard taken big [.ifS (circle "y") [r "y"] [], no]
#guard refused big [.ifS (circle "y") [dot, r "y"] [], no]
#guard refused big [.ifS (circle "y") [.block [dot], r "y"] [], no]
#guard refused big [.ifS (circle "y") [.ifS (.id "q") [dot] [], r "y"] [], no]
#guard refused big [.ifS (circle "y") [.ifS (.id "q") [] [dot], r "y"] [], no]
#guard refused big [.ifS (circle "y") [.whileS (.id "true") [.ifS (.id "q") [r "y"] [], dot]] [], no]
#guard refused big [.ifS (circle "y") [.switch (.id "p") [(.consts ["A"], [dot])] (some []), r "y"] [], no]
#guard taken big [.ifS (circle "y") [.ifS (.id "q") [dot, no] [], r "y"] [], no]
-- where it is none
#guard refused big [.ifS (circle "y") [no] [r "y"], no] && refused big [.ifS (circle "y") [no] [], r "y"]
#guard refused big [.ifS (.un "!" (circle "y")) [] [], r "y"] && refused big [.ifS (.un "!" (circle "y")) [r "y"] [], no]
#guard taken big [.ifS (.un "!" (circle "y")) [no] [], r "y"]
-- a variable's name again, and a name for what isn't a variable's part
#guard refused big [.ifS (circle "a") [no] [], no]
#guard refused big [.ifS (.is (.new "Shape.Dot" false []) (.name "Shape.Circle") (some "y")) [r "y"] [], no]
-- a copy, after one of the two is another
#guard let copy := S.decl "ys" (.app "Rt.Array" [big]) (some (.call (.id "Rt.Array.copyOf") [.id "xs"])); let ys := S.ret (.id "ys"); let empty := E.call (.id "Rt.empty") []
  taken (.app "Rt.Array" [big]) [copy, ys] && refused (.app "Rt.Array" [big]) [copy, .set (.id "xs") empty, ys] && refused (.app "Rt.Array" [big]) [copy, .set (.id "ys") empty, ys]
-- a switch of constants that does nothing for the others
#guard refused big [.switch (.id "p") [(.consts ["A"], [no])] none, no]
-- `a.Other.g()` where `a` is a variable is a method of what is in it
#guard refused big [.ret (.call (.id "a.Other.g") [])] [other] && refused (.name "a.Other.E") [.ret (.id "a.Other.E.X")] [other]
#guard (said big [.ret (.call (.id "a.Other.g") [])] [] [other]).isEmpty

end Small.TrapsJava
