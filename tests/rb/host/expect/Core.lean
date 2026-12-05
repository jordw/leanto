import Shelf
import Comparable
open Shelf.Rb

-- A root module named like a Ruby core module (finding #13 of
-- audit/rb/REPORT.md), generated with --rb-namespace Shelfware::Gen
def checks : List String := [loadTree "comparable",
  chk "cmp" "Shelfware::Gen::Comparable.cmp(1, 2)" (Comparable.cmp 1 2),
  chk "Ruby's Comparable untouched" "1.respond_to?(:cmp, true) || ::Comparable.respond_to?(:cmp, true)" false]

#eval emit checks
