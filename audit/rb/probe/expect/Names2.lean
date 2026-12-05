import Probe
open Probe.Rb Probe.Names2
def M := "Probe::Names2"
def checks : List String := [
  chk "print" s!"{M}.print_(1)" (print 1), chk "puts" s!"{M}.puts_(1)" (puts 1), chk "p" s!"{M}.p_(1)" (p 1),
  chk "loop" s!"{M}.loop_(1)" (loop 1), chk "raise" s!"{M}.raise_(1)" (raise 1), chk "it" s!"{M}.it(1)" (it 1),
  chk "then" s!"{M}.then_(1)" («then» 1), chk "end" s!"{M}.end_(1)" («end» 1), chk "self" s!"{M}.self_(1)" («self» 1),
  chk "exit" s!"{M}.exit(1)" (exit 1), chk "sleep" s!"{M}.sleep(1)" (sleep 1), chk "rand" s!"{M}.rand(1)" (rand 1),
  chk "get" s!"{M}.get([5], 3)" (get [5] 3), chk "get? (Ruby name get_)" s!"{M}.get_([5], 0)" (get? [5] 0),
  chk "get! (Ruby name get_2)" s!"{M}.get_2([5], 0)" (get! [5] 0), chk "get' (Ruby name get_3)" s!"{M}.get_3([5], 3)" (get' [5] 3),
  chk "get_ (Ruby name get_4)" s!"{M}.get_4([5], 3)" (get_ [5] 3),
  chk "locals 0" s!"{M}.locals(0)" (locals 0), chk "locals 5" s!"{M}.locals(5)" (locals 5),
  chk "recSum mkRec" s!"{M}.rec_sum({M}.mk_rec(5))" (recSum (mkRec 5)),
  chk "bump" s!"{M}.rec_sum({M}.bump({M}.mk_rec(5)))" (recSum (bump (mkRec 5))),
  chk "codec roundtrip" s!"c = {M}.rec_codec; {M}.rec_sum(c.decode(c.encode({M}.mk_rec(2))))" (recSum (mkRec 2))]
#eval emit checks
