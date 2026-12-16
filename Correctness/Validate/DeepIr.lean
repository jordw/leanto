-- Typed transcription of Fixtures.Deep's plain IR (leanto dump-ir --lean Fixtures.Deep).
-- Generated: do not edit. Each `_ir` has its function's Lean signature; a refused
-- function has no definition, and the line above it says why.
-- transcribed: 10, refused: 3
import Fixtures.Deep

-- The printer names every `if` hypothesis and match variable, used or not.
set_option linter.unusedVariables false

-- refused List.getLast: signature: 2 explicit and 0 instance Lean arguments, 1 in the IR (erased arguments are not transcribed)
-- refused List.getLastD: callee refused: List.getLast
def Fixtures.Deep.sumList_ir (x : (_root_.List _root_.Nat)) : _root_.Nat :=
  (match x with | [] => (0) | (head :: tail) => ((head + (Fixtures.Deep.sumList_ir (tail)))))

def Fixtures.Deep.doubleAll_ir (x : (_root_.List _root_.Nat)) : (_root_.List _root_.Nat) :=
  (match x with | [] => ((_root_.List.nil)) | (head :: tail) => ((_root_.List.cons ((2 * head)) ((Fixtures.Deep.doubleAll_ir (tail))))))

def Fixtures.Deep.maxList_ir (x : (_root_.List _root_.Nat)) : _root_.Nat :=
  (match x with | [] => (0) | (head :: tail) => ((let m : _root_.Nat := (Fixtures.Deep.maxList_ir (tail)); (if h1 : m < head then (head) else (m)))))

def Fixtures.Deep.alternate_ir (x : (_root_.List _root_.Nat)) (x2 : _root_.Bool) : _root_.Nat :=
  (match x with | [] => (0) | (head :: tail) => ((if h1 : (x2) = true then ((head + (Fixtures.Deep.alternate_ir (tail) (false)))) else (((2 * head) + (Fixtures.Deep.alternate_ir (tail) (true)))))))

def Fixtures.Deep.evens_ir (x : (_root_.List _root_.Nat)) : (_root_.List _root_.Nat) :=
  (match x with | [] => ((_root_.List.nil)) | (head :: tail) => ((if h1 : (head % 2) = 0 then ((_root_.List.cons (head) ((Fixtures.Deep.evens_ir (tail))))) else ((Fixtures.Deep.evens_ir (tail))))))

def Fixtures.Deep.addDigits_ir (x : (_root_.List _root_.Nat)) (x2 : (_root_.List _root_.Nat)) (x3 : _root_.Nat) : (_root_.List _root_.Nat) :=
  (match x with | [] => ((match x2 with | [] => ((if h2 : x3 = 0 then ((_root_.List.nil)) else ((_root_.List.cons (x3) ((_root_.List.nil)))))) | (head :: tail) => ((let nil2 : (_root_.List _root_.Nat) := (_root_.List.nil); (_root_.List.cons (((head + x3) % 10)) ((Fixtures.Deep.addDigits_ir (nil2) (tail) (((head + x3) / 10))))))))) | (head2 :: tail2) => ((match x2 with | [] => ((let nil3 : (_root_.List _root_.Nat) := (_root_.List.nil); (_root_.List.cons (((head2 + x3) % 10)) ((Fixtures.Deep.addDigits_ir (tail2) (nil3) (((head2 + x3) / 10))))))) | (head3 :: tail3) => ((_root_.List.cons ((((head2 + head3) + x3) % 10)) ((Fixtures.Deep.addDigits_ir (tail2) (tail3) ((((head2 + head3) + x3) / 10)))))))))

def Fixtures.Deep.triangle_ir (x : _root_.Nat) : _root_.Nat :=
  (if h0 : x = 0 then (0) else ((let n : _root_.Nat := (x - 1); ((n + 1) + (Fixtures.Deep.triangle_ir (n))))))

def Fixtures.Deep.insert_ir (x : _root_.Nat) (x2 : (_root_.List _root_.Nat)) : (_root_.List _root_.Nat) :=
  (match x2 with | [] => ((_root_.List.cons (x) ((_root_.List.nil)))) | (head :: tail) => ((if h1 : x ≤ head then ((_root_.List.cons (x) (x2))) else ((_root_.List.cons (head) ((Fixtures.Deep.insert_ir (x) (tail))))))))

def Fixtures.Deep.isort_ir (x : (_root_.List _root_.Nat)) : (_root_.List _root_.Nat) :=
  (match x with | [] => ((_root_.List.nil)) | (head :: tail) => ((Fixtures.Deep.insert_ir (head) ((Fixtures.Deep.isort_ir (tail))))))

def Fixtures.Deep.joinWith_ir (sep : _root_.String) (x : (_root_.List _root_.String)) : _root_.String :=
  (match x with | [] => ("") | (head :: tail) => ((match tail with | [] => ((let x2 : _root_.String := head; x2)) | (head2 :: tail2) => ((_root_.String.append ((_root_.String.append (head) (sep))) ((Fixtures.Deep.joinWith_ir (sep) (tail))))))))

-- refused Fixtures.Deep.describe: callee refused: List.getLastD
