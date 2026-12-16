---
section: Added
---
- Proofs: one typing invariant for the IR evaluator. `leanto typecheck` checks
  each function (`typeOk`: it and every function it can call pass the IR type
  check), and `evalCall_hasTy` proves that such a call, on arguments of its
  parameter types, returns a value of its return type, with every primitive
  given operands of its operand types (Correctness/Eval/TypingEval.lean;
  docs/typing-invariant.md).
