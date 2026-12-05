# working notes (folded into REPORT.md)
- F: USize add does not wrap (Lower maps USize to Nat, USize.add -> nat_add): Num.usizeAdd 6 mismatches. Lower.lean:101-104,755
- F: partial application of a function value prints as a short call: List_eraseDupsBy_loop `a3.some(r(head))` (Lean.ts) -> TypeError on eraseDups of structs; tsc should reject
- F: panic message built at runtime by string concat of constants ("PANIC at " + "Probe.Data.panicky" + ... String(80n)) - style
- F: partial app of fn param: filterBy `xs.filter(f(k))` TypeError; eraseDups on Nat crashes; tsc TS2554
- F: user fns named Number/BigInt/String shadow JS globals used by generated code -> useGlobals TypeError (Cannot mix BigInt)
- F: field `__proto__` printed `proto__` (TS & codec) but Lean JSON key `__proto__` -> wire mismatch, decode of Lean JSON fails
