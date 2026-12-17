---
section: Added
---
- `leanto gen <Module> --to <lang> --out <dir>` takes more than one
  `--to … --out …` pair, and proves what the languages share once: the
  translation to the core and its proof once for TypeScript, Ruby, Python,
  Java and Rust (Go has its own), and the kernel's check that the program
  translates once for TypeScript, Ruby, Python and Java. Billing in all six
  languages: 333 s in one run, against about 750 s for six. The output is
  byte for byte what six runs write.
