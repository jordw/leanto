# Changelog

All notable changes to leanto. The format follows
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/).

## Versioning

leanto is versioned `0.MINOR.PATCH` until its output settles:

- **Pin a tag.** Generated code may change between minor versions (new
  names, new runtime helpers, different formatting). A patch version fixes
  bugs and can add commands, and never changes generated code that was already correct.
- **One Lean version per release.** Each release supports exactly the Lean
  version in its `lean-toolchain` (see [CONTRIBUTING.md](CONTRIBUTING.md#lean-versions)).
  Upgrading Lean means upgrading leanto.
- Regenerate your code whenever you change the leanto version, and review the
  diff: it is the change in your generated code.

## [0.14.0] - 2027-01-02

leanto no longer reads any language. It builds each file as a syntax tree, proves that tree, and prints it. Before, it printed text and read it
back with a parser of its own, for each of the six languages. No function changes, and neither does what you call. Generated code looks different:
generate it again.

### Changed

- **An expression inside of another is in parentheses**, and every block has its braces, or its `end`: `(cents) / (people)`, `if (a) { throw b; }`,
  and Ruby's `def f(x)` … `end` where it was `def f(x) = …`. So the printers need no rules of precedence, which are easy to get wrong. Strings
  are ASCII, with the rest escaped.
- **What is proved, and what is trusted.** The theorems are about the tree that the file is printed from, and about the runtime's tree. What is
  trusted in place of the six parsers are six small printers, each tested against the language's own parser (TypeScript's, `ast`, Prism,
  `go/parser`, `javac`, `syn`) on every pair of forms, on the edges of names, strings and numbers, and on random trees; and again with one fault at
  a time put into the printer. `leanto verify` checks that the files are, byte for byte, what is printed of the proved trees.
- The runtimes (`rt.*`) are printed from trees as well, and look different for that.
- An expression can be much deeper in others than before: a sum of some 290 terms, where it was under 100. One that is too deep is refused
  with a message that says so.
- An `if` whose condition is settled by a constant in it (`if true || a`, `if a && debug` where `debug` is `false`) is left out, and only the
  branch that is taken is written.
- `#[]` is written as the language's own empty array, `[]` or `rt::Array::new()`, and not made from an empty list.
- `gen` says so if an exported function can't have its name, since another of the same model in another namespace has it (`report2`).
- `gen --certificate` lists every module of leanto's that the theorems are in terms of, worked out from the theorems themselves.

### Fixed

- A file that the target language would refuse, or read as something else, is refused with the reason: names that the language keeps for itself
  (`__debug__` in Python, `__LINE__` and `_1` in Ruby), and code nested deeper than Python or Ruby load.
- Code that didn't compile. TypeScript: types called as a word of its own types (`number`, `string`, `any`, `keyof`), and some constant conditions. Go: a type of more than
  256 constructors without fields. Rust: a variable whose values leave a part of its type open (`none` whichever way it is made,
  an `Except` that is always `ok`). In each, a comment with a line that is an order to a
  tool (`+build`, `type: ignore`, `@ts-nocheck`), or with characters that turn the text around.
- Ruby: a constant condition in a loop, on which Ruby 3.4's compiler may never end; and a constructor called `rt`, which was refused. Rust: a
  parameter called `bool`, which was refused.
- A module whose name has a letter beyond ASCII is refused for Rust, which can't find its file; for Go and Ruby the message says what to rename.
- A function that is too deep for Lean to go through is named in the refusal.
- Python: a number of more than 640 digits is written in hexadecimal, since Python refuses to load long decimals.
- Ruby: a number before a member is negated as Lean says: `-5.bit_length` is `(-5).bit_length` to Ruby.

## [0.13.1] - 2027-01-01

What the first project to move to 0.13 found. No function changes. Generate again: every Rust file loses its line of lints, and the
runtime of TypeScript changes.

### Added

- `leanto models check` and `update` take `--jobs N`, and have several models at work at once without it: as many as there are cores, 4 at
  most, and 3 GiB of free memory for each (of a container's own, if it has a limit); 2 on macOS. If all is right they write and say the same
  as one by one, which is `--jobs 1`. If a model isn't, those that were begun with it are still finished.

### Changed

- `leanto machines check` and `leanto check` say `failed, as expected` of a mutant that fails as it should. `FAIL` is for what is wrong.
- Rust: what the generated code allows of `clippy` is said once, in `lib.rs`, and no longer in each file. If you include a generated file in a
  crate of your own, take that line too.
- TypeScript: where no function has given anything that is marked as checked, a check doesn't look for the mark (about 10 ns, and it was 50).

### Fixed

- Rust: `rustc` warned of a parameter that the Lean function doesn't use.
- Go: a literal without fields whose type is long had its braces on two lines, which `gofmt` changes.
- `leanto models check` named the first model for a file of any model that isn't as generated.
- In the files' list, `.leanto-files`, a new module is in order among those that share a file.

## [0.13.0] - 2027-01-01

More of what a host can get wrong is refused, each language's model is tested for being able to fail, and the bugs that sample projects
in all six languages found are fixed. Generated code changes: generate it again.

### Breaking

- **Lean's `Except` is one type for all of your models**, in a file of its own beside the runtime: `leanto/result`. Each model's file had
  its own. Import `Except`, `ExceptOk` and the like from there: `from gen.leanto.result import ExceptOk`, `Leanto::Result::Except::Ok`,
  `result.ExceptOk` of the package `leanto/result`, `leanto.Result.Except.Ok`, `crate::leanto::result::Except`. TypeScript's stays as it was.
- **Python, Ruby and Java: a `Map` that you built by hand, and an option in an option, are checked** in the functions that take them. A wrong
  key or value in one was let through, and is now refused. A node that has passed isn't looked at again.
  One insertion into a map of 10,000 entries, handed in and out, takes about twice as long in Python (8 to 16 µs) and Ruby (9 to 19 µs).
- **TypeScript: an object that a generated function returns, and takes unchecked when you pass it back, is frozen**, with all that is in
  it: a change to it was not seen. So is an object of yours that the function gives back. This is for types with a list or a map in them.
  A list by itself, and a type with neither in it, are checked at every call, as before, and aren't frozen.
  The same insertion takes 2.2 µs, and took 0.6.
- **A `Map` with a list in it is the `Map` of the runtime**, as every other map is: its host form was a type of its own in each model's file,
  with a `Leaf` for the empty map. Where you named `MapNode`, `Map.Node` or `Map::Node` of a model's file, name the runtime's.
- Java: `Rt.Map` is a final class and no record. It has the same constructor, accessors, `equals`, `hashCode` and `toString`; a record pattern
  on it doesn't compile any more.
- gen refuses names that made code which didn't load: a module called as a class of Ruby's (`Data`) or as a module of it that it would change (`Math`), `Rt`, `Main` for Rust and the like, a
  `--package`, `--module` or `--rb-namespace` that is none, a name without a letter, digit or `_` that every language takes (`α`), and
  two such names that differ in nothing else. Those were numbered by their order, and a new function could take the name of an old one.

### Added

- `Nat.add`, `Int.ediv`, `String.append` and others by their own names (`xs.foldl Nat.add 0`) are the operations that they are. They were
  recursion a step at a time, which overflowed the stack for a large number, or refused.
- Supported now: `x.toUInt64` and the other widenings, `-x` and `~~~x` of fixed-width numbers, `match` on `Int.ofNat` and `Int.negSucc`,
  `s.front`, `s.back`, `Array.reverse`, and Euclid's `gcd b (a % b)`.
- `leanto schema diff` reports a type that gets another type parameter.
- `certificate.json` has the options, whether Lean's kernel checked the proofs, and the hashes of the model and the reader of each language.
- `gen`'s other options can be before, between or after `--to <language> --out <dir>`, and an unknown one is named.

### Fixed

- A function was refused as not proved if a helper of it was called only in what a callback is given (`g x (twice f x)`).
- A `Map` inside of a `Map`, with a list in it, was refused, and so was a model's `Map` with a list in it that another model used at other types,
  a type with a `Map` of its parameter used at a list, and a generic type made of itself that holds another of its kind (`Rose (Rose Nat)`).
- TypeScript: an argument or a variable called `package`, `await`, `rt` and the like was refused; it has a number after it there.
- Java: a `Map` of options of a type whose values need no check was refused.
- Rust: two matches beside each other in one expression, each on what a call gives, were refused as not proved.
- Go, Java and Rust: where two models' files each declare a type of Lean's own (`Sum`) or of a module that is no model's, a third that used
  one's made code that doesn't compile, called proved. It uses that one's type now, and is refused if it has to do with both.
- `leanto lint` of several modules of one folder took what each exports for the others' too.
- `leanto eval` of a model that isn't there says which there are.
- A type of yours called `Except` beside Lean's own is refused by name; in TypeScript it made a file that didn't compile.
- A type of yours called `List` or `Option` was taken for Lean's.
- `models update` removes the code of a model that was built here and is gone, and generates the models again that use a changed one.
- Python: the files turn off strict pyright's `reportUnknownVariableType`, which called the type of a long expression "partially unknown".
- `gen --compile` for Python took a module called `enum` or `types` for Python's own.
- Go: comments with specs are as `gofmt` has them. Rust: `clippy` has nothing to say of comparisons of 64 bits.
- gen again leaves `.leanto-files` as it is.
- Clearer refusals: a function that comes with Lean and can't be translated, recursion on pairs, a module that isn't there, `toString` of an
  option, and what to do about a spec where the modules have names of your own.

### Tests

- Each language's model is tried with one thing wrong, in every way, against programs run in the language. A fault that makes the
  model say what isn't so is found, or listed with the reason that no program can show it; one that makes it say less is counted.

## [0.12.9] - 2026-12-31

An internal release: generated code is the same as with 0.12.8, and so are the commands and what is proved.

### Changed

- The proofs for Go and Rust share one layer (`Leanto/Backend/Typed/`) where each had its own.
- `leanto`'s own sources are in smaller files, and proofs about runtime functions that no longer exist are gone. If you import leanto's
  modules by name: `Leanto.Backend.TypeScript.HostTS` and `TSString{Split,Find,FindStr,Pos,Utf8}` were removed. `Leanto.Core.Lib` still
  has `Leanto.Map` and `Leanto.Set`.
- The README is shorter.

## [0.12.8] - 2026-12-28

gen said "proved" of files that didn't compile: what is proved is what the code computes, and no compiler had read it. Now
`gen --compile` has one do that, and random projects of three models that use each other are generated, compiled and run in all six
languages in CI. They found the bugs under Fixed, most of them in projects of several models.

### Added

- **`leanto gen --compile`**: before anything is written, the language's own compiler or checker reads the code, with that of the models it
  uses. `leanto models check` and `update` and `bin/logic gen` take it too. Without it, gen says that no compiler has read the code.
- `crate-name` in `leanto.toml` names the crate that the models' Rust is. Without it a crate keeps the name that it has.
- `leanto api` and the schema (`onlyAssumedBy`) list the specs that only assume a function, which are no promise about it.
- `Leanto.Step` has `Hashable` and `LawfulBEq`, which `Machine.ofWorkflow` asks for.

### Changed

- **A spec that says what never happens counts** for the function that it is about: `¬ (ships (step s e) ∧ refunds (step s e))`. `--require-spec`
  took it for one that only assumes the function, and its hint showed a spec with `| _ => True`, which says nothing of the other results.
- **In Python, Ruby and Java, a field whose type is the type's parameter** (`value : α`) is checked by the functions that you pass the object
  to, no longer by the constructor in some models and by the functions in others. Another model can use the type with types of its own.
  In two places no function looks, so a wrong value there is no longer refused: in the values of a `Map` that you built yourself, and in an
  option in an option.
- A `let` that nothing reads is not in the generated code: the languages' strict settings refuse such a variable.
- In Python more variables have their type written, and `__all__` no longer has the `…Core` types, which are not for hosts.
- `leanto init` with two `--lang` is refused, and says how to add the second; it took the last. `bin/logic api --lang py` works where
  the project has other languages too.

### Fixed

In a project of several models:

- Two models with a type of the same name, and a third that uses both.
- A generic type of one model, used by another with types of its own.
- `Except` in the public functions of several models. Where the types of two models each have one in a field, gen refuses a third model that
  uses both: Go, Java and Rust didn't compile. In Go and Rust the same happened with a type that comes by way of another model alone.
- Ruby's `.rbs` named an enumeration by a function of that name (`Page` and `page`).
- A type of one model with the name of a function of another (Go), a function called `number`, `size` or `char`, and a constructor's
  parameter called as a method (Ruby).
- Imports that nothing used, which Go and strict TypeScript and Python refuse, and enumerations of another model in Ruby's `.rbs`.

In any:

- Go: two parts of an expression that are the same, and that Go needs statements for, were refused (`no rule for …`).
- Go: a generic type with a `List α` in it, used with `Char`, gave code that didn't compile. It is refused, with what to write.
- Python: one name for variables of several types, in branches of their own, which mypy refuses.
- Java: a type of yours called `List` hid Java's own. It is `List_` now.
- TypeScript: an argument called as one of its words (`package`, `await`) is refused by name, with what to do.
- `leanto check` refused a machine whose state is an `abbrev`.
- A user's type called as one that gen made up for two models' types of one name (`PageOfShop`) was renamed.
- Python: values of an enumeration in an `Array`, or in a type with a parameter, which pyright took for any `str`.
- Java: a map whose values are an `Except` with a list in it was refused.
- Rust: a warning for the name of an enum that gen makes for a value's parts.

### Known limits

- A map that has another map in its keys or values, with a list in one of them, is refused in an exported function: declare a type of your
  own for one of the two, as the message says.
- pyright, unlike mypy and Python, still takes an enumeration's values for any `str` where they are inside of a class and a sum.
- What gen refuses of generic types across models is in the [guide](docs/guide.md#models-import-each-others-generated-code).

## [0.12.7] - 2026-12-28

leanto's own code is easier to find one's way in, `leanto api` and the notes on recursion say more of what one needs, and the refund
example no longer takes a lost answer for a refusal. It also fixes what an independent project of three models ran into: a map that
TypeScript refused, and calls from one model to another. Generated code is the same, to the byte, but for those maps and for `^`.

### Changed

- **The notes on recursion say how it is reached.** `leanto lint` and `leanto gen` named the function that calls itself, and not the
  exported one that gets there, which is the one to limit: ``Called by way of `fits` → `tooDeep` → `depth`.``
- **The compiler in smaller parts.** The translation from Lean, gen, and what the six languages share are in modules of their own,
  with names in the place of positions in a tuple. [CONTRIBUTING.md](CONTRIBUTING.md) says where things are.

### Fixed

- **A map without lists beside a map whose values hold lists**, in an exported function that also takes a type that holds a list, had two
  types: TypeScript's code didn't type-check, and refused each map that it was given. If you have such a function, generate it again.
- **A map whose values hold lists, as an argument or a result of its own**: TypeScript's signature, and the one in Ruby's `.rbs`, named the map
  that the code has inside, not the one that the host gives.
- **Calls from one model to another that were refused**: a function that gives an `Except`, a type with a map whose values hold lists, a
  function called `size`, a type called `E`, a method (`Item.total`) in Java, or a caller called as a variable in the other file. Where
  a call can't be proved, the caller's file now has the function itself. Still refused: a function that takes such maps from two models
  that each declare their own (TypeScript has it), and in Ruby a caller of a model that has such maps with values of two types.
- **`a ^ b` with large numbers overflowed the stack.** It takes a step for each bit of the exponent now, in a loop, and is other code.
- A function that the host passes in, called with the same argument twice or with a part of one (`g x x`, `g p.1`) in a `fold`.
- `xs.attach` is refused with a reason and what to write.
- **`leanto api --lang` where the code is outside of the Lean project** (`out = "../service/src/acme/logic"`): the Python import has
  its package, and TypeScript and Ruby get a path from the folder that you are in, not an absolute one.
- **The [refund example](apps/refund/): a refund whose answers were all lost ended in `failed`**, "nothing was refunded", though the
  provider may have made it. If you started from this example, look at yours. It ends in `unsettled` now, and `reconcile` asks the
  provider later; four more specs say so. The hosts over HTTP took 408, 409, 425 and 429 for refusals, which they aren't.

### Added

- **More of Lean's functions of numbers**: `/`, `%`, `<<<`, `&&&` and `|||` of `UInt8` to `UInt64`; `&&&`, `|||`, `^^^`, `gcd`, `lcm`, `log2`
  and `sqrt` of `Nat`; `tdiv`, `tmod`, `fdiv` and `fmod` of `Int`.
- The refund example has hosts in Go, Java and Rust, and the consent example is compared with Lean's runs in all six languages.
- The guide has a table of conversions between leanto's numbers and those of Go, Java and Rust, and says what a cached proof rests on.

### Known limits

- Rust refuses a function with two `match`es on an `Except` written out in one string (`s!"…"`). A function of its own for the `match` is fine.

## [0.12.6] - 2026-12-27

Fixes six bugs that people met in projects of their own, and adds commands for coding agents and
people in a hurry: is this rule translatable, what do I call, what does Lean say. Generated code is
the same, but for a comment in each Python file and two pairs of brackets in Java's runtime.

### Fixed

- **`leanto models update` with a function that has no docstring, which another model uses.** It
  refused the second model in TypeScript, Python and Java, because the first one's file differed
  from what gen writes: by a comment.
- **`leanto verify --independent` works where elan has no default toolchain**, as `leanto init`
  leaves it, and doesn't take the default one's exporter for leanto's Lean.
- **`decide (limit ≤ score m)`, with a function `score` that the host passes in,** was refused as a
  call that can run more than once. It is one call. The same call written twice is still refused.
- A refusal of a translation names the function once, not twice.
- **Linters.** Error Prone finds nothing in `Rt.java`, and ruff nothing in the generated Python,
  which tells it to look elsewhere (`# ruff: noqa`): a fix would change what was proved.
- **`bin/logic gen-dev` generates every model**, not the first alone.
- **`leanto eval` with a type that has another of the module's types in a field** could say that it has no `EncodeJson`: the
  two were derived in the wrong order.
- The example that `leanto init` prints for Java imports the class from its package, `gen`, in a project without one or models.

### Added

- **`leanto lint`** says in seconds whether `gen` can translate the rules, before anything is proved about them.
- **`leanto api --lang <language>`** prints the import, types and signatures that the host calls, and the specs of each function.
- **`leanto eval --batch`**: many values from one run of Lean. `eval --model <Model>` names the model. `eval` now also takes
  arguments of a type that has no `@[leanto]` of its own but is in a signature.
- **`bin/logic` and the npm scripts** have `lint`, `api`, `models` and `model new`, and take the names of models.
- **`--json`** for `leanto models check` and `leanto machines check`: one object, with the problems and, where there is one, their file and line.
- `Leanto.Map`: `get?_insert`, and `get?_empty`, `getD_empty`, `contains_empty` and `toList_empty` for `{}`.
- The skill that `init` installs is about models, and has a page on the Lean that translates and that can be proved, whose
  examples are tested. `AGENTS.md` says what values look like in the project's language.
- `Leanto.Map` and `Leanto.Set` have `Repr`, `BEq`, `DecidableEq`, `Hashable`, `EncodeJson` and
  `DecodeJson`, so that a type that holds one can derive them, be shown by `leanto eval` and be a
  machine's state. `==` compares the entries. `Map.ofList_sorted` is proved. A project that proved this
  or one of the lemmas above itself, under that very name, takes its own out.
- In a project with models: `bin/logic machines` (`npm run logic:machines`), `LEANTO_MODEL=<Model>`
  before `bin/logic eval`, and `leanto models update --without-proofs`. Run `leanto init` again to
  get them in a project that has the older script.
- `leanto model new` adds the model to `defaultTargets`; `leanto init` gives its first model a
  `Machine.lean`, as `model new` does.
- [The guide](docs/guide.md) says which specs count for a function, where a `Workflow`'s definition
  goes, and what hosts in Java, TypeScript and Ruby met.

### Changed

- When a spec doesn't count for a function, `--require-spec` says why: which definition outside of the specs it goes through.
- Lake's progress lines before leanto's own commands are left out where there is no terminal.
- `leanto eval` prints nothing but the value on stdout: Lean's warnings go to stderr. An expression that panics has no value.
- `leanto init`, run again, brings the new skill, commands and notes to a project; files that you changed are kept.

## [0.12.5] - 2026-12-27

Fixes declarations of types with parameters that compilers and type checkers refused, and
makes a repeated `gen` faster. Code that they took is the same, except where a declaration
said the wrong type and no function of the module showed it (Ruby's signatures, mostly).

### Fixed

- **A type parameter can have any Greek letter for its name.** With `ν`, `μ`, `ω` and
  the others that leanto had no Latin letter for, `gen` refused to write Java, Go and Rust
  didn't compile, and Ruby's signatures didn't parse.
- **`Option α` in a type that is used at an `Option`, a list or a map**, as
  `Cell (Option Nat)` is, was declared as what it isn't: Java and TypeScript didn't
  compile, mypy and pyright refused the Python, and Ruby's signature was wrong. Such a
  type can have a second parameter now; [the guide](docs/guide.md) says when. No value
  is another.
- **Python: strict pyright takes `Array (Box Nat)`**, where `Box` has a parameter and is
  used at two types.

### Changed

- A repeated `gen` with `--proofs`, which has nothing to prove, takes less than half the
  time and memory that it did: 2.0 s for 4.5 s and 1.9 GB for 4.0 GB on the billing example.

## [0.12.4] - 2026-12-27

Fixes numbers that were lost as JSON in Go, and a check that was missing in Python, Ruby
and Java. Other generated code is the same.

### Fixed

- **Go: `encoding/json` writes and reads leanto's numbers.** An `rt.Nat`, `rt.Int` or
  `rt.Chars` was written as `{}`, and the value was lost. The numbers are JSON numbers
  now, with all their digits, and `rt.Chars` is a string.
- **Python, Ruby, Java: a recursive type used at two types is checked.** With a `Tree Nat`
  and a `Tree String` in one module, a function of the first took a tree of the second.
  It now often refuses a tree whose top key is of the wrong type, but not always;
  [the guide](docs/guide.md) says what isn't looked at.
- In leanto's own repository, a change to a runtime file or a template alone was not
  built: `leanto` kept the old text. Releases were not affected.

### Changed

- Proofs only: TypeScript's tree, its reader and the proof about a function are the ones
  that Python, Ruby, Java and Go have; Go and Rust share what a value is.

## [0.12.3] - 2026-12-26

Fixes Go that didn't compile, and leaves out about 3,300 lines of leanto. Code that was
right is the same.

### Fixed

- **Go: an exported function that takes a list of characters compiles.** Its signature
  said `rt.Chars` where the function that it calls takes `[]rune`. It takes and returns
  `[]rune` now.

### Changed

- Python, Ruby and Java share the table of what each operation gives, and its proof.
- The theorem about a function's tree in those three (`f.python`, `f.ruby`, `f.java`)
  speaks of Lean's own arithmetic, no longer of copies by hand of the runtimes'
  functions. The theorem about the file is the one it was.

### Removed

- The printers' own conversion of lists for the host, which `leanto gen` no longer
  used: the conversion is Lean, and proved.
- Definitions and theorems that nothing used, among them most of `Leanto.Impl` and
  `Leanto.Impl.Proofs`. No document names these, but `import Leanto` had them.

## [0.12.2] - 2026-12-25

Fixes code that didn't compile, and models that were refused, mostly where one model
uses another's types. Code that was right is the same.

### Fixed

- **A type that only an unused parameter mentions is declared.** Of
  `structure Id (α) where n : Nat`, code for `Id Pt` named a type `Pt` that no file
  declared: TypeScript, Java and Go didn't compile. Rust has no such types, and
  still refuses them.
- **Go: a field with the name of its type, from another model** (`order : Order`)
  was refused, or gave a file that didn't compile.
- Ruby and Java: a constructor with the name of another model's type is no longer
  refused.
- Rust: another model's type whose name is Rust's own (`Box`) is no longer refused if
  it has a list.
- Python, Ruby and Java: a type like `Id (List Pt)`, with an unused parameter, is no
  longer refused in a field.
- A refusal, where gen writes several languages at once, names the functions that it
  is about. It could name all of them.
- The schema says what a type of yours is applied to (`"args"`), so `leanto schema
  diff` sees `Step A` become `Step B`. A schema from before is not a difference.
- The `AGENTS.md` that `leanto init` writes said that a `List` is a linked list in
  TypeScript; it is a readonly array.

### Documentation

- All of the keys of `[defaults]` in `leanto.toml` are in
  [the guide](docs/guide.md).

## [0.12.1] - 2026-12-25

Fixes a check that TypeScript could skip. If you generate more than one model to
TypeScript, regenerate all of them: only the text of the types' marks changes, in
the calls of `rt.made` and `rt.asked`. Code that was right in the other languages
is the same.

### Fixed

- **TypeScript: a value of another model's type could go unchecked.** If two models
  each had a type of the same name in a namespace of the same name
  (`Domain.State`), one took a value that the other had returned as its own, so a
  negative number could reach a `Nat`. A type is now known by its module too.
- **Rust: a constructor with the name of another model's type** (`item` where a used
  model has the type `Item`) gave code that didn't compile, though gen said that it
  was proved, or was refused, in a type made of itself. In Ruby and Java it is
  still refused.
- Java: gen overflowed its stack on a type that never has a value of its parameter,
  such as `inductive T (α) | node (kids : List (T α)) | leaf`.
- A leanto binary that isn't of the same sources as the leanto that the project was
  built with is refused, with what to run. It gave a missing `.olean`, a feature
  that isn't supported or a type mismatch in the kernel.
- A `match` on the constructor of an array (`⟨xs⟩`) is refused with what to write
  instead.

### Documentation

- How to call the generated code in each language, and how to write a value of each
  type: [the guide](docs/guide.md#call-the-generated-code).
- Rust 1.88 or later is needed, as it was for 0.12.0.

## [0.12.0] - 2026-12-25

Types can be made of themselves in more ways, `for` works over lists and arrays,
and arguments that are known to be right aren't checked again in TypeScript and
Go. Regenerate, and review the diff: generated code changes.

### Breaking

- **Rust: the crate is named after the model.** A single model `Foo.Api` gives the
  crate `foo`; it was `api`. Change `use api::` and your `Cargo.toml`, or pass
  `--crate-name api`. With `leanto models`, a crate that you have keeps its name.
- **Rust: a type made of itself has an `impl Drop`**, so you can't move a field out
  of a value that you own, or take one with `..old` (E0509). Match on a reference
  and clone what you keep.
- Rust: a function that is now a loop takes its numbers by value:
  `split(cents: Nat, people: Nat)`.
- **Go 1.24 or later** is needed; it was 1.23.
- A function or a parameter whose name isn't an identifier, such as `«sum up»`, is
  called by its own letters (`sum_up`), not `x`.
- A type of yours named `Pair` or `Map` outside of a namespace is refused: see Fixed.
- Rust: `Nat` has no `to_i8_wrapping`, `to_i16_wrapping`, `to_i32_wrapping` and
  `to_i64_wrapping` any more.

### Added

- Types made of themselves inside of lists, arrays, options, pairs and maps, by way
  of each other (`mutual`), and with type parameters.
- `for` in `Id.run do` over lists and arrays, with `let mut`, `break`, `continue`
  and `return`.
- A function that calls itself for the rest of the list that it makes
  (`x :: f rest`) is a loop, so a long list doesn't overflow the stack.
- A function can recurse on what `termination_by` says, if that is one number, or
  on what Lean finds itself, as in one that counts up to a bound.
- `--crate-name` names the Rust crate.
- Types in lists of options of themselves (`List (Option T)` in `T`) can be passed
  in and returned.

### Changed

- **TypeScript doesn't check again what a generated function returned**, if you pass
  it back as it is, and **Go checks a map of 64 entries or more once**, and after
  that only what is new in it. So don't change a value in place after passing it in
  or getting it back.
- TypeScript checks a value made of itself in a loop, where its parts are fields.
- Rust frees a value made of itself in a loop. A few generic types are the
  exception; `gen` says so. Freeing such values takes longer.
- Go: a simpler runtime for text, which takes up to about 2.5 times as long.
- Rust: a `Nat` or an `Int` is read from text by `num-bigint` alone, which takes longer for thousands of digits.

### Fixed

- **A type of yours named `Pair`, in no namespace, was taken for Lean's `α × β`**, if a
  model had both: with its fields in the other order, a function gave wrong answers,
  in all six languages and with its proofs checked. It is refused now, with what to
  do: rename it, or put it in a namespace. If you have one, regenerate.
- Java: what is put where a type's parameter is, in a type made of itself, is checked
  if the type is used at one type. One that is used at two still isn't, in Python and
  Ruby either.
- Fields named with a keyword or a space (`«class»`, `«x y»`) work beside lists. A
  type's name that a language can't have is refused with what to rename.
- A function that makes a list can have a name with a prime.
- Ruby and Rust: a public function keeps its name if a helper would have it too;
  it could become `split_onto2`.
- The generated Java and Python of a type with a parameter, used at a pair, passes
  `javac -Werror`, mypy and pyright.
- What `gen` says of `while`, of a type inside of another that holds it, and of
  calls of a function passed in from inside of a loop.

## [0.11.1] - 2026-12-24

Ruby, Python and Java now check what is in the lists and arrays of your records
and unions. Regenerate, and review the diff: in these three languages the checks
and their messages change, and the layout of Ruby's `.rbs` files. The rest of the
generated code stays as it was.

### Fixed

- **Ruby, Python, Java: a wrong value inside a list or an array of a record or a
  union is refused**, such as a negative `Nat`, a `nil`, `None` or `null`, or a
  string among numbers. Only the field itself was looked at, so generated code
  could go on with such a value. TypeScript refused them already. Code that passed
  one now gets an error, from the constructor or from the function it is
  passed to.
  - This goes through the list each time. For a state with a long list that is
    passed back in at each step it adds up: a Raft step in Python took 3
    microseconds, and takes 33 with a log of 1,000 entries and 170 with
    10,000.
  - Java still doesn't look at the elements of an array of `α` in a recursive
    type with the parameter `α`.
- Java: `==` between two `UInt8` or two `Char` fields is accepted. `gen` refused it
  with "the file isn't what was proved".
- TypeScript: a loop that goes round with one of two constructors, such as
  `run n (if c then .busy k else .idle k)`, is accepted. `gen` refused it with the
  same message.
- Python: `mypy --strict` accepts a record with a type parameter `α`, only used at a
  number type, and a field `Option α`.
- `gen --require-spec=all` told you to prove a spec that already had its proof
  but says nothing about the function. It now tells you to strengthen or replace it.
- A project that requires leanto no longer shows hundreds of linter warnings from
  leanto's own modules when it builds.
- Ruby: the `.rbs` signatures of `unchecked_…` functions are indented like the
  others.
- Python: errors say "an Action", not "a Action".

### Documentation

- The guide says that Ruby keeps the arrays it is given rather than copying them,
  so later changes to them aren't covered, and which crates the Rust code needs.

### Internal

- Ruby, Python and Java functions are written from the same tree that the proofs
  are about, instead of a second time from the program. Their text is the same.

## [0.11.0] - 2026-12-24

A type of your own can have fields of its own type, exported functions check
their arguments in TypeScript and Go too, and `gen` says which functions can
overflow the stack. Regenerate, and review the diff: generated code changes.

### Breaking

- **TypeScript and Go: an exported function refuses an argument that isn't of its
  type**, with a `TypeError` in TypeScript and a panic in Go, as Python, Ruby and
  Java did already. Code that passed such a value and got some answer now stops
  there: a `number` for a `bigint`, or `undefined` or a missing key for an
  `Option` (pass `null`). That a right argument gets through is proved; that
  wrong ones are refused is tested.
- **The check goes through the whole argument at every call.** For a cart of 1,000
  items that is about 30 microseconds in TypeScript and 10 in Go. For state that
  grows and is passed back in at each step it adds up: 16,000 inserts into one
  map took 22 ms in TypeScript before, and take 3 s. For values that came from
  the generated code, call the form without the check, which ends in `Core`
  (`addCore`, `AddCore`). Its lists are the runtime's linked lists.
- TypeScript and Go files export those `Core` forms: new names, if you export
  everything from a generated file.

### Added

- **Types with fields of their own type**, in all six languages: rules made of
  rules (`| and (a b : Rule)`), trees, paths. Functions on them are proved like
  the others, and `==` works. In Rust such a field is a `std::sync::Arc`. Still
  refused, by name: a type with a list or an option of itself, types made of each
  other, indexed ones, and lists or `==` for one that also has a type parameter.
- **`gen` says which functions aren't loops, and which argument to limit**, in the
  function's comment and as a note at the end. Such a recursion can overflow the
  stack, and in Go and Rust that ends the process. It says so too where a value of
  a type made of itself is checked (TypeScript, Go), converted, or freed (Rust).

### Fixed

- **A model that uses another could be refused** ("the file isn't what was
  proved") when the call was in a recursive function, or in one that isn't
  exported, or when the other model had both `f` and `fCore`; in Python, when the
  function it called was recursive.
- Go and Java: a loop that goes on with different parts of a value in different
  branches could be refused, such as one that matches patterns inside of patterns.
- Rust: a file was refused where a variable or a field had the name of an exported
  function with lists in its signature.
- An argument that calls a recursive function, and that an operation uses more
  than once, is computed once. `max (f a) (f b)` computed each of them twice, at
  every level of the recursion.
- When a file isn't what was proved, the message says what to try.

## [0.10.3] - 2026-12-24

Fixes in the checks around the proofs, and less work for `gen` on a model that
uses another. In generated files only a comment in Ruby changes.

### Changed

- **`gen` of a model that uses another no longer proves the other by itself.**
  What it uses of it is proved as part of its own files, as before, so that was
  time for nothing, and it was spent even when the result came from the cache.
  A change to the other model's generated files is still refused.

### Fixed

- **Ruby: the comment of an `unchecked_...` method said that it checks the
  argument types.** It checks nothing, and says so.
- The audit of axioms could miss a bad axiom that it had already reported, when
  asked about a second theorem. `gen` stops at the first, so nothing was
  accepted that shouldn't have been.
- Go and Rust: `gen` refuses some text in a generated file that it used to take
  without looking (in Go's enum constants; `_` as a value in Rust). It never
  wrote such text.

### Tests

- leanto's reader of Rust is compared with `syn`, the parser that Rust's macros
  use. The other five already were compared with a parser that isn't leanto's.

## [0.10.2] - 2026-12-24

The runtime that ships with generated code is proved from its own files in all
six languages, and `gen` refuses by name two things that it crashed on or
couldn't explain. In generated files only comments change: the contracts, and
the first lines of Go's `num.go` and Rust's `num.rs`.

### Changed

- **The runtimes of Python, Ruby, Java, Go and Rust are proved from the files
  that `gen` writes**, as TypeScript's was. Before, the proofs were about a copy
  in Lean, and a test compared its text with the runtime's. The guide's "What
  is trusted" says what the proofs still take for granted, such as what Go's
  `math/big` and Rust's `num-bigint` do. `gen` takes a few seconds more on a
  large model in Go and Rust.
- **The contract comments say so**: "proved, from the Lean definition to this
  code and the runtime functions that it calls".

### Fixed

- **The contract comment said that argument types are checked at the call in
  every language.** Generated TypeScript checks nothing, and Go's compiler lets
  an enum out of range and a nil interface through, so theirs say that now.
  Check what comes from outside before you pass it in. The comment also said
  that JSON decoders, which 0.10.0 removed, check types that hold a proof.
- **`gen` crashed on a type that holds a list of itself**, and on types that
  hold each other. It refuses them by name, as it did a type that is directly
  its own field.
- **An exported function that takes a proof was refused with a message that
  made no sense.** It names the parameter and says what to export instead.
- **The guide said that a recursion that goes too deep throws.** In Go and Rust
  it ends the process, and can't be caught.

## [0.10.1] - 2026-12-23

`gen --to ts` is about twice as fast on a large model, and `gen` and `init`
are clearer about what went wrong. Generated code is unchanged.

### Fixed

- **Proving TypeScript took a time for each exported function that grew with
  the size of the file.** A function's name in the file is found by its
  position now. On RaftKit, an example of 253 functions, with every proof
  checked and no cache on 8 cores, `gen` takes 37 s instead of 71 s, in the
  same 4.4 GB.
- **`gen --require-spec` said only that a function has no spec** when specs
  mention it in their hypotheses alone. It names those specs, and says how to
  state what the function gives.
- **With several languages, `gen` blamed the first one** for a function that
  can't be translated to any. It names the function, and a language only
  where that language is the reason.
- **`leanto init --lang ts` in a project without a `package.json`** wrote none,
  though its next steps named `npm run logic:gen`. It creates one with its
  scripts.

## [0.10.0] - 2026-12-23

The proof now reaches the generated text in all six languages: for each
exported function, Lean's kernel checks a theorem that the function in the
file, read by leanto and run in leanto's model of the language, gives Lean's
answer. `leanto verify` checks files that are already there. Regenerate every
generated tree: the bundled runtimes changed.

### Breaking

- **`leanto replay` and the generated JSON code are gone**: the
  `encode…`/`decode…` functions, `workflowStart`/`workflowNext`/
  `workflowTrace`, `gen --no-codecs`, and the schema's `codec` keys. leanto
  translates rules; reading and writing JSON is the host's. Read JSON with your
  language's own library and build the generated types from it; run a workflow
  by calling its `start` and `resume`. `Leanto.EncodeJson` and `DecodeJson`
  stay in Lean, for `leanto eval` and traces.
- **`leanto explore` is gone**, with `gen --explored`, its records,
  `leanto-explore` and `leanto-kit`. Write the model as a machine:
  `leanto check` searches it and checks again what it found.
- **`leanto review` and `@[leanto_vocab]` are gone.** `leanto summary` lists
  each spec with its comment, statement and proof status.
- **Regenerate everything.** The runtimes lost their JSON functions, and
  TypeScript's changed in other places too. Generated files say when Lean's
  kernel didn't check them (`LEANTO_KERNEL=skip`).
- Generated Rust asks for exactly `num-bigint` 0.5.1, the version that the
  tests run with.

### Added

- **Proofs down to the text of the file**, in TypeScript, Rust, Go, Python,
  Ruby and Java, with the files of other models that it calls. They replace
  0.9.1's check of the written text, which was itself trusted. If a file
  isn't what was proved, gen writes nothing and names the function.
  [The guide](docs/guide.md) lists what is still trusted: leanto's reader of
  each language and its model, the runtimes' code outside TypeScript, type
  declarations in TypeScript, Rust and Go, the argument checks, and the
  compilers.
- **`leanto verify <Module> <gen's options>`** proves a module again without
  the cache and compares the files on disk with what was proved, to the byte.
- **`leanto verify --independent`** has con-ron and nanoda, two checkers that
  come with Lean and share no code with its kernel, check the proofs too.
- **`gen --certificate <dir>`** keeps the proofs as a compiled Lean module,
  with the theorem of each function and the SHA-256 of each file.

### Changed

- **A gen that proves takes longer and more memory**, because it proves the
  text of the file too. For the Raft example's 253 functions, with nothing
  cached, on 8 cores: about 24 s before and 39 to 44 s now, but TypeScript
  89 s before and 71 s now. The most memory it takes at once is 3.3 to 4.9 GB
  (Rust 2.1 GB before, TypeScript 3.1 GB). A model that didn't change still
  comes from the cache.

### Fixed

- **Code that wasn't proved could pass for code that was.** A used model's
  file could have code hidden in a comment that gen passed over, and an
  edited cache entry was served. Used files are compared strictly now, and a
  cache entry has to equal what gen writes.
- **Ruby: a call of another model's function with more than one word in its
  name** (`scoreOf`) had no module, and failed when it ran.
- **Rust: a type of another model that only a function's body uses** was a
  bare name, which didn't compile.
- A set or a map beside a list in one signature was refused, and a function
  that returns a pair with a list in it was called twice.
- Python: pyright's strictest settings pass on every generated file of the
  tests. Go: files that import another model's are as gofmt writes them.

## [0.9.2] - 2026-12-22

Large models generate and prove much faster, and checking a machine's
liveness no longer runs out of memory. Generated code is unchanged: there is
nothing to regenerate.

### Fixed

- **Generating a large model took time that grew with the square of its
  size, or worse.** Names and types are now looked up in search trees, the
  axiom audit and the call graph are each done once, and functions that call
  each other are found in one pass. On a real model of 491 functions, writing
  TypeScript and Rust with every proof checked and no cache, the search trees
  and the audit alone took it from 131 s to 47 s.
- **Editing one model made `gen` prove the others again.** The gen cache is
  now keyed on what the model and its proofs import, not on every built
  module.
- **The check of the written text refused some correct functions** ("too long
  to compare"): it compared everything after an `if` once for each branch.
  Go code for a record of 14 optional numbers was refused. Writing Go for the
  model above took 27 s of the run; it now takes 0.2 s.
- **Checking liveness with strong fairness could use far too much memory.** A
  machine of 158,127 states was killed at a 24 GB limit; it now passes in
  14 s with a peak of 346 MB.

## [0.9.1] - 2026-12-21

`leanto gen` now reads back every function it writes, in all six
languages, and checks it against the proved code before writing it. This
release also fixes a TypeScript bug in 0.9.0 that could make generated code
mean something other than the proved function. Regenerate TypeScript
output.

### Fixed

- **TypeScript: a comparison in a call's arguments could be read as type
  arguments.** TypeScript reads `f(a < b, c > (d))` as a call of `a` with
  the types `b` and `c`, so a proved function could be written as a
  different program: `tsc` refuses it, but tools that only strip types run
  it. The printer now writes `!(c <= (d))` there, and the reader refuses
  such text. Generated TypeScript of the fixtures and examples is unchanged
  byte for byte; regenerate yours to be sure no function had this shape
  (`07acf205f`).

### Added

- **The written text is checked against the proved code.** `gen` reads
  each function's text back in Lean (TypeScript, Rust, Python, Ruby, Java,
  Go), runs it and the proved target tree on unknown arguments, and
  requires the results, and the host calls made before them, to agree on
  every path. If it can't show that they agree, it writes nothing for that
  model. This covers what the printer decides (patterns, names, merged or
  dropped branches, flipped tests), not only how it is spelled. All 2879
  functions of the fixtures and examples pass, in about 0.3 s together
  (`07acf205f`, `6fef49ece`, `1271862bb`, `429f12967`).
- What this check covers and leaves out is stated in the README, the guide
  and the homepage (`691e0ef93`, `2c47f734b`, `3ce2acaef`, `d1b69e7ff`).

### Known limits of the check

- It can refuse a correct function that it can't follow. The error says
  this is a leanto bug and prints the function: please report it.
- The check is itself trusted, not proved.
- It doesn't look at the code that checks and converts arguments, at type
  declarations, or at Java's number constants.
- Only TypeScript's reader has been compared with a real parser
  (TypeScript's own, on the generated samples and 3000 random functions);
  the readers of the other five languages have not.

### Changed

- A push that changes only the site deploys it at once with the last
  passing run's generated code; anything else still waits for the full
  suite (`a41f757dc`).

## [0.9.0] - 2026-12-21

A model checker. `leanto check` now also runs TLA+-style state machines
written and tagged in Lean, exhaustively over a bounded model, with
certificates re-checked; Paxos and Raft are checked that way, by symmetry
reduction, and proved symmetric on well-formed states. Regenerate every
generated tree and review the diff: codec names and the schema changed
(see breaking changes, and Moving from 0.8.1 below).

### Highlights

- **Machines under `leanto check`.** A `Leanto.Machine` tagged
  `@[leanto_machine]` is searched breadth-first over its bounded model
  (inputs from its own list only); the visited set and the no-stuck
  ranking are re-checked as certificates, failures print the shortest
  counterexample trace (exit 1), and both parts — machines, then the
  Spec↔Proof check — always run (`4b931210c`, `e7d8dd657`).
- **Liveness, fairness, and the bound.** `live` properties are checked on
  `fair` (weak) and `strong` (strong) fairness classes, with a liveness
  certificate (`liveCertified`, `live_of_certified`)
  (`ed5d9453b`, `c5c51f47b`). A lasso wholly in `atBound` states prints
  `INCONCLUSIVE (bound)` and exits 3, never a pass or a plain failure
  (`18f582069`); an inconclusive report survives a later real failure,
  which still exits 1 (`299c5a2f7`).
- **Symmetry reduction.** `canon` searches one representative per orbit;
  counterexamples are lifted to real runs and replayed (`24c1c6fc5`).
  `IsSymmetryOn Good canon` proves the reduction sound on well-formed
  states where unrestricted `IsSymmetry` is false for both Paxos and
  Raft (`4bf73d9b5`, `ee7607e94`, `614b2a7eb`). A machine may name that
  proof in `provedSymmetry`: `leanto check` validates it (exact type,
  standard axioms) and then skips the run-time audit (`5c1e91f02`).
- **The machines convention.** `leanto machines check` discovers
  `<Model>/Machine.lean` and `Machines/<Name>/Machine.lean`, runs the
  routine tier by default (`--tier extended` adds the extended tier),
  `--jobs N` at a time; `@[leanto_mutant]` machines pass only by failing
  with exactly the named property, and a liveness property whose trigger
  is never reached fails as vacuous unless `vacuousAllowed` says why in
  the Lean (`e23340ee6`). `leanto.toml [defaults]` may set `tier`/`jobs`.
- **Host callbacks and specialised helpers.** An exported function may
  take a function of one or two scalar arguments and only call it — any
  host function agreeing with the Lean one, called as often as Lean calls
  it, its result checked (`fbbfc6934`). Inside Lean, a helper called only
  with known functions (a definition, a lambda, a partial application) is
  specialised into first-order copies (`fce5fe64f`).
- **Speed.** Machine steps run as compiled code linked from the project's
  build (`LEANTO_INTERPRET=1` forces the interpreter), certificate
  re-checks are hash-based, and the search/re-checks/audit use all cores
  (`LEANTO_THREADS=1` is sequential) (`c431e6bfa`, `5fda1c473`). Paxos
  with 4 acceptors (59,051 reduced states) checks in about a minute, and
  Raft log replication with a heartbeat tick (74,698 states, 12,456
  reduced) in seconds (`5c1e91f02`).
- **Specifications in English.** `leanto review <Module>...` shows each
  spec as English derived mechanically from its elaborated Lean statement
  (text, `--format markdown` or `json`), beside its proof status from
  `leanto check` and a rendering status: complete, partial (what it could
  not read stays as Lean, in place) or unsupported. Grouping, what an
  `∃` may depend on, and Nat subtraction and division are spelled out.
  Optional `@[leanto_vocab]` labels are validated when elaborated. The
  English is not itself checked: the Lean statement is what was proved.
  Of the repository's 95 specs, 80 (84%) render completely, 14 (15%)
  partially and 1 (1%) not at all (`10afc9c7d`, `3054bc478`,
  `115359e36`, `ebfbfd270`).

### Breaking changes — act on these

- **Generated code and schema: codec names.** Names are decided once for
  gen and the schema. A type at several instantiations is now named from
  its type arguments separated by `Of` (`encodeTrailOfNat`,
  `encodeTrailOfListNat`), replacing the numbered names of 0.8.1
  (`encodeTrail2`); regenerate and update callers (`38e7e4980`,
  `f6f71a5c7`). A codec name an earlier type (or a root) already took is
  refused for that type — `leanto: no JSON functions for <type>: <name>
  already taken by <other>` — and the schema attaches nothing to it
  (`38e7e4980`).
- **Schema format.** A type at several instantiations carries a `codecs`
  list (one entry per instantiation: its Lean type and per-language
  `encode`/`decode` names, ordered by codec name) instead of a single
  `codec` object (`f6f71a5c7`). A generic type's own parameter is spelled
  `{"param": "<name>"}` in type position (`f6f71a5c7`). A function with a
  callback is left out of the schema and the JSON codecs, with a note
  (`512e35790`).
- **`@[leanto_machine]` requires `LawfulBEq`** on the state and input
  types (checked at the tag, named in the error; `deriving DecidableEq`
  gives one). A machine whose BEq is not lawful is refused instead of
  silently hiding states (`cc28406a1`).
- **Symmetry audit.** `canon` with an empty `symAudit` is refused:
  `symAudit` must list the whole group, identity included, and `canon`
  must map every touched state into its own orbit; a constant `canon`
  fails the audit (`cc28406a1`). `fair`/`strong`/`live` are refused with
  `canon` (`24c1c6fc5`).
- **`native_decide` exemption narrowed.** In a machine module, only a
  theorem discharging a machine certificate (or a lifting theorem built
  only from those) may rest on a validated `native_decide` axiom; an
  unrelated `native_decide` now fails `leanto check` (`3eb64bca0`,
  `ce0b25a72`, `8b07fe52a`).
- **What `leanto check` trusts.** Before a machine runs, both commands
  refuse it if code it reaches outside Init/Std/Lean/Leanto uses
  `implemented_by`, `extern`, a project `csimp` lemma or an opaque
  implementation (the proofs are about the kernel's definitions, the
  search runs the compiled ones); its `BEq`/`Hashable`/`LawfulBEq`
  instances must rest on standard axioms only. `@[leanto_mutant]` must
  name a different, tagged, non-mutant machine. A `vacuousAllowed` reason
  needs at least three words, and the verdict line shows it (`e6d6ccfa7`).
  The gate audits the instances the machine captured when it was tagged,
  so a `scoped` or local instance cannot stand in for the one checked;
  a machine compiled by an older leanto is refused until rebuilt
  (`51e517e48`).
- **Callbacks: accepted and refused.** Accepted: call-only callbacks of
  one or two arguments over numbers, characters, strings, booleans
  (`fbbfc6934`); helpers specialised per known function (`fce5fe64f`).
  Refused: storing, returning or partly applying a callback; a callback
  taking or returning a list, array, map, set or twin type; recursion
  that changes the function argument between calls (`fbbfc6934`,
  `fce5fe64f`, `08e2773c0`).
  A non-tail recursion over a list that calls the host is refused (the
  translation would call it in another order) (`416592329`), and so is
  a function in which the same host call (one callback, equal arguments)
  can run twice on one path, since Lean may call it once; bind the result
  with `let` (`74cf2ffbc`).
- **Public names that collide in one language's spelling are refused.**
  Two exported functions, codecs or types whose Lean names differ but
  whose spellings in a target language are the same (`decodeFoo` the
  codec and a root `decode_foo` in Python, `fooBar` and `foo_bar`,
  `BarBaz` and `Bar_Baz`) were generated with a `2` suffix on one of
  them in Python, Ruby, Go, Java and Rust, so a host could reach the
  wrong function; gen now refuses with both Lean names and their places
  (`8d7c26534`). Rename one of them.

### Added

- The Paxos machine (6226 states, 3 acceptors / 1 proposer) and the Raft
  election machine (1246 states) as `@[leanto_machine]`, with
  `native_decide` certificates (`6d975141f`, `da28e8265`, `7401b4c92`);
  Raft log replication and Raft/Paxos liveness under fairness
  (`57909caef`, `a6b0134cd`, `c5c51f47b`). The canonical Paxos and Raft
  machines are proved to behave like the explorers' (`f394c6caa`,
  `d661ac6ab`).
- `leanto check` selects machines by declaring module, always runs both
  parts, and notes (on stderr, exit unchanged) a named module holding
  neither a machine nor a spec (`ce0b25a72`, `e7d8dd657`, `3eb64bca0`).
- The compiled-code library for machine steps is keyed on `.olean` hashes
  and the toolchain, with a stale-object guard (`3eb64bca0`).
- The demo site lane (`bbbb4594c`) and machine lanes `machines`, `raft`,
  `paxos` (`985c8290f`).
- A machine failure prints a readable trace (each input and state, and
  where the invariant broke, the machine got stuck, or the run loops)
  after the unchanged JSON (`1faf429aa`).
- Each of `leanto check`, `models check`, `models update`, `machines
  check`, `gen` and the `bin/logic` commands ends with a line saying what
  it did not check; `docs/guide.md` has a table of what each builds and
  verifies. The CI workflow `init` writes runs `leanto machines check`
  (`0a2724c6d`).

### Changed

- leanto's sources are reorganised: the compiler's `Leanto/Small/` is
  now `Leanto/Core`, `Leanto/Frontend`, `Leanto/Verification`,
  `Leanto/Schema` and `Leanto/Backend/<Language>`, the CLI is in
  `Leanto/Cli`, and the model checker in `Leanto/Machine/` (`import
  Leanto.Machine` is unchanged). Generated code is unchanged apart from
  path comments in the shipped runtimes (`a59ebe040`, `2c1803857`).
- `init` prints four next steps, generation first, with a runnable
  example per language; a successful gen prints only its summary
  (`LEANTO_VERBOSE=1` shows each phase and file) (`4dbcfc7d7`,
  `1384ed79a`). Model libraries in the lakefile use `globs`, so a
  `<Model>/Machine.lean` needs no lakefile edit; `init` adds a `Machines`
  library for `Machines/<Name>/Machine.lean` (`1cd7125f3`, `3921927f1`).

### Fixed

- Lasso inputs are checked before a liveness counterexample is reported
  (`cc28406a1`); a `canon` outside its orbit no longer passes a failing
  machine (`cc28406a1`).
- `settleDistances` is no longer cubic (`aae670e5a`); hash-based
  certificate re-checks are proved equal to the list ones (`6d975141f`).
- The symmetry audit compared inputs by their JSON encoding, so two
  distinct inputs with one encoding could let a failing machine pass; it
  now uses the input type's `==` (`51e517e48`).
- A gen-cache hit prints the warnings the fresh gen printed (`40da8dd4c`).
- Parallel `lake exe` processes raced on a stale `lake-manifest.json`
  (`error: missing key: 'version'`): the site and the apps now run the
  built leanto (`ec102d72b`, `ea3fd1184`).
- The weekly fuzz job runs again, and all six languages agree with Lean
  (`f40761941`, `ec102d72b`).
- `bin/test` waits for another run in the same checkout, and stopping
  `bin/dev` stops its container (`102fdf31b`). `leanto --help` exits 0
  (`294430d68`).
- The gen cache now keys `--proofs` modules built in another Lake
  package (a path or git dependency): a changed proof there was served
  as "proved before" (`1e5a4a1b4`).
- A machine's `provedSymmetry` proof module is found from the module
  graph; a stale build output of a moved module refuses the machine
  instead of crashing the check (`49142d474`).
- A `let` of a host call whose result is unused no longer calls the
  host: Lean drops the call too (`416592329`).
- `leanto check`, `machines check`, `gen`, `eval`, `explore`, `models`
  and `replay` checked the last build, not the source: a machine edited
  without `lake build` was reported OK against its old transition. They
  now run Lake's build of the modules they read first (about 0.1 s when
  nothing changed), a source that does not compile fails with Lean's
  messages, and a module no library builds is refused unless its build
  is current (`2f053a1af`, `77bc870aa`, `490c43569`).
- Building leanto prints none of its own warnings (`e57f80e87`).

### Coverage

Measured over the example and app modules the lanes generate
(`tests/release/coverage.sh`): 188 exported functions — proved 188 of
188 (100%) in each of TypeScript, Ruby, Python, Go, Java and Rust; with
a spec at `--require-spec=any` 24 of 188 (12.8%), at `one` 31 of 188
(16.5%) and at `all` 31 of 188 (16.5%) (constant exports are exempt at
`one` and `all`, so `any` counts fewer).

### Moving from 0.8.1

The Lean toolchain is unchanged (v4.36.0). In order:

1. Point the leanto `rev` in your `lakefile.toml` at `v0.9.0`, then
   `lake update` and `lake build`.
2. Regenerate every generated tree and review the diff. Expect path
   comments in the runtimes, new callback result checks in the runtimes,
   and new names for generated private helpers of local lambdas; exported
   operations and types keep their names.
3. If a generic type is used at two or more instantiations in one module,
   its codecs are renamed: `encodeWrap`/`encodeWrap2` become
   `encodeWrapOfNat`/`encodeWrapOfString` (decode likewise, and Go's and
   Python's spellings of them). Update callers. Other codec names are
   unchanged.
4. Check your schemas with `leanto schema diff <old> <new>`: schemas of
   non-generic APIs are unchanged; a generic type at several
   instantiations now has a `codecs` list (0.8.1 refused to emit those).
5. If `leanto gen` or `leanto check` now refuses something, the message
   says why: gen refuses names that clash in one language and the
   callback shapes listed above; check refuses a `@[leanto_machine]`
   without `LawfulBEq`, a symmetry reduction without a full `symAudit`,
   and a `native_decide` outside a machine certificate. Fix the Lean and
   run it again.
6. To check machines, rerun `init` (it turns the model library's
   `roots` line into `globs`), or add the line `leanto machines check`
   names. Commands now build what they read, so a separate `lake build`
   before `leanto check` is no longer needed.
7. `leanto explore` is unchanged; `@[leanto_machine]` and `leanto
   machines check` are new and optional.

## [0.8.1] - 2026-12-19

A patch of 0.8.0. Generated code changes only where it was wrong or missing:
regenerate and review the diff.

### Added

- **A host that requires leanto at a tag downloads a prebuilt build** instead
  of compiling leanto: each release now publishes Lake's build archive
  (`leanto-<platform>.tar.gz`, from `lake pack`) beside the tarballs, and
  `lakefile.toml` sets `preferReleaseBuild`. Lake builds from source when
  there is no archive for the platform or tag, or no network.
  `tests/release/fetch-archive.sh` checks a fresh host fetches it.
- Proposed specs, with their proofs, in `proposals/`: Money arithmetic
  (rounding, conversion, split, ledger), Validators (the `parseInt64`
  grammar, narrow parsers, byte wrap, frames), Raft's step, Paxos's step and
  Cart. They are not in `Specs/` until a person adopts them.
- `test.yml` checks that every workflow `run:` step parses as bash.

### Changed

- The README's Cart excerpts are copied from 0.8.0's output, and the guide's
  "What is trusted" says what is outside the proofs now that the boundary
  wrappers call proved host twins.

### Fixed

- A host type of `Option (Option α)` (or an option of a `Map`) at a boundary
  with a list keeps `some none` apart from `none`. TypeScript's host type was
  `T[] | null | null`, which lost it, and the generated TypeScript did not
  compile; it is now `rt.Boxed<…>`. The Ruby signature had the same collapse
  and now says `Rt::Some[…]?`. The other four languages were already right.
- A generic type used at two instantiations in the public signatures (for
  example `Trail Nat` and `Trail (List Nat)`) got a JSON codec for the first
  only. Later ones now get the next free name (`encodeTrail2`, `decodeTrail2`,
  ...); a codec is still refused, with the taken name in the message, when
  every name is taken.
- `slow.yml`'s release rehearsal ran its version check as part of the wrong
  step and failed before running anything; it is its own step again.

## [0.8.0] - 2026-12-19

Every generated function is proved from the Lean to the code, in all six
languages. What cannot be translated faithfully is refused with a place
and a reason, and nothing is written for that module. There is no
tested-only output. Regenerate every generated tree and review the diff.

### Added

- **Models.** A model is a folder of the Lean project (`Api.lean` holds
  the `@[leanto]` public API; a flat module is one model). `gen` exports
  only the target model's own public operations, refuses calls to another
  model's non-public declarations and private types in public signatures,
  and imports another model's generated file instead of copying its code
  when the models are generated together into one `--out`.
- **The convention.** `leanto.toml` fixes a project's layout (one output
  folder per language, per-model targets). `leanto models` lists models,
  dependencies and spec levels; `leanto models check|update [Model...]`
  builds, checks proofs, generates and requires the committed
  `schema.json` and code to match; `leanto model new <Name>` scaffolds a
  model. Under the convention `--require-spec` defaults to `all` (every
  exported function has all its specs proved; a constant export is
  exempt); lowering it needs a `reason` in `leanto.toml`. Plain `gen`
  keeps its old default: no spec is required unless `--require-spec` is
  given.
- **`--emit-schema`, `schema diff`, `leanto api`.** `gen --emit-schema
  <file>` writes the public interface as JSON (host types, generated
  names per language, passing convention, model dependencies, and each
  operation's proved specs). `leanto schema diff <old> <new>` exits 1 on
  incompatible changes (removed operations/types/fields, changed types
  or names, weakened guarantees). `leanto api <schema.json>` prints the
  operations and their guarantees as plain text.
- **Coverage over the examples and apps the lanes generate** (188
  exported functions; `tests/release/coverage.sh` recounts them from
  gen's output): proved 188 of 188 (100%) in each of TypeScript, Ruby,
  Python, Go, Java and Rust; with a spec at `--require-spec=any` 27 of
  188 (14.4%), at `one` 31 of 188 (16.5%) and at `all` 31 of 188 (16.5%).

### Moving from 0.7.3

- **Run the 0.8 `init.sh` in the project.** An old-layout project
  (`logic/Logic.lean` with `Specs`/`Proofs` libraries) keeps that layout
  and its Lean sources, specs and proofs byte for byte; no starter files
  are written into it. The rerun adds the `Proposals` library,
  `logic/bootstrap.sh` and the leanto skill, and rewrites the generation
  scripts it wrote to the bootstrap forms. A host pinned to `v0.7.3` by
  tag is upgraded automatically; a host pinned by commit or path is
  kept, and init prints the exact `--ref v0.8.0` / `--leanto-path`
  command. Spec/proof libraries under other names are detected from the
  lakefile, or named with `--specs`/`--proofs`. Adopting the model
  convention is separate and optional: restructure into model folders
  with `Api.lean` beside `Spec.lean`/`Proof.lean`/`schema.json` and add
  a `leanto.toml`; plain `gen` keeps working without it.
- **Regenerate into a fresh output directory and commit the new tree.**
  The runtime ships inside the generated tree (`rt.ts`, `rt.py`, `rt.rb`,
  `rt/*.go`, `leanto/Rt.java`, `src/rt.rs`): remove the old runtime
  package dependencies, there are none to install. `gen` updates and
  removes only files it wrote, and refuses to overwrite a file it did
  not write.
- **Boundary types.** A Lean `List`/`Array` parameter, return or record
  field is, at the boundary: an array in TypeScript, a tuple in Python,
  an array in Ruby, a slice in Go, a `List` in Java and a `Vec` in Rust
  (a read-only Rust parameter may pass as a slice or reference, as the
  schema's `pass` says). A record containing lists is mirrored under its
  usual name; the core record (`<Name>Core`), core list and core
  function behind the boundary are internal — do not call them.
  `Map`/`Set` values keep their runtime types, and lists inside map keys
  or values are not converted.
- **Boundary wrappers are proved.** For each exported function whose
  signature holds lists, gen adds a Lean twin over arrays and proves it
  with the rest; the wrapper calls it. Each of your types that holds a
  list (in a field, or through another type) gets a twin type with
  arrays, and the conversions both ways, also in Lean and proved; the
  twin prints under the type's name, the core type as `<Name>Core`.
  Outside the proof stay `Rt.Array.copyOf` (Java: one copy of a top-level
  `List` argument, none for an `Rt.Array`) and `rt::Array::from` /
  `rt::into_vec` (Rust: a top-level `Vec` moves in and out without a
  copy). What changes for callers:
  - Java: a list field of a record, and a list inside another type (an
    `Option`, a pair), is an `Rt.Array` (a `java.util.List`: build one
    with `Rt.Array.of` or `Rt.Array.copyOf`); a returned list is an
    immutable `Rt.Array` where it was an `ArrayList`.
  - Rust: such a field or nested list is an `rt::Array` (`.into()` from a
    `Vec`).
  - Python: a list field must be a `tuple`, as for arguments.
  - A function whose twin can't be made (a recursive or indexed type
    holding lists) is refused when it uses a type that has one; else it
    keeps the printed conversion, outside the proof.
- **Refused now, accepted or only warned about in 0.7.3** (gen names the
  place and the fix): `Float` in an exported signature (use `Nat`/`Int`);
  `Std.HashMap`/`HashSet` and friends (use `Leanto.Map`/`Leanto.Set`);
  function-typed parameters, stored, returned or partially applied
  functions (defunctionalise with an inductive of cases, or keep the
  callback in host code); non-tail recursion over a `List`/`Array`
  (rewrite as a fold or a tail-recursive accumulator). The cost lint and
  its warning are gone with the other removed options below: nothing is
  emitted on a warning any more.
- **Removed.** Commands `dump-ir` (use `--emit-schema`),
  `validate`, `contract`, `vectors`, `batch` and `list --subset`; the
  per-language `leanto-ts`/`-rb`/`-py`/`-go`/`-java`/`-rs`, `leanto-init`
  and `leanto-small` executables (one `leanto` binary; `leanto init`
  replaces `leanto-init`); `gen` options `--validate`, `--require-proved`,
  `--runtime`, `--ts-runtime`, `--json`, `--borrow-params` and
  `--cost-lint`. Type names clashing with a language's built-ins gain a
  trailing underscore in every language (`Date_`); update host code that
  names them.

### Known limits

The proofs trust Lean's kernel, the printers to emit the code that was
modeled, and each runtime and language to behave as modeled; the
project's tests run the generated code against Lean's answers in all six
languages to check that. The boundary wrappers call proved host twins
(see "Boundary wrappers are proved" above); outside the proofs stay
Java's copy of a `List` argument into an `Rt.Array` and Rust's move of a
`Vec` into an `rt::Array` and back, and the printed conversion a function
keeps when its twin can't be made (a recursive type holding lists).
`Map`/`Set` values are not converted.

## [0.7.3] - 2026-12-12

### Added

- `bin/patch-release <version> <commit>...` runs a patch release unattended:
  it cuts `release-<version>` from the latest `v*` tag, cherry-picks the
  commits, bumps the version, writes the changelog, runs `bin/test --update`
  and `bin/test --stamp`, pushes the release branch, tags the stamped commit,
  watches the release workflow, asks JitPack to build the tag, runs
  `bin/verify-release --strict`, and merges the branch into `main` (locally).
  `--dry-run` does everything that is local and pushes nothing; `--from <step>`
  resumes after a failed step (docs/releasing.md, "Patch releases").

### Changed

- `bin/test --stamp` no longer refuses an untracked file at the top of the
  repository that no lane can read (a personal notes file, a tool's cache
  directory). An untracked file inside a tracked directory, and a modified
  tracked file, still stop the stamp (`bin/stamp clean`, CONTRIBUTING.md, "The
  verification stamp").
- Release: nothing is published before every check has passed. The release
  workflow now assembles the release's files and their SHA256SUMS, checks them
  (the crates.io upload body with `bin/crates-upload --dry-run`,
  `npm publish --dry-run` of the tarball, `mvn -f runtime/java/pom.xml package`
  on JDK 21 with Maven 3.6.3 or newer, as JitPack builds it, and the PyPI and
  RubyGems checks) and only then creates the GitHub release. The npm, PyPI,
  RubyGems and crates.io publishing jobs are unchanged (`tests/workflows/check_release_gates.py`).

### Fixed

- `bin/test`: the java lane failed now and then with `find: .../gen/javatv: No
  such file or directory`, in the full parallel run, after its own check had
  seen the tree. The lane now generates `Fixtures.JavaTypeVars` itself, into its
  own scratch directory, and reads nothing another lane or the build lane wrote
  for it.
- `bin/test`: a lane could find a vector missing while the vectors were being
  regenerated (the rs lane reads `tests/vectors/semver.json`, and after a
  version bump every vector was deleted before the run rewrote it). The vectors
  are now rewritten in place, one file at a time, and a stale vector is removed
  only once the new ones are there (`tests/genrun/run.sh`, "vectorfresh").
- `bin/test` on macOS ran the build lane a second time beside the other
  lanes (macOS's sed has no `\b`, so `build` stayed in the parallel list),
  regenerating the trees the rs and java lanes were reading: their
  occasional "No such file or directory" failures. It now runs once.

## [0.7.2] - 2026-12-12

### Fixed

- Rust: a field of a parameter read beside the parameter's last use in one
  operator or comparison (`i.others - leavingOf i`, `i.others < leavingOf i`)
  generated `&i.others - leaving_of(i)`, which Rust refuses (E0505: `i` is
  moved while the borrow is still an argument of the same call). The last
  use is cloned there now, as before 0.7. From 0.7.0
  (Fixtures/BorrowMove.lean, replayed in every language).

## [0.7.1] - 2026-12-12

### Fixed

- crates.io: the `leanto-runtime` crate named the category
  `development-tools::code-generators`, which crates.io does not have, so
  0.7.0's upload was refused (HTTP 400) after the GitHub release and npm
  publish; 0.7.0 is not on crates.io. The category is now
  `development-tools`, and `bin/crates-upload --dry-run` (run before any
  token is minted) checks categories against crates.io's list
  (tests/packaging/crates.sh).
- Java: JitPack could not build 0.7.0's runtime: its Maven is older than
  the 3.6.3 the pinned `maven-compiler-plugin` needs (the pom was unchanged
  since 0.6.0, which built). `jitpack.yml` now installs Maven 3.9.9 first;
  JitPack built a commit with it before this release was tagged.

## [0.7.0] - 2026-12-12

### Breaking changes since 0.6

Regenerate your code and review the diff (see Versioning); these change
what host code sees:

- Rust: the runtime crate is renamed from `leanto-rt` (lib `leanto_rt`) to
  `leanto-runtime` (lib `leanto_runtime`), matching the npm, PyPI and gem
  names. The generated `Cargo.toml` still installs it as a Cargo git
  dependency at the release tag; the same crate is also on crates.io from
  this release (pin it exactly: `leanto-runtime = "=0.7.0"`). Regenerate, or rename the dependency by hand:
  `leanto-rt = { git = "https://github.com/jordw/leanto", tag = "v<version>", default-features = false }`
  becomes `leanto-runtime = { git = "https://github.com/jordw/leanto", tag = "v<version>", default-features = false }`
  (keeping `features = ["bigint"]` if present). Generated code now says
  `pub use leanto_runtime as rt;`, so host code using `<crate>::rt` is
  unchanged; code that named `leanto_rt::…` directly should use
  `leanto_runtime::…` or the `rt` alias. `--runtime file` is unaffected.

### Added

- `leanto gen --json api` (TypeScript, Python, Ruby, Go, Java, Rust) writes API
  JSON codecs beside the canonical ones: `<T>ApiCodec` (named per language):
  `UInt8`/`UInt16`/`UInt32`, `Nat53` and `Int53` are JSON numbers, and a
  `Std.HashMap String v` is an object keyed by its strings. The decoder accepts
  any number whose exact value is an integer in range (`4`, `4.0`, `4e0`), and
  takes the last value of a repeated key. Canonical output is unchanged without
  the flag. The Lean side has `EncodeApiJson` and `DecodeApiJson`
  (proposals/api-json.md, docs/typescript.md "API JSON").
- Contracted exports, M3: a spec whose statement takes an assumption kit's
  `Faults` (a structure `K.Faults` with a `K.Faults.spec`) as a hypothesis is
  `proved under assumptions`, never `proved`; `leanto contract` and the doc
  block name the kit and the faults `Faults.spec` excludes, read from its
  definition. A hypothesis that looks like an environment assumption but
  resolves to no kit reads `proved under assumptions (unresolved: ...)`;
  ordinary preconditions do not count (Fixtures/ContractKits.lean,
  tests/contract/kits.sh, docs/guide.md "Contracts").
- New example, agent consent (`Examples/Consent.lean`, `apps/consent/`):
  a generic pure decision core for whether an AI agent may act, with
  provenance-typed evidence (a model claim never counts as consent),
  a tiered policy, proposed specs proved in `Proofs/Consent.lean`, a
  `Leanto.Step` workflow with replayable traces (execution binds to the
  full consented action by equality, not by its non-cryptographic
  digest), a TypeScript agent-tool
  wrapper, and `leanto vectors` on the pure decision functions. Design:
  `proposals/consent-example.md`.
- `leanto contract <Module> --proofs <Module|Dir>...` prints each public
  function's contract as JSON, or Markdown with `--md`: the checks its entry
  point runs, the specs that mention it (directly or through a helper
  definition of the spec modules) with where they mention it (`result`, or
  `assumes` for a hypothesis only) and their status (`proved`, `proved under
  assumptions` for a spec that takes an assumption kit's `Faults` as a
  hypothesis, `explored within bounds` for a matching `leanto explore
  --record`, `tested only`, or `none`), and the translation line.
  `leanto gen ... --proofs` prints the same block in each public function's
  doc comment in all six languages, from one renderer; without `--proofs`
  generated code is byte-identical. A listed spec whose proof is missing, uses
  `sorry` or a non-standard axiom fails with its location. `--require-spec`
  (`=any`) fails when a function has no proved (or any) spec; `--check`
  (`gen`, `contract`, `explore`) fails on a stale block, JSON or record
  (Fixtures/Contract.lean, tests/contract/, proposals/rpc-interface.md).
- `leanto explore <Module> <model> --record <file>` writes the model's
  bounds, each property's verdict and states, leanto's version and a hash of
  the source files it was built from; `leanto contract --records <file|dir>...`
  and `gen --proofs --records` list a held property as `explored within
  bounds` on the functions the model mentions, only from a record whose hash
  matches the current source (a stale one is reported and ignored, and fails
  `--check`; `leanto explore --check <file|dir>...` checks records alone).
- `leanto gen` warns about Lean source that is itself accidentally
  superlinear (append-at-end in a loop, list indexing by a varying
  index, rescanning a list every iteration, an array update copied per
  iteration, exponential recursion), located at the declaration and
  naming the cheaper alternative; `--cost-lint=error` makes the hits
  errors (nothing written), `--cost-lint=off` disables the lint, and
  `@[leanto_cost_lint "<reason>"]` opts a justified case out with a
  required reason (docs/costs.md, "Cost lint"; Fixtures/CostLint.lean).
- Rust: the runtime is packaged for crates.io as `leanto-runtime` (the
  `.crate` attached to each release, and the crate's manifest now carries
  the metadata crates.io requires): `leanto-runtime = "X.Y.Z"` once it is
  published there. Until then, and as what generated `Cargo.toml` writes,
  the git tag form installs it (docs/guide.md). The release publishes it by
  crates.io Trusted Publishing once a maintainer enables it
  (docs/releasing.md, step 6). No generated code changes.
- A hard corpus (`corpus/hard/`, `bin/corpus --set hard`): 18 programs, 221
  entry points, in business-logic shapes (billing, invoices, ledgers,
  reservations, state machines, RBAC and ABAC, calendars, shifts, CSV, config,
  expression parsing, workflows, tariffs, currency, allocation). Each entry's
  expected values come from Lean, and each program's six-language output is
  checked. Design: proposals/hard-corpus.md; results: corpus/hard/REPORT.md.
- A Core IR evaluator, `Leanto.IR.Eval` (`Leanto/IR/Value.lean`,
  `Leanto/IR/Eval.lean`, `Leanto/IR/EvalPrim.lean`): the IR's expressions and
  statements, with each primitive's meaning taken from the Lean function it
  stands for (`Leanto/Lower/Prims.lean`), and refusals by name for what it
  cannot evaluate faithfully. The lane `ir` runs the replayed cases through it
  and compares with Lean's results (proposals/ir-eval.md).
- `leanto vectors <Module> [--seed N] [--count N] [--out DIR] [--ts DIR] [--fn NAME]
  [--skip-refused [--allow-partial]] [--check]`: conformance vectors for a host's
  own exported functions. Lean draws arguments from the seed, computes the results,
  and writes them as JSON lines (the first line a header with the format and draw
  versions) in the generated codecs' format; with `--ts DIR` it also writes a
  `node:test` file that replays them against the TypeScript `leanto gen` wrote.
  Covers `Char`, `Int8`..`Int64`, `Float` (its special values drawn on purpose),
  unions, and structures' proof fields (drawn by rejection). `--check` regenerates
  in memory and fails if the committed files differ. Functions it cannot draw from
  (generics, recursive types, refined fields, maps, ...) are refused with a reason
  and nothing is written; `--skip-refused` writes the rest and exits 1 unless
  `--allow-partial` (docs/guide.md, "Conformance vectors"; proposals/vectors.md).
- `bin/test` checks that every primitive the lowering can emit has a symbol in
  each language's runtime (or is printed inline), and fails with the op and the
  language when one is missing: a primitive missing from a runtime used to fail
  only when the generated line ran, or at host compile time (`tests/prims/check.py`,
  lane build). The check reads the op set from the typed `Prim` (Leanto/IR/Prim.lean),
  so it finds the two `_owned` ops that the old string scan missed.
- Python: the runtime is a PyPI package, `leanto-runtime` (an sdist and a
  wheel, attached to each release): `pip install "leanto-runtime==X.Y.Z"`
  once it is published, and the git tag until then (docs/python.md). The
  release publishes it by PyPI Trusted Publishing once a maintainer sets that
  up (docs/releasing.md, step 6).
- apps/refund: the Java, Go and Rust generated code is checked in the refund
  lane (`apps/refund/run.sh`, which `tests/lanes/apps.sh` runs): each feeds
  Lean's responses to the workflow and must write each trace byte for byte as
  Lean's text (`apps/refund/check/java`, `check/go`, `check/rs`).
- Ruby: the runtime is a RubyGems gem, `leanto-runtime` (attached to each
  release as `leanto-runtime-<version>.gem`): `gem "leanto-runtime",
  "~> X.Y.Z"` once it is published, and the git tag form until then
  (docs/ruby.md). The release publishes it by RubyGems Trusted Publishing
  once a maintainer sets that up (docs/releasing.md, step 6).
- Go: a workflow (a `@[leanto]` `Leanto.Workflow` with codable types, as
  TypeScript records them) gets a generated trace recorder,
  `WorkflowRecorder()`, over `rt.WorkflowRecorder`: its `Start` and `Resume`
  record the trace `leanto replay` reads, and `Text()` is the trace so far,
  byte for byte as Lean writes it (proposals/recorders.md,
  apps/refund/check/go/conformance_test.go).
- Java: a workflow (a `@[leanto]` `Leanto.Workflow` with codable types, as
  TypeScript records them) gets a generated trace recorder,
  `workflowRecorder()`, over `leanto.rt.WorkflowRecorder`: its `start` and
  `resume` record the trace `leanto replay` reads, and `text()` is the trace
  so far, byte for byte as Lean writes it (proposals/recorders.md,
  apps/refund/check/java/Conformance.java).
- Python: a workflow (a `@[leanto]` `Leanto.Workflow` with codable types,
  as TypeScript records them) gets a generated trace recorder,
  `workflow_recorder()`, over `rt.WorkflowRecorder`: its `start` and
  `resume` record the trace `leanto replay` reads, and `text()` is the trace
  so far, byte for byte as Lean writes it (proposals/recorders.md,
  apps/refund/check/test_conformance.py).
- Ruby: a workflow (a `@[leanto]` `Leanto.Workflow` with codable types, as
  TypeScript records them) gets a generated trace recorder,
  `workflow_recorder`, a module function returning a
  `Leanto::Rt::WorkflowRecorder`: its `start` and `resume` record the trace
  `leanto replay` reads, and `text` is the trace so far, byte for byte as
  Lean writes it (proposals/recorders.md, apps/refund/check/conformance_test.rb).
- Rust: a workflow (a `@[leanto]` `Leanto.Workflow` with codable types, as
  TypeScript records them) gets a generated trace recorder,
  `workflow_recorder()`, over `rt::WorkflowRecorder`: its `start` and
  `resume` record the trace `leanto replay` reads, and `text()` is the trace
  so far, byte for byte as Lean writes it (proposals/recorders.md,
  apps/refund/check/rs/tests/conformance.rs).

### Changed

- `docs/findings.md` now holds only the current entries (back to
  2026-12-06); older entries moved verbatim to
  `docs/archive/findings-2026-11-27_2026-12-06.md`. References to moved
  entries point at the archive, and the archive is outside the
  verification-stamp hash like the other prose no lane reads.
- Errors: `for` over a `Std.HashMap` or `Std.HashSet`, and the `toList`,
  `keys` and fold refusals on a hash map or set whose order leanto does not
  reproduce, now name the fix: `Std.TreeMap` or `Std.TreeSet`, which iterate
  in key order in every language (for keys `Nat`, `Int`, `String`, `Char`,
  `Bool` or `UIntN`; other keys keep a list next to the map). The message
  still gives the location and reason (Fixtures/RefusalHints.lean).
- The IR's runtime primitives are a typed `Leanto.IR.Prim` rather than
  strings. Lean's exhaustiveness check reports a `Prim` match with no arm
  for a constructor and no catch-all, but it does not report a backend that
  forgets a primitive: five of the six backends end their primitive printer
  in a catch-all that derives a runtime call from the primitive's name, so
  an unmapped primitive becomes a call to a runtime symbol that may not
  exist (Rust is the exception: its catch-all is a `compile_error!`, felt at
  host compile time). That a primitive has a printer arm or a runtime symbol
  in every language is enforced instead by `tests/prims/check.py`, which
  reads the primitives the lowering can emit and each backend's runtime.
  Generated code is byte-identical (`bin/gen-diff main`).
- `leanto vectors`: `Nat`, `Int` and `UIntN` draws now include their bounds
  on purpose (0, 1, `2^32±1`, `2^53±1`, `2^63`, `2^64-1`, `2^64`, negatives
  for `Int`), like `IntN` already did. This bumps the draws version
  (`dist` 1 → 2): regenerate committed vector files and their TypeScript
  replay tests.

### Fixed

- API JSON (`--json api`): the six languages now agree with Lean on the
  edge inputs the audit found. TypeScript writes string-keyed maps with
  integer-like keys (`"9"`, `"10"`, …) in Lean's code point order, not
  JavaScript's numeric-first object order. A positive exponent over
  100000 is refused everywhere with Lean's `offset N: exponent too
  large`; a lone UTF-16 surrogate in a string or map key (escaped or
  raw) reads as U+FFFD in TypeScript, Java, Python and Ruby as in Lean,
  Go and Rust; Rust reports the first bad map entry in Lean's key
  order; TypeScript no longer calls a number an object; Python accepts
  integers of more than 4300 digits as out-of-range numbers. All cases
  are in `tests/vectors/ApiCodecs.lean`, replayed in every language.
- API JSON: `--json api` with `--runtime package` is now refused by
  TypeScript, Ruby and Python too (as Go, Java and Rust already did):
  the installed runtimes have no API helpers.
- Rust: an API codec function name that collided with another type's
  canonical codec name (a type named `T_api` beside `T`) is renamed
  deterministically (`_json` suffix) instead of being emitted twice.
- API JSON (`--json api`): a number named in an error is now written as
  Lean writes it on every API path in all six languages, not only in the
  string-keyed object codec. A number inside an API structure no longer
  reads `expected …, got an object` in TypeScript; big integers keep
  their digits (`12345678901234567890123`, not `1.2345678901234568e+22`
  in Python or `12345678901234568000000` in TypeScript); `0e-11` is
  `0.e-1`, as Lean writes it, not `0` in Ruby; a 5000-digit exponent
  prints exactly in Rust (which printed its cap) and is a located
  `DecodeError` in Python (which raised a raw `ValueError`). Cases are
  in `tests/vectors/ApiCodecs.lean`, replayed in every language. The
  canonical runtimes are unchanged (`bin/gen-diff main` shows only the
  API trees).
- API JSON (`--json api`): an error that names a number now writes it as
  Lean writes it in all six languages (`{"m":1e-400}` is
  `got the number 0.0000000001e-390`, not `0` or a full decimal expansion;
  `-0.5` keeps its sign in Ruby, which dropped it; `1.5e300` is the
  expanded integer, not `1.5e+300`). Java no longer rejects
  `0e-3000000000` (accepted as `0`, as in Lean), and Ruby's API parser
  passes `allow_duplicate_key: true` so a repeated key keeps its last
  value on json 2.13+ instead of warning (3.0 refuses it). The TypeScript
  canonical runtime is again exactly its pre-API-JSON text. Cases are in
  `tests/vectors/ApiCodecs.lean`, replayed in every language.
- `leanto vectors`/`leanto eval` timeout and death reports no longer claim a
  signal death for any exit code above 128: Lean's `wait` returns a bare
  code, so an honest `exit 137` and a `SIGKILL` death are
  indistinguishable; such codes are now reported as plain exits.
- `bin/verify-release`: the PyPI install now installs the files that were
  checked against the release's SHA256SUMS, instead of hashing them and
  then letting pip fetch the same names again unchecked.
- `bin/corpus --set hard`: refused modules are now built and must be
  refused with their recorded reasons (`refusedReasons` in
  `corpus/hard/programs.json`), so a module that starts translating, or is
  refused for a different reason, fails the corpus run.
- Checking tools no longer pass on unrun work: the `ir` lane fails on any
  refused or not-read case and on any primitive the fixture IR uses but the
  evaluator does not evaluate (the 18 deep/rec cases now run under
  `bin/test --full`, as in the nightly suite); `list_contains`/`list_elem` in
  the IR evaluator refuse elements with no key instead of answering `false`;
  `corpus/eval.mjs` counts errored and no-Lean-results tasks as bad; and the
  primitive check reads `Prim`'s names from Lean itself (two constructors on
  one line, or one taking arguments, are no longer missed) and counts an op
  as printed only by a general printer arm, not a literal-only one.
- Consent example (`apps/consent`, proposed specs in `proposals/`): a
  vector now pins execution to full `ActionDesc` equality — an action
  changed 1000 -> 999 with its digest field kept is refused and only
  the consented action runs. The proposed `signedLinkNeedsVerdict`
  spec is strengthened and proved: a non-low execute follows only a
  `linkVerdict true` answering this request's own `verifyLink` (same
  id and digest), not any `linkVerdict true` in the run; a proved spec
  adds that `actionDone true` while executing finishes `executedDone`.
  Expiry while verifying/executing is decided and documented (a tick
  there re-issues the wait; the host driver owns answering or
  abandoning the run).
- Contracts: a spec that bounds an assumption kit by more than its
  `Faults.spec` (`Faults.none`, a constructor or `{ spec with … }`, a field
  condition) was listed with `Faults.spec`'s exclusions; it now reads
  `proved under assumptions (unresolved: kit K beyond its Faults.spec (…))`.
  A function written only in a hypothesis through a spec-module helper
  (`Implies (f x = y) Q`) or a negation (`¬ (f x = y ∧ …)`) was listed as
  constrained; it is now `assumes`, like `f x = y → Q`. `leanto explore
  --record` refuses when the built model is older than its source (it
  would record the old model as current), and `--record` followed by a
  flag no longer takes the flag as the file (Fixtures/Contract.lean,
  Fixtures/ContractKits.lean, tests/contract/records.sh, docs/guide.md
  "Contracts").
- `bin/corpus --set hard` runs again: it builds the hard corpus's
  non-refused modules one by one instead of failing the whole run on the
  five modules leanto refuses by design (recorded as not lowered).
  Corpus vector results (`corpus/vectors/*.json`, `corpus/hard/vectors/*.json`)
  are no longer committed; `bin/corpus` computes them from the committed
  Lean programs at run time, like `tests/vectors/*.json`.
- Corpus reporting: `corpus/report.mjs` takes the leanto commit from git
  when the results do not name one (the hard report said "commit ?"),
  prints each failing cell's kind and first detail line, and scores
  harness-caused failures as kind `harness`, separately from product
  failures. The Ruby harness (`corpus/harness/rb.rb`) now closes nested
  modules at their `end` when resolving an entry's module (it picked a
  closed type module and reported 30 phantom crashes) and reports a
  wrong-module pick as a harness failure; the affected Ruby tasks that
  were re-run now pass.
- Release: the crates.io job no longer unpacks the release `.crate` for
  `cargo publish`, which re-packaged it into different bytes (a re-packaged
  `leanto-runtime` crate hashes differently from the released one, so
  crates.io would have held a file `dist/SHA256SUMS` does not name).
  `bin/crates-upload` now PUTs the packed `.crate` bytes themselves to
  crates.io's publish API, after checking their sha256 against the
  released `SHA256SUMS` (docs/releasing.md, step 6). No generated code
  changes.
- Docs: Rust generated with `--runtime package` in 0.6.0 does not resolve
  — that tag predates the `leanto-rt` → `leanto-runtime` rename, so it
  names no `leanto-runtime` package, and crates.io has no such version
  either. The form needs a release containing the rename (0.7.0); until
  then use the default `--runtime file` for Rust (README.md,
  docs/guide.md, "Install the runtime").
- `Float.round` in TypeScript, Python, Go and Java no longer rounds
  `0.49999999999999994` (the largest double below `0.5`) up to `1.0`: the
  runtimes computed `floor(x + 0.5)`, which double-rounds there. They now
  compare the exact fractional part with `0.5`, as C's `round` (Lean's)
  does, keeping half away from zero. Boundary cases (just below each
  half, `2^52` edges, `NaN`, `±Inf`, `-0.0`) are in
  `Fixtures/Replay/FloatRound.lean`, replayed in every language against
  Lean's results.
- `bin/gen-diff` no longer needs GNU cp: it copies generated paths with a
  plain `cp -Rp` into pre-created parents (no `cp -a --parents`, which
  stock macOS rejects), and copies the `.lake` tree with
  `cp -a --reflink=auto` only when a one-off probe shows this cp supports
  it, else through a tar pipe (`LEANTO_GEN_DIFF_NO_REFLINK=1` forces the
  plain paths). `bin/gen` and `bin/test` scratch directories now use the
  `mktemp -d <template>` form both GNU and BSD mktemp take.
- `bin/test`: a generation job that produces no output tree now fails the
  build lane naming the job, instead of passing it and surfacing in the
  java lane as `find: .../gen/javatv: No such file or directory`; lanes
  reading build-lane trees name their producer when the tree is missing
  (tests/genrun/run.sh).
- The Core IR evaluator (`leanto-ir-eval`, lane `ir`) now also runs
  `tests/vectors/cases.json` (the named `Fixtures.Cases.run` cases), not
  only `replay.json`. Lane `ir` passes `--arg-limit=1000`, skipping the
  `deep.*`/`rec.*` depth cases over that argument (minutes interpreted);
  the same command without the flag runs them.
- The evaluator reports a primitive called with the wrong number of
  arguments as a failure (`failed`), distinct from `refused` (no faithful
  meaning), so the `ir` lane fails on a lowering that emits an op at the
  wrong arity.
- The evaluator no longer stores a `UInt8` map key given as a numeral
  literal as a plain `Nat`: `HashMap UInt8 Nat` held two entries for `5`.
  Map keys are normalized to the kind stored keys (or the incoming key)
  already have.
- `tests/prims/primnames.py` reads `Prim` constructors with `--` and
  `/- … -/` comments stripped, so a constructor line with a trailing
  comment is no longer invisible to `tests/prims/check.py` and
  `tests/perf/check_costs.py`.
- An instance assembled from standard-library pieces is no longer taken
  for the builtin one. `max`/`min` through `maxOfLe`/`minOfLe` over a
  reversed `≤`, and `List.contains`/`List.elem` through `beqOfOrd` and
  `Ord.on` (equality mod 10, case-insensitive strings), were emitted as the
  structural primitives and gave the opposite answers. A primitive now
  ignores its instance only when it is the one Lean infers for the type
  (`isDefaultInst?`); otherwise the generic definition, which uses the
  given instance, is lowered. Cases are in `Fixtures/LibraryInstances.lean`,
  replayed in every language.
- A `HashMap`/`HashSet` with a builtin key type (`String`, `Nat`, …) under
  a non-default `BEq`, hand-written or built from library pieces, is
  refused with a hint for that case (key the map by the normalized value);
  a `beqOfOrd` key equality used to be accepted and compared structurally.
- Python API JSON: integers parse as plain `int` again. The per-integer
  `int` subclass added for exact error text cost about 470 MB per million
  integers; the error text is unchanged.
- Docs and comments: two relative links pointed at files that do not exist
  (`docs/design.md` to `proposals/vectors.md`, an archived findings entry to
  `costs.md`); `bin/test`'s build lane now checks every relative link in
  tracked markdown (`tests/links/check.py`). `Fixtures/ListLiteralUnion` and
  `Leanto/Machine` cited the wrong findings file for entries that moved in
  the docs split, and `leanto vectors`' help now names its default output
  directory (`vectors/`) and says unions are generated.
- `List.contains`, `List.elem`, `Array.contains` (and `List.sum`) no longer
  ignore a user-defined `BEq`/`Add`/`Zero` instance for a builtin element
  type: the `list_contains`/`list_elem` primitives compared structurally,
  so a case-insensitive `BEq String` was not used. The primitive is now
  taken only for a plain builtin instance; otherwise the generic
  definition, which calls the given dictionary, is lowered. An anonymous
  `Max.mk`/`Min.mk` is likewise no longer read as the builtin `Max.max`/
  `Min.min` on `Nat`/`Nat53`/`Int53`. Cases are in
  `Fixtures/CustomList.lean`, replayed in every language.
- The repository checks out cleanly on macOS and Windows. Four test files
  had names that differed only in case (`Fixtures/PyClash/HTTPUtil.lean` and
  `HttpUtil.lean`, and three audit probes), so a case-insensitive checkout
  kept one and showed the other as modified. The second module of each pair
  now differs by an underscore (`Http_Util`), which still maps to the same
  Python and Rust file, and the Go audit's case-only probe is removed
  (Fixtures/ModuleClash.lean checks that case on module names). A per-push
  check (test.yml) rejects tracked paths that differ only in case.
- The TypeScript, Ruby and Python refund conformance checks now compare a
  recorder's trace with Lean's raw trace line byte for byte, as the Go, Java
  and Rust checks already did, instead of comparing with a re-encoding of
  the parsed JSON (which hid key-order, escape-style and number-form
  differences). A new `Fixtures.Recorder` workflow (escaped strings,
  `Int`/`Float` values, `Option` and `Unit` responses) is replayed through
  every language's generated recorder against Lean's traces
  (`tests/vectors/recorder.json`).
- Contracts: a kit bound passed to a spec-module helper (`Under
  K.Faults.none p`) was read outside the hypothesis, so the kit was listed
  with `Faults.spec`'s exclusions; helpers are now read with their
  arguments in place for kits too, and `¬ p` makes `p` a hypothesis
  (Fixtures/ContractKits.lean `viaArg`, `viaArgNone`).
- Contracts: a refined parameter whose type is longer than Lean's 120-column
  printer width wrapped inside the doc block, leaving lines outside the
  comment (Rust, Ruby and Go output did not compile or parse). Block lines
  are now always one comment line (Fixtures/Contract.lean `wide`).
- `gen --check` reports a committed block that would no longer be generated
  (in a file now written without one, or in a file no longer written).
- `explore --check <dir>` and `--records <dir>` report a `.json` file that is
  not JSON or a record that does not decode (they skipped both); only JSON
  that is not a record is skipped. `explore --record` writes atomically.
- JSON codecs, all six languages: a `Unit` value's error says `expected null`
  and a boxed `Option`'s says `expected an object {"some": ...}`, as Lean's
  decoders do (they said `null (Unit)` and `null or {"some": ...}`). In API
  JSON, a number in a `Unit` field is named as Lean writes it (TypeScript
  said "got an object"; Go, Java and Rust printed a double, `0e-11` as `0`).
- Java, API JSON: naming a number with a huge negative exponent was
  quadratic in the exponent's length (11 s for a million digits); it is now
  linear.
- `bin/crates-upload`: a 200 whose JSON lists `errors` fails instead of
  being reported as published, and a failed or lost upload (a rerun's
  "already exists" included) succeeds only when crates.io holds the
  version with this .crate's sha256.
- `leanto explore`: the fingerprint set stored the fingerprint 0 as 1, so
  two states with those fingerprints were one, and the second was never
  expanded; a model whose state is a bare `Nat` (where `hash` is the
  identity) missed everything past its state 1 and reported the property
  held. 0 is now kept apart (Fixtures/ExploreFingerprint.lean).
- Release workflow: a manual run (`workflow_dispatch`) dispatched on a tag
  ref could have published, because `publish`, `npm` and `pypi` gated only
  on the tag ref. All three now also require a push event, so a manual run
  only builds the tarballs, as the workflow header always promised.
  `docs/releasing.md` gains the protected-environment checklist (`pypi` and
  `npm`: deployments restricted to `v*` tags, a required reviewer) to do
  before enabling publishing.
- Contracts: a function a spec only assumes was printed as constrained, so
  it read "proved", when the hypothesis went through a `let`, an applied
  `fun`, an `if` condition or a helper outside the `--proofs` modules
  (`OutImplies (f n = m) Q`). A `let` and an applied `fun` now take the
  place of each use, and a constant that is not unfolded has its `Prop` and
  instance arguments read as hypotheses, except `∧`, `∨`, `∃`, `↔` and
  `decide` (Fixtures/ContractPositions.lean).
- Contracts: a kit was listed with `Faults.spec`'s exclusions while the
  proof assumed more: a bound by another definition of the kit's namespace
  (`K.strict`, `K.quiet f`), a `let`-bound bound, or `f.le spec = false`.
  Only `f.le K.Faults.spec = true` now resolves a kit.
- Contracts: the refined-types line said values are checked "when built";
  in Rust, Go and Java only the JSON decoders check them, and it now says so.
- Explore records: `--record` always explores exact states (a coarse
  `Hashable` could merge states and hide a violation); a record whose
  `reachable` property was not reached is stale (its invariants may hold
  vacuously); a record is current only if the build is of its sources,
  imports included (`lake build --no-build`), also in `contract`, `gen` and
  `explore --check`; and a function the model only uses in a guard is not
  listed as explored. A subdirectory named `*.json` or a file that is not
  UTF-8 is reported instead of aborting.
- Workflow recorders, all six languages: the response was written before
  `resume` ran, so a `resume` that threw left a trace `leanto replay` called
  agreement. The response is now written with the step `resume` returns,
  and replay reports a response with no step after it as a divergence.
  Ruby's recorder kept the host's own strings, so changing one later
  changed the trace; it now records text.
- `leanto replay --workflow` now overrides the trace's `workflow` field.
- JSON: Lean's decoders accepted an `Except` with both `ok` and `error`
  (`ok` won); like the generated decoders they now reject it, and all
  seven say `expected an object {"ok": ...} or {"error": ...}`. Lean's tree
  map order error now has the languages' wording.
- JSON, all six languages: a set that is not an array says `expected an
  array`, as Lean's decoders do (it said `an array (a set)`).
- API JSON: Lean's reference decoder computed `10^exponent` and aborted on
  `0e-30000000000`. TypeScript, Java, Go and Rust decoded a `HashSet String` without
  the API number rule. Java put a tree map's index before the enclosing
  field in the error path.
- Docs: the crates.io line is pinned (`"=0.7.0"`), a crate using generated
  code reaches the runtime through it, and the history notes survive
  `bin/bump-version`. `bin/dev` passes the `*_TRUSTED_PUBLISHING`
  variables into the container.
- `UInt8.toFloat`, `UInt16.toFloat`, `UInt32.toFloat`, `UInt64.toFloat` and
  `USize.toFloat` did not run in some languages. Ruby and Python raised
  `NoMethodError` and `AttributeError`: the lowering calls `float_from_uint8`
  … `float_from_uint64`, but their runtimes defined `float_from_u8` …
  `float_from_u64`. Java's `UInt64`/`USize` conversion took a `BigInteger`
  where the generated code passes the `long` that holds the unsigned bits, so
  any call failed to compile. Ruby and Python now define the emitted names, and
  Java's conversion takes the unsigned `long`. Regression: Fixtures/Replay/UIntFloat.lean.
- `leanto vectors` and `leanto eval`: a Lean program that dies or hangs
  (for example a function building a list of `2^64` elements) was blamed on
  a missing `Leanto.EncodeJson`. It is now reported with its real exit
  code/signal (vectors also names the function and draw), and both commands
  gained `--timeout SECONDS` (default 120, 0: no limit) that kills it.
- `bin/verify-release`: with `PYPI_TRUSTED_PUBLISHING` enabled, a version
  missing from PyPI now fails instead of being skipped, and the files PyPI
  serves are checked against the release's `SHA256SUMS` before installing.

### Security

- Consent example (`Examples.Consent`): two workflow flaws fixed after
  audit. A response other than `actionDone` while executing no longer
  resets the workflow to asking and loses the performed action; only
  `actionDone` leaves executing, and any other response re-issues the
  new side-effect-free `awaitExecution` wait with the state unchanged
  (never a repeated `executeAction`, never a refusal on a benign
  tick), and mismatched responses elsewhere re-issue the current wait
  unchanged — there is no state-changing catch-all. A ready-made `signedLinkChecked` delivered as evidence is
  downgraded to a `modelClaim`: checked-link evidence now enters only
  from the workflow's own `verifyLink`/`linkVerdict` round trip, so a
  medium-tier purchase cannot execute on forged checked evidence.
  New proved specs i–n (`proposals/Consent.lean`), regression guards
  (`tests/lean/ConsentAudit.lean`), and re-recorded consent vectors
  (`apps/consent/`).

## [0.6.0] - 2026-12-09

### Added

- The public API that generated code shows host code is now snapshotted
  (`tests/abi/`, compared by `bin/test`): for `Examples.Money`,
  `Examples.Validators`, `Examples.Cart` and `Examples.FeatureFlags`, in
  every language, with Rust both by value and with `--borrow-params`. A change
  to a name, parameter or signature shows up there as a reviewed diff, and a
  diff in it is a breaking-change review item (CONTRIBUTING.md, "The public
  API snapshot").
- `Std.TreeMap` and `Std.TreeSet` (ordered maps) in all six languages, with
  iteration in Lean's order: the keys' `compare`, which every host reproduces
  (unlike `Std.HashMap`'s order, docs/limitations.md). Keys are `Nat`, `Int`,
  `String`, `Char`, `Bool` or `UIntN`; `insert`, `erase`, `get?`, `m[k]?`,
  `getD`, `contains`, `size`, `isEmpty`, `toList`, `keys`, `values`, `foldl`,
  `for` loops, `ofList`, `minKey?`/`maxKey?`, `filter`, `any`, `all` (and the
  set forms). Other comparators, user `Ord` instances, pair/option/list keys
  and `get!` are rejected with a located error (docs/design.md §3.3.1,
  Fixtures/OrderedMap.lean).
- Release: `bin/verify-release <version>` installs a published release from
  its tag in every language, the way a user does (checksums checked, then
  each runtime's install and its printed version; `--only`, `--strict`), and
  the release path is rehearsed in CI before any tag: `slow.yml`'s `release`
  job runs `bin/release` on a fresh runner and checks what it packs
  (docs/releasing.md, steps 4 and 8).

### Changed

- `leanto init --leanto-path <dir>` and `init.sh --leanto-path` write the
  checkout's path in `lakefile.toml` relative to the lakefile
  (`path = "../../leanto"` for a checkout beside the project), so a project
  builds on any machine with that layout, not only where leanto was checked
  out. A lakefile that requires leanto from an absolute path draws a warning
  from both: other machines and CI cannot build it, so commit a git `rev`
  instead. A `--leanto-path` given to `init.sh` is relative to the directory
  you run it in (it was taken from `logic/`).
- No public name, parameter or type in the generated code of the existing
  examples changed since 0.5.0 (`tests/abi` compares equal to the snapshot
  taken from 0.5.0's output, in every language, Rust in both forms), so host
  code written against 0.5.0 needs no change. The runtime copies each
  generated tree carries are larger (they gained the ordered-map support):
  regenerate and review the diff, as always (Versioning).

### Fixed

- Inductive types with no constructors (`Empty`, `PEmpty`, or a user
  `inductive Never : Type where`) generated invalid code in every language
  (`export type Never = ;` in TypeScript, `Literal[]` in Python). They are
  now refused with a located error at the `@[leanto]` line that reaches
  them, which names the type and says to use `Unit` or a type with a
  constructor (Fixtures/UnsupportedEmpty.lean).
- Release: the `npm` job of `release.yml` published `dist/leanto-runtime-X.tgz`
  by a bare path, which npm reads as a GitHub `owner/repo` shorthand (it ran
  `git ls-remote ssh://git@github.com/dist/...` and failed), so 0.5.0 had to
  be published to npm by hand, without a provenance attestation. The path is
  now `./dist/...`, and the `release` rehearsal job runs the same `npm
  publish` as a dry run. The docs no longer say that 0.4.0 and 0.5.0 carry
  provenance (docs/findings.md, 2026-12-09).

## [0.5.0] - 2026-12-08

### Breaking changes since 0.4

Regenerate your code and review the diff (see Versioning); these change
what host code sees:

- Rust: read-only-parameter borrowing, the default in 0.4.0, is now
  **opt-in**. `leanto gen --to rs` emits every parameter by value again (the
  calling convention before 0.4.0). To keep 0.4.0's signatures (`&T`, and
  `&str` for a `String`), pass `--borrow-params`. Host code that calls
  generated Rust functions must match whichever form it generates.
  `tests/lanes/rs.sh` checks that both forms compile and lint clean
  (Fixtures/BorrowRegress.lean).

### Added

- The user-facing examples now dogfood the Float and signed fixed-width
  (`Int8`..`Int64`, `ISize`) features in realistic host-shaped code, closing
  the gap where only the synthetic `Fixtures/Replay` cases used them.
  `Examples/Money` gained Float currency conversion, a percentage (interest /
  discount) path, and a wrapping `Int64` cents ledger with truncating splits:
  `roundCents` (a Float number of cents to a whole-cent `Int64`),
  `convertCents` (at a `Float` rate), `percentOf`, `centsAdd`,
  `ledgerBalance`, `splitCharge` / `chargeRemainder`. `Examples/Validators`
  gained fixed-width integer fields: `fitsI8/16/32` (Int64 → IntN →
  Int64 round-trip fits-checks), signed decimal `parseI8/16/32` that reject on
  overflow, `floatToI32` (`Float.toIntN`), `wireCount` / `byteChecksum` (the
  8-bit length/checksum bytes of a frame) and `frameValid`. Every new
  function's expected values are computed by Lean (tests/vectors/Money.lean,
  tests/vectors/Validators.lean, extended with a `bits` field carrying each
  `Float`'s IEEE-754 bits) and replayed in all six languages
  (tests/<lang>/money_* / validators_*). The Rust (tests/lanes/rs.sh) lane
  also proves both the by-value default and `--borrow-params` compile and lint
  clean for the new `Examples.Money` and `Examples.Validators` code.
- `Float` (IEEE-754 binary64) is now supported: the arithmetic, comparisons,
  `Float.ofNat`/`ofInt`/`ofScientific`, the truncating `Float.toUInt8`..
  `toUInt64`, `isNaN`/`isInf`/`isFinite`, `floor`/`ceil`/`round`, `abs`,
  `min`/`max`, `sqrt`, `pow` and `toString`, edge for edge (NaN, ±Inf, ±0,
  ties-to-even rounding, division by zero; `pow` follows the host's libm,
  so it is not bit-identical across platforms). A `Float` in JSON is its
  IEEE-754 bits as `"0x"` + 16 hex digits, so every value round-trips
  exactly in all six languages. `Float32` stays unsupported.
- `Int8`..`Int64` and `ISize` (Lean's signed fixed-width integers, twos
  complement over `UIntN`) are now supported in every backend and runtime,
  with the exact Lean semantics: wrapping on overflow, truncating signed
  `/` and `%` (sign of the dividend; `div` by 0 is 0, `mod` by 0 is the
  dividend, `min / -1` wraps to `min`), shifts by the amount `smod` the
  width, sign-extension on widening and truncation on narrowing, `toNat`
  clamping negatives to 0, and the `IntN.toFloat` / `Float.toIntN`
  round-trips (which the Float work had rejected). A signed fixed-width type
  is a `Ty.sint bits` in the Core IR with `sint<bits>_<op>` primitives and a
  JSON codec of signed decimal digits in `[-2^(bits-1), 2^(bits-1)-1]`. The
  Go and Rust backends share one result-type table for them (`Common.lean`
  `constPrimTy`/`sintOpAny?`). Fixtures (`Fixtures/IntN`), a replayed suite
  (`Fixtures/Replay/IntN`), and a differential-fuzz kind (`sint`) cover the
  edges; the expected values come from Lean.

### Changed

- The Float support's NaN handling now matches Lean exactly: Lean has one
  NaN (0x7ff8000000000000), and its `Float.ofBits` (and so its JSON decoder)
  canonicalises a non-canonical payload at once. The runtimes canonicalise a
  NaN at JSON decode, in `Float.ofBits`, and in `sqrt`/`floor`/`ceil`/`round`/
  `abs`/`min`/`max`/`pow`, so a payload can no longer leak through `toBits`.
  `Float.pow` of a negative base with a non-integral exponent returns `NaN`
  in every language (Python's `math.pow` and Ruby's `**` used to raise), and
  Ruby's `Float.ofNat`/`ofInt` round the band past `Float::MAX` correctly
  instead of returning `∞`. The Float primitive result types live in the
  shared `Common.constPrimTy` table. The fuzz/replay protocol sends Float inputs as
  their raw IEEE-754 bits, so non-canonical NaN payloads are exercised.
- Internal: Go and Rust now consult one shared primitive-result-type table
  (`Leanto/Backend/Common.lean` `primRule`/`primRuleTy`) for the
  argument-dependent primitives too (fold/zip/pair/map/option extraction,
  `panic`, references), not just the constant-result ones. Each backend keeps
  only its own argument typing and its terminal fallback, so the two
  backends' hand-written tables cannot drift. Generated code is unchanged.
- Rust: a parameter that the generated code borrows is never moved inside
  the function body, a guard against a borrow outliving a move (Rust
  `E0505`).

### Fixed

- TypeScript and Java: `Float.pow (-1.0) nan` returned `1`; it is `NaN`,
  as Lean's C `pow`. `Float.pow 1.0 nan` and `Float.pow (-1.0) (±inf)`
  return `1` and stay so (`Fixtures/Replay/Float.lean`).
- Java: a `Float` inside a collection compared by the collection's `BEq`
  used reference equality on the boxed `Double`, so `[0.0].contains
  (-0.0)` was false, `[0.0, 0.0].count (-0.0)` was 0, `[-0.0, 1.0].erase
  0.0` left the `-0.0` behind and `[0.0, -0.0, nan, nan].eraseDups` kept
  both zeros, while Lean says `true` / `2` / `[1.0]` / `[0.0, nan, nan]`.
  `float_eq` now unboxes its operands (`(double) a == (double) b`, as
  `IntN`/`UIntN` comparisons already do), so equality is by value, never
  by reference. Regression: `Fixtures/FloatColl` (List/Array/Option `==`,
  `contains`, `count`, `erase`, `eraseDups` on `0.0`/`-0.0`/`NaN`), and a
  `Float`-inside-a-list shape in the differential fuzz probe.
- Java: the JitPack build of `runtime/java` failed because Maven resolved
  the compiler plugin to its default 3.1, which neither honors
  `maven.compiler.release` nor supports source/target 5 on the JDK 21
  JitPack installs ("Source option 5 is no longer supported"). Pin
  `maven-compiler-plugin` 3.13.0 so `leanto-runtime` builds as Java 21 from
  JitPack (runtime/java/pom.xml).
- `Std.HashMap`/`HashSet` `toList` whose result reaches only an order-blind
  consumer lowered for `any`, `all`, `length`, `isEmpty` and (for value-key
  elements) `contains`/`elem`; `List.contains`/`List.elem` over a pair or
  structure element fell back to compiled Lean and rejected the iterator even
  though membership is order-blind. An order-blind sink whose collection
  comes from a table iterator (or an order-blind `List` op over one) now
  lowers that collection as an order-free `iterOps` primitive on every path,
  including the compiled-definition fallback (Leanto/Lower/Expr.lean;
  Fixtures/Collections.lean `mapSinks`, replayed in all six languages). The
  VERINA corpus: `longestGoodSubarray` (verina_advanced_29) now lowers and
  reproduces Lean in TypeScript, Ruby, Java, Go, Python and Rust — with the
  two Float tasks added since, 164 of 164 runnable tasks behaviour-correct
  (167/170 lowered; corpus/REPORT.md).
- Rust: `Float.sqrt` of a negative number returned the NaN with its sign bit
  set on x86-64 (0xfff8000000000000), not Lean's one NaN
  (0x7ff8000000000000): the optimiser had removed the NaN check around
  `sqrt`, so the hardware's default NaN came out (aarch64's is positive, so
  it did not show there). The check now tests the bits; regression:
  `Fixtures/Replay/Float.lean` and `tests/rs/tests/float_nan.rs`.

## [0.4.0] - 2026-12-07

### Breaking changes since 0.3

Regenerate your code and review the diff (see Versioning); these change
what host code sees:

- Go: `encoding/json` now writes and reads exactly the JSON codecs' format
  (FRICTION F6). Every generated type with a codec has `MarshalJSON` and
  `UnmarshalJSON` methods that call `<Type>Codec()`: Lean-name keys, Nat and
  Int as strings, unions with `"tag"`, maps as the codec writes them, and a
  nil union inside a value is an error, not `null`. A union's methods are on
  its constructor structs (a constructor struct writes the whole union value,
  `"tag"` included, and reads only its own constructor). A generic type's
  methods refuse with an error naming its codec, which needs the type
  arguments' codecs. Struct fields carry `json:"<key>"` tags with the codec's
  keys (ASCII keys encoding/json can spell).
  **Migration:** code that called `json.Marshal` on generated values got
  Go field names (`"ID"`), `{}` for enums and `null` for nil unions; it now
  gets the codec's JSON (`"id"`, `"basic"`) or an error. Use
  `json.RawMessage` and the codec to decode a bare union (an interface)
  value, or a slice or map of them, from a host struct. A Lean field named
  `marshalJSON`/`unmarshalJSON` leaves its type without these methods
  (`leanto gen` warns).
- Go: enums are structs with an unexported tag, not `string` types; the
  zero value is the first constructor. Migration: replace `Color("red")`
  with `ColorRed` (or `ColorCodec().Decode`), and `string(c)` with
  `c.String()`.
- Go: `rt.HashMap` (and any struct holding one) is not comparable.
  Migration: replace `a == b` with `rt.MapEqual(a, b)` or `a.Equal(b, eq)`.
- Go: colliding exported names are chosen deterministically, with a
  warning from `leanto gen`: a function named like a type is `<Name>Fn`
  (was `<Name>2`), a constructor `<Type>_<Ctor>` and a codec
  `<Type>_Codec` (were numbered), two functions or types are numbered in
  the order of their Lean names (was declaration order), subscript digits
  are digits (`P₁` is `P1`, was `P`). Migration: use the names the warning
  prints (`regress.Narrow2` → `regress.NarrowFn`).
- Go: a function in a call-graph cycle that is not `@[leanto]` takes the
  recursion depth as a last parameter (generated code calls these; host
  code calls the `@[leanto]` functions, whose signatures are unchanged).
  Migration: none for `@[leanto]` functions.
- Go: an exported function no longer copies the slices it is passed when
  its result may keep them (it still checks them). The copy cost O(size of
  the argument) on every call, and a state machine driven one event at a
  time from Go was quadratic: the samples/Go room-booking workload (10,000
  events through `Step`) went from 3.4 s and 3.8 GB allocated to about
  1 s and 0.18 GB (docs/findings.md). The result may now share your
  slices (`Wrap(xs)` holds `xs` itself). Migration: don't write to a slice
  after passing it to generated code; where you must, pass a copy
  (`logic.Wrap(slices.Clone(xs))`). Generated code itself never writes a
  slice it did not make, nor past a slice's length (except a consuming
  entry point, `…Consume`).
- `leanto init` in a Go project (one with a `go.mod`) now generates into
  the host's own module: `bin/logic gen` runs `leanto gen … --module
  <go.mod's module path>/<out> --no-go-mod`, so the code imports
  `example.com/shop/gen/logic/logic` and `…/gen/logic/rt` (not
  `logic/logic` and `logic/rt`), there is no nested `go.mod` and no
  `replace`, `go install …@latest` works, and `go build ./...`/`go vet
  ./...` cover the generated packages. The old layout, a module of its own,
  is `leanto init --go-module logic` (any path). `init` warns when
  go.mod's `go` line is older than the generated code needs (1.23), and
  refuses an `--out` outside the module. Hosts without a `go.mod` keep the
  module `logic`; its hint now gives the `require` that `replace` needs.
  To move an existing project: delete `bin/logic` and run `lake exe leanto
  init --no-build` in `logic/` (it writes the new `bin/logic` and leaves
  your other files alone), run `bin/logic gen` (it deletes
  `gen/logic/go.mod`), drop `require logic …` and `replace logic => …`
  from your go.mod (`go mod edit -droprequire=logic -dropreplace=logic`),
  and change the imports `"logic/…"` to `"<your module>/gen/logic/…"`. To
  keep the old layout instead, nothing changes until you rerun `init`, which
  reports `bin/logic` as kept (differs); `init --go-module logic` writes it
  as before.
- `leanto init` for Java generates into `src/generated/java` (it was
  `src/main/java`, Maven's and Gradle's root for hand-written code, which
  the agents block and `.gitattributes` then marked "never edit"), adds that
  root to `pom.xml` (`build-helper-maven-plugin`, `add-source`) or
  `build.gradle`(`.kts`) (`sourceSets["main"].java.srcDir`), and takes
  `--package <prefix>` (`leanto gen --package`), by default `pom.xml`'s
  `groupId` or `build.gradle`'s `group`: the packages are `com.acme.logic`,
  `com.acme.lean` and `com.acme.leanto.rt`, not top-level `logic`, `lean`
  and `leanto.rt`. **Migration:** nothing changes until init is rerun (it reports your
  `bin/logic` as kept). To keep the old layout on rerun, pass `--out
  src/main/java --package ''`. To move: rerun `lake exe leanto-init --force
  --no-build` in `logic/`, delete the old generated files from
  `src/main/java` (those `src/main/java/.leanto-files` lists, and that
  file), run `bin/logic gen`, and change the imports `logic.*` to
  `<groupId>.logic.*`.
- `leanto init` for Python detects a src layout (`src/<package>/__init__.py`,
  as `uv init --package` makes it) and generates into
  `src/<package>/logic_gen`, so that the installed package and its console
  scripts import it (`from <package>.logic_gen.logic import ...`); the
  package is pyproject.toml's project name, or the only one in `src/`. Go
  (the host's module) and TypeScript keep their layouts (tests/init/run.sh).
- `leanto init` run again: `--force` no longer replaces your Lean sources,
  specs or proofs (`Logic.lean`, `Specs/`, `Proofs/`): once written they are
  yours, and init reports them as `yours`. It still replaces leanto's own
  files (`bin/logic`, the scripts, CI, the agents block). New file
  `<dir>/.leanto-init.json` (commit it) records the options you gave and
  what init wrote: a later run without the options keeps them, and a file
  of leanto's that still holds what init wrote is brought up to date
  without `--force`. So `init --out <new>` now moves the output in
  `bin/logic` (or package.json's scripts), CI, the AGENTS.md/CLAUDE.md
  block, `.gitattributes` and the linter excludes at once, instead of
  updating `.gitattributes` alone. The "Next" hint names your module's
  import path (a Python src layout too) and your own `@[leanto]` names
  once you have replaced the example. **Migration:** a project set up
  before this has no `.leanto-init.json`, so the first rerun reports
  leanto's files that changed as kept: run `lake exe leanto-init --force
  --no-build` in `logic/` once to bring them up to date (your Lean is not
  touched), then commit `logic/.leanto-init.json`. To change an option you
  gave (`--go-module`, `--package`, ...), give it again, or remove it from
  `options` in that file (tests/init/run.sh).
- Java: exported functions check the arguments host code passes, and public
  records their components, at any depth (list elements, options, pairs,
  map keys and values): a negative `Nat`, a `UInt8`/`UInt16`/`UInt32` out of
  range, a surrogate `Char`, a `String` with a lone surrogate, a `Fin n`
  field out of range, a `Vector` of the wrong size, or null now throws
  `IllegalArgumentException` (`NullPointerException` for null) naming where
  it was passed, instead of giving a result Lean cannot (`natFact(-1)` was
  `false` for a theorem true of every `Nat`). Generated code calls the
  unchecked body (`f_unchecked`). Migration: pass Lean values (decode
  untrusted input with the generated codecs); catch these where host input
  is not validated yet (Fixtures/JavaHost.lean, tests/java/HostChecksTest.java).
- Java: a definition that returns a function written with `fun`
  (`def adder (k : Nat) : Nat → Nat := fun x => x + k`) is exported returning
  one: `adder(k)` is a `Function<BigInteger, BigInteger>` (two curried
  parameters a `BiFunction`…). A definition by pattern matching keeps its
  arguments. Migration: `adder(k, x)` → `adder(k).apply(x)`.
- Java: `Codec.decode` accepts JSON nested up to 100,000 arrays and objects
  (was 512; the system property `leanto.maxJsonDepth` changes it), decoding
  a document deeper than 200 levels on a thread with a 1 GiB stack; `encode`
  throws `IllegalArgumentException` for a value whose JSON would nest deeper
  than that. Migration: none, unless you relied on the 512 limit
  (`-Dleanto.maxJsonDepth=512` keeps it).
- Java: records of recursive types implement `leanto.rt.Rt.Deep` (a method
  `leanto$components()`) and override `equals`, `hashCode` and `toString`
  with loops (same equality and text; different hash codes). Migration:
  none, unless you stored hash codes.
- Java: the runtime's `Rt.inList(xs, in)`, `inMap`, `inOption`, `inPair` and
  `inResult` overloads without a `what` argument are gone. Migration:
  regenerate; call the overloads taking a `what` string.
- Java: a function in a namespace is lowerCamelCase, as Java names a
  method: Lean `State.empty` is `Logic.stateEmpty()` (was
  `State_empty()`), `URL.parse` is `urlParse`, `Node.init` is `nodeInit`.
  A function without a namespace is unchanged (`step`). Migration: rename
  the calls (`Logic.State_empty()` → `Logic.stateEmpty()`); `javac` names
  each one.
- Java: the messages of an argument check name the argument's position
  as well as its name: `Logic.step argument #2 x is null` (was `argument
  x`), since a parameter Lean binds by pattern matching has no name of its
  own. Migration: update tests that compare these messages.
- `import Leanto` (the library a host's Lean imports) no longer imports the
  backends (`Leanto.Backend.TS`, `.Ruby`, `.Python`, `.Go`, `.Java`,
  `.Rust`, `.Paths`), so building a host's rules no longer elaborates all
  six. Lean code that calls a backend directly imports it: `import
  Leanto.Backend.Rust`. The `leanto` command line moved from `Main.lean`
  to `Leanto/Cli.lean` (`Main.lean` is now the `leanto` executable's root).
- Python: every constructor class is named `<Type><Ctor>`
  (`Effect.rejected` is `EffectRejected`, `Shape.circle` is
  `ShapeCircle`). A class was prefixed only when its bare name collided
  with another declaration in the module, so `Effect.rejected` was
  `Rejected` until an unrelated type gained a `rejected`, which renamed it
  (samples/Python F6). Only a name really taken by a type or another
  type's constructor now gets a `_` (`ShapeCircle_` next to `structure
  ShapeCircle`). Migration: rename imports, `isinstance` and `case`
  patterns from the bare name to the prefixed one (`Rejected` →
  `EffectRejected`, `Circle(r=r)` → `ShapeCircle(r=r)`); a class that was
  already prefixed keeps its name. pyright or mypy lists every place.
- Python: a dataclass field named `str`, `int`, `bool`, `tuple`, `list`,
  `object`, `rt` or `unchecked` is now `str_` (and so on); its JSON key is
  unchanged. Migration: rename the keyword and attribute (`Named(str_=…)`,
  `n.str_`).
- Python: invalid host values raise `rt.InvalidValueError` where they
  enter (they used to be computed with, or raised `TypeError` deep in a
  `match`). Migration: pass valid values; `except TypeError` and
  `except ValueError` still catch it.
- Python: a `List`/`Array` argument or field must be a `tuple` (a `list`
  was accepted, and compared unequal to Lean's results). Migration:
  `tuple(xs)`.
- Python: the recursion limit is no longer raised for the whole process on
  import. Migration: host code that relied on it raises it itself.
- Python: `rt.map_in` and `rt.freeze_map_field` are gone, and encoding a
  `str` with a lone surrogate raises `rt.InvalidValueError` (still a
  `ValueError`). Migration: none for host code that uses the generated API.
- Ruby: functions host code does not call (helpers, type-class instance
  plumbing such as `inst_b_eq_…`) moved from `<Module>` to
  `<Module>::LeanImpl`; a module's methods are now its `@[leanto]`
  functions and codecs. Migration: call the `@[leanto]` function, or tag the
  helper `@[leanto]`.
- Ruby: of two functions with one snake-case name, the second keeps its Lean
  name instead of a number (`CountBelow`, was `count_below2`). Migration:
  `M.count_below2(…)` → `M.CountBelow(…)`.
- Ruby: a structure or union built by host code with a field Lean would not
  accept (`Circle.new(r: -2)`, a String tag in a `List Nat`, `nil` for a
  `Bool`) now raises `Leanto::Rt::InvalidValueError` (an ArgumentError), and
  so does an `@[leanto]` function given such a value inside a list, option,
  pair, map or result; before, generated code computed with it. Migration:
  pass Lean values; rescue `ArgumentError` where input comes from outside.
- Ruby: argument errors are `Leanto::Rt::InvalidValueError` (still an
  `ArgumentError`), with `path`, `expected` and `value`.
- Rust: a recursive field is an `rt::Rec<T>`, not an `Arc<T>` (its drop,
  `==`, `Ord`, `Hash`, `Debug` and codecs no longer overflow the stack on
  deep values). Migration: build fields with `Rec::new(v)` (or `v.into()`)
  instead of `Arc::new(v)`; reading through `Deref` is unchanged.
- Rust: a type whose Lean `compare` is hand-written (or derived over a
  hand-written `==`) has `Ord` only when a `Std.LawfulBEqOrd` or
  `Std.LawfulEqOrd` instance proves it agrees with `==`; it always has
  `lean_compare`. Migration: `xs.sort()` becomes
  `xs.sort_by(T::lean_compare)`, `a < b` becomes
  `a.lean_compare(&b).is_lt()`, or prove the instance in Lean.
- Rust: a copy of a generic type at an `Option` (`SlotAtOptionT`) has the
  type's own traits, so none that a hand-written Lean instance would
  define. Migration: compare with the generated functions (`slot_eq`).
- Rust: a public function that only reads a `String` takes `&str`.
  Migration: pass `&s` or `"text"` (drop `.to_string()`/`.into()`).
- Rust: decoders take an `rt::Path` (built only when an error names it),
  and `rt::MAX_JSON_DEPTH` is deprecated (`usize::MAX`: JSON nests without
  limit). Migration: only host code that wrote a decoder by hand with
  `Codec::new` changes its closure to `|j, path: &rt::Path<'_>|`;
  `Codec::decode_value(j, "$")` still takes a string.
- Ruby: a structure field named like a Ruby keyword keeps its name, since
  `Data` allows it: Lean's `«end»` is `b.end`, `Booking.new(end: 11)`,
  `b.with(end: 12)` and `Booking.members` has `:end` (was `end_`). Fields
  named like a method every object has (`class`, `hash`, `then`) still get
  a `_`. **Migration:** rename `end_` (and `def_`, `if_`, `begin_`, … for
  other keyword fields) to the plain name in calls, keyword arguments and
  RBS-typed code; in a pattern bind it to another name (`in
  Booking(start:, end: stop)`). Error messages and the JSON key (`"end"`)
  now agree with the member (samples/Ruby #7).
- All languages: a parameter Lean names itself (`x✝`: a function that
  takes its last argument apart with `match`, `def step (s : State) :
  Event → … | .request … => …`) is named after its type when that is a
  structure or inductive: `step(s, event)` and argument errors say `event`
  (was `x`). **Migration:** only for callers that pass it by name
  (Python's `step(s, x=…)`); positional calls are unchanged
  (Fixtures/BookingNames.lean; samples/Ruby #8).
- Rust: a generated function that only reads a parameter of a type that is
  not `Copy` (a structure, a list, a map, a `Nat`, …) now borrows it:
  `available(s: &State, room: &Nat, …)`, as a `String` it only reads was
  already `&str` (clippy's `needless_pass_by_value`; samples/Rust friction
  7). A function that keeps or updates a value still takes it by value.
  Migration: add `&` at the call (`available(&self.state, &room, …)`
  instead of `available(self.state.clone(), room, …)`); rustc's "consider
  borrowing here" suggestion is the fix at every call site. A function
  passed as a `fn(T) -> U` pointer becomes a closure,
  `|x| check(&x)`.
- Rust: the runtime's `List::any`, `all`, `find`, `filter`, `partition`
  (and `any_range`, `all_range`, `filter_range`), `Map::any`, `all`,
  `filter` and `set_any`, `set_all`, `set_filter` call their predicate
  with a reference (`FnMut(&T) -> bool`) instead of a clone of each
  element (5× faster on the sample app's `available`; friction 6).
  Migration for host code calling them directly: take `&T` in the closure
  (`xs.any(|x| *x > 3)`).
- TypeScript: `@[leanto]` functions check every argument on entry, through
  structures, options, pairs and union payloads (list, array and map
  elements too with `rt.setArgChecks("deep")`), and throw a named
  `TypeError`/`RangeError` for a value no Lean value is like (TS audit
  #15). A host that passed e.g. a `number` for a `bigint` now gets that
  error. Migration: convert with `rt.nat`/`rt.int`/`rt.uint`/`rt.str`, or
  decode with the codecs.
- TypeScript: a `match` on a union or enum value whose tag is none of its
  constructors throws a `TypeError` (`rt.badTag`) instead of returning
  `undefined`. Migration: none for valid values.
- TypeScript: map operations take the key type's `rt.KeyFn` (a generated
  hash and `==`) as an optional last argument. A map built with `rt.mapOf`
  that holds two keys Lean calls equal (differing only in extra properties)
  throws a `TypeError` when generated code first uses it. Migration: build
  such maps with keys of exactly their type's fields.
- TypeScript: `structuredClone` of a generated map throws `DataCloneError`
  where it returned `{}`, and a map has one own property, `contents` (seen
  by `Object.keys` and spread). Migration: clone `rt.toMap(m)`. A test that
  relied on `deepStrictEqual` passing for maps with different entries now
  fails: the test was wrong.

### Added

- `Array.find?`, `Array.findSome?`, `Array.findRev?` and
  `Array.findSomeRev?` are supported in every language (they were rejected
  as "types as values (`Id.instMonad`)"). Other `Array` library functions
  written over `Id` (`filterMap`, `partition`, `zipWith`, `count`) are still
  rejected, now with an error naming the `List` version to use
  (Fixtures/ArrayFind.lean, docs/limitations.md).
- Ruby, Python and Java: consuming entry points, as TypeScript and Go have
  (`step_consume` in Ruby and Python, `stepConsume` in Java), for each
  `@[leanto]` function that would update an argument's arrays in place if
  it owned them: a host loop `s = step_consume(s, e)` is O(1) per event
  where `step` copies (samples/Java FRICTION #5, samples/Ruby #1,
  samples/Python). Ruby checks the promise in a development build
  (`LEANTO_DEV=1` or `Leanto::Rt.dev_checks = true`: `Leanto::Rt::ConsumedError`);
  a frozen Ruby array, a Python tuple or a Java list that is not
  `Rt.Owned` (`List.of`) passed to one is copied once, at its first
  update, never changed. Python's consuming functions return their arrays
  as `rt.Held` lists, which compare, hash, order and concatenate as the
  tuples they stand for. docs/guide.md, "Driving a state machine from host
  code", now covers every language, and says why Rust needs none.
- Go: a consuming entry point `<Function>Consume` for each `@[leanto]`
  function that would update an argument's slices in place if it owned
  them, as TypeScript has (`s = app.StepConsume(s, e)`: O(1) per event
  where `Step` copies the slices it updates, O(n)). The caller passes a
  value nothing else holds and never uses it, or a slice read from it,
  again; Go has no development check of that promise (docs/guide.md,
  "Driving a state machine from host code"; docs/go.md; samples/Go F1).
- docs/go.md: using the generated Go (the types at the boundary,
  `rt.NatOf`/`Uint64`, `rt.Pair`, maps, codecs and encoding/json, errors
  and panics, `…Consume`, the layout in the host's module, lint status),
  like docs/typescript.md (samples/Go F4).
- docs/guide.md, "Checking state you load against a proof's premise": the
  `wellFormed` check plus a soundness proof, run on decoded state, with a
  worked example that bin/test builds and generates (Fixtures/WellFormed.lean),
  and `decide` for premises that are decidable. docs/proposals/api-json.md
  proposes an opt-in API JSON codec (numbers, objects for string-keyed maps).
- `leanto init` excludes the generated code in the host's linter
  configuration, when there is one: an eslint flat config gets `{ ignores:
  ["src/logic/"] }` at the head of its array (an `.eslintrc` project a line
  in `.eslintignore`), `.rubocop.yml` an `AllCops: Exclude` entry, a
  `Steepfile`'s first target `signature "lib/logic/sig"` and `ignore
  "lib/logic"`, ruff `extend-exclude` (in `ruff.toml`, or in pyproject.toml's
  `[tool.ruff]` when it names ruff). Where it cannot place the line safely
  it prints it for you to add. Go needs nothing: the generated code passes
  `go vet`, staticcheck and golangci-lint's defaults (tests/init/run.sh).
- docs/java.md: using the generated Java: types at the boundary and
  names, `BigInteger` or `long` (`Nat53`), pairs, JSON, state machines,
  packaging (JitPack, `--runtime file`), and checkers (Error Prone).
- `leanto eval <Module> <expr> [<file.json>|-]...` (and `bin/logic eval`,
  `npm run -s logic:eval --`): the value of a Lean expression, applied to
  arguments decoded from JSON files, printed as JSON in the generated
  codecs' format, so a host's golden tests get their expected values from
  Lean without a hand-written Lean program. It derives
  `Leanto.EncodeJson`/`DecodeJson` for the module's `@[leanto]` types that
  have none. `Leanto.Nat53` and `Int53` get the `DecodeJson` instance they
  lacked (a JSON integer in range, as the generated decoders read them).
  Guide: "Golden tests" (tests/init/run.sh, against the generated
  TypeScript, Ruby and Java).
- `Leanto.Nat53` and `Int53` have `Hashable`, `Repr`, `ToString` and `Ord`
  instances and can be the keys of a `Std.HashMap`/`HashSet` in every
  language, so they work for ids (Fixtures/Nat53Keys.lean). The guide
  ("Numbers: `Nat`, or `Nat53` for ids, counts and times"), README and
  `leanto init`'s notes recommend them for ids, counts and timestamps; the
  default representation of `Nat` is unchanged.
- TypeScript: passing a `number` where a `Nat`/`Int` is expected, or a
  `bigint` where a `Nat53`/`Int53` is, throws a message that says how to
  convert it (`rt.nat(5)`, `rt.toNumber(5n)`) or to declare the type
  `Nat53`.
- Python: docs/python.md, the Python counterpart of typescript.md and
  go.md: types at the boundary, constructor classes, tuples, maps, codecs
  (`encode`, `decode`, `encode_value`, `decode_value`, `rt.DecodeError`)
  and the JSON format, what a `step` costs, mypy/pyright and ruff.
- Python: the generated package has a `ruff.toml` (ruff's default rules,
  target 3.12, `ruff format` excluded), so `ruff check .` and `ruff format
  --check .` pass from a host project's root whatever rule set it uses
  (samples/Python F8: 104 findings with a typical rule set, 2 files
  reformatted). Generated code and the runtime pass ruff's default rules
  (133 findings over the fixtures before: import order, `__all__` order,
  `a <= x and x <= b`, `not a == b`, repeated `elif` bodies, …), and the
  runtime is `ruff format`-clean; bin/test's py lane runs both checks, and
  the dev image has ruff 0.17.6.
- Ruby: docs/ruby.md, the Ruby counterpart of docs/typescript.md and
  docs/go.md: layout, types at the boundary, `PMap`, errors, driving a
  state machine, the JSON format (enums are `:over_capacity` in Ruby and
  Lean's `"overCapacity"` in JSON), RuboCop and Steep setup, and lint
  status (samples/Ruby #2, #9).
- Ruby: `leanto gen --to rb` writes `.rubocop.yml` at the root of the
  generated tree (`DisabledByDefault: true`, `TargetRubyVersion: 3.2`), so
  RuboCop run from the host project reports nothing in generated code
  (was about 800 offenses on samples/Ruby). Steep: ignore the tree and use
  its signatures (`signature "sig", "lib/logic/sig"`, `ignore "lib/logic"`;
  docs/ruby.md). A private helper whose snake-case name another function
  has is numbered (`…_loop2`) instead of keeping Lean's camelCase spelling
  (samples/Ruby #6, #12).
- TypeScript: a consuming entry point `<function>Consume` for each
  `@[leanto]` function that would update an argument's arrays in place if
  it owned them, for state machines the host drives one event at a time
  (`s = stepConsume(s, e)`: O(1) per event where `step` copies, O(n)).
  The caller must not use a consumed value again; `LEANTO_DEV=1` (or
  `rt.setDevChecks(true)`) throws `rt.ConsumedError` when one is passed to
  a consuming function again (docs/guide.md, "Driving a state machine from
  host code"; TS audit #10).

### Changed

- `bin/test` runs in lanes (`tests/lanes/<lane>.sh`): lane build (lake
  build, specs, generation, snapshots) first, then the other lanes in
  parallel in one dev container, each with its log in `.lake/lanes/`; a
  failed lane prints its name, step and the end of its log. `--lang ts[,rb]`
  runs build and those lanes only; `--full` adds the RBS-checked Ruby tests,
  billing in all six languages, `go vet`/`staticcheck` and perf. Generation
  is one `leanto batch` process per module (`leanto batch <file>`: many
  commands on one module, imported and lowered once), and the vectors are
  rerun only when their inputs change. Scratch files moved out of the
  repository (`mktemp -d -t leanto-test.XXXXXX`). CI runs a build job, then
  one job per lane.
- Per-push CI takes about a minute: it checks `.verified`, a stamp that
  `bin/test --stamp` commits when every lane passed on a clean tree (the
  git tree hash without the stamp, the lanes, the image and tool versions),
  and runs a few build-free checks. The full suite, the generated-tree
  artifact, long fuzzing, perf and the corpus run in the scheduled
  `slow.yml`; the demo site deploys from its nightly run and the release
  workflow generates the tree it attaches. `bin/fuzz` reports a case that
  hangs (`--case-timeout`, 30 s) with its language, seed and repro instead
  of waiting, and `bin/test` stops a lane after `LEANTO_LANE_TIMEOUT`.
- `bin/corpus` is incremental: each result (Lean's vectors, `dump-ir`/`gen`,
  each language's verdict) is cached in `.lake/corpus-cache` under a hash of
  everything that decides it, so a docs-only rerun takes seconds and a
  one-backend change reruns only that language. `--no-cache` measures
  everything; `--shard I/N` and `--merge` split the run across CI jobs
  (slow.yml runs 4 shards). See corpus/README.md, "Cache, shards".
- Go: big `rt.Nat`/`rt.Int` values (2^64 and above) keep their `big.Word`s
  in place instead of bytes that every operation copied in and out: big
  arithmetic is several times faster with a fifth of the allocation
  (Fibonacci(20,000): 60 → 19 ms, 139,357 → 19,912 allocations), the same as
  `math/big` with a new result per operation. `String()` on small values
  uses `strconv`. API and `==` unchanged (audit/go G15).
- A host project builds only its own language's backend. New executables
  `leanto-ts`, `leanto-rb`, `leanto-py`, `leanto-go`, `leanto-rs` and
  `leanto-java` (every command, `gen` for that language only) and
  `leanto-init` (`leanto init` with no backend); `leanto` still has all six.
  init.sh runs `leanto-init`, and the scripts init writes run
  `leanto-<lang>`. A cold `init.sh` in a TypeScript project (Lean already
  downloaded, 2 vCPUs) went from 321 s to 208 s. Existing projects keep
  `lake exe leanto` in their scripts until they rerun init (init-rerun.md).
- `leanto init`'s example (`logic/Logic.lean`) declares `LineItem.qty` a
  `Leanto.Nat53`, so it is a plain number in the host (`qty: 3`, not `3n`, in
  TypeScript), and its doc comment says when to use `Nat53`. Projects
  already initialised are not changed (init keeps files that differ).
- `!=` on a type whose equality is derived or decidable (`xs.filter
  (·.id != id)`) compiles to a plain `!=`, not a call through a `BEq`
  dictionary built per call (samples/Python F12), in every language.
- Contributors: `Leanto/Lower.lean` is split into `Leanto/Lower/` (primitive
  tables, types, constants, code, the driver, inlining; `Lower.lean` lists
  the parts and keeps `lowerAll`), IR's simplifier passes are in
  `Leanto/IR/Simplify.lean`, and the helpers backends shared (names, codec
  helpers) are in `Leanto/Backend/Common.lean`, so no backend imports another.
  Dead code went too (InPlace's array rules, never enabled since Own.lean;
  63 prim arms equal to their backend's fallback). Generated code is
  byte-identical.
- Tests: Fixtures/MapValues.lean, arrays held in `HashMap` values that host
  code steps and keeps (a room's old log, the old map, a value under two
  keys), checked against Lean in all six languages. Updating such arrays in
  place was measured on samples/TypeScript and not done: within noise
  there (docs/findings.md, "Arrays in map values").
- Replaced the LCNF (`Lean.Compiler.LCNF`) lowering frontend with a public
  `Lean.Meta` / kernel `Expr` frontend (`Leanto/Lower/`), removing all
  compiler-internal LCNF dependencies and `leanto dump-lcnf`. `HashMap.alter`
  and `modify` now work inside `for` loops, Rust `x :: xs` tail matching
  outside loops is now O(1) (`docs/costs.md`), Rust redundant clones dropped,
  and VERINA corpus coverage rose to 165/170 lowered (162/162 runnable passing
  in all six languages).
- Ruby: map reads take no lock (`getD` 1.25x a Hash read, was 3.7x), and a
  frozen map can be shared with a Ractor (`Ractor.make_shareable`; updating
  it copies) (audit/rb #14; tests/rb/host/expect/MapShare.lean).
- Ruby: `leanto gen Billing --to rb` also writes `billing.rb`, which
  requires every generated file (audit/rb #20).
- Contributors: a regression case is one line of Lean, `case% f a b` in a
  suite under `Fixtures/Replay/`. leanto translates the suite into all six
  languages, Lean computes the expected results
  (`tests/vectors/Replay.lean` writes `replay.json`), and one generic runner
  per language (`tests/<lang>/replay*`) checks every case. The `regress`,
  `numbers`, `collections` and `semantics` tests moved there; each language
  keeps only what host code observes (panic messages on stderr, argument
  checks, host lookups, threads). See CONTRIBUTING.md, "Add a regression
  case".
- Rust: every type with a Lean `Inhabited` instance implements `Default`,
  derived ones too (only hand-written instances did; samples/Rust friction
  3, Fixtures/InhabitedDefault.lean), so `std::mem::take(&mut self.state)`
  works. The root module's items are re-exported at the crate root
  (`logic::State` beside `logic::logic::State`; friction 14). Generated
  files start with `#![cfg_attr(rustfmt, rustfmt::skip)]`, so `cargo fmt`
  and format-on-save leave them alone (friction 11), and the compiler's
  temporaries bound to a field or a call are named after it
  (`let owner = …`, not `let x63 = …`; friction 13).
- A local or parameter with a subscript keeps its digit in generated code:
  `s₁ e₁ s₂ e₂` are `s1, e1, s2, e2`, not `s_, e_, s_2, e_2`
  (Fixtures/Batch14.lean).
- TypeScript: generated code and runtime.ts pass typescript-eslint's
  `recommendedTypeChecked` (18 findings before: empty `if` blocks,
  `unbound-method` on codecs, `no-this-alias`, …). An `if` with an empty
  branch is written with the condition negated instead. `Codec.encode` and
  `decode` declare `this: void`, so `xs.map(codec.encode)` passes
  `unbound-method`; point-free decoding over an array still wants
  `decode<Type>` (`Array.map` would pass the index as the path).
  A hand-written `Codec` object whose `encode`/`decode` use `this` no
  longer type-checks; build it with `rt.codec(impl)` instead, whose `impl`
  may.

### Fixed

- CI: lane apps failed on a clean machine (`no matching package named
  serde_json`, offline): billing's Rust conformance crate had no committed
  Cargo.lock and built `--offline` from a registry nothing had filled.
  `apps/billing/check/rs/Cargo.lock` is now committed and
  `apps/billing/run.sh` fetches it (`cargo fetch --locked`, networked)
  before the `--locked --offline` clippy and tests.
- `bin/bump-version` keeps lines that tell history ("installs work from
  0.3.0 on", "in 0.3.0 every operation copied"), which it would have
  rewritten to the new version; `docs/go.md`'s `go get …@v<version>` is
  bumped; test inputs, the semver example's data and docs/releasing.md's
  example version are not. `bin/test` runs `bin/bump-version --check` for
  the next patch version, so a file that names the version in a new place
  fails there rather than at release.
- TypeScript and Go: a consuming entry point treated the arrays of an
  argument it does not consume as its own, so it could hand the host's
  array back as part of its result (`carry (s t : Log) := (step s, t)`:
  `carryConsume(s, t, e)[1].log` was `t.log`). The guide says such a
  result may be passed to a consuming function in turn, which then changed
  the array the host still held in `t`. An argument a consuming function
  does not consume now owns nothing: its arrays in the result are copied,
  so every place of the result holds an array of its own
  (Fixtures/HostStepDup.lean, which also covers one array in two places of
  a result).
- A lambda that returns a lambda (`xs.map fun n => fun k => n + k`), which
  Lean merges into one function of two parameters, is curried again where
  the callee applies it to fewer arguments (`List.map`, a generic user
  function): Python raised `TypeError: <lambda>() missing 1 required
  positional argument: 'k'`, and Ruby generated `xs.map { |n, k| n + k }`.
  Python also no longer builds such closures in a comprehension, where
  every one of them saw the last element (`[lambda b: f(a, b) for a in
  xs]`), and Rust casts a closure stored in a list or array literal, or
  returned from a closure, to `Arc<dyn Fn>` (it inferred `Arc<{closure}>`
  and did not compile; Fixtures/Batch14.lean).
- Decode errors said "a Event (an object with a \"tag\")"; they now use
  "an" before a vowel sound ("an Event", "a Unit"), in Lean's
  `Leanto.DecodeJson` and every language's codecs alike, and in Ruby's
  "expected a/an <Type>" argument errors (FRICTION F10).
- Go: exported functions check what the host passes in, also nested in
  structures, lists, options, pairs, maps and host functions' results:
  invalid UTF-8, a rune that is no scalar value, a `nil` union, a
  `Nat53`/`Int53` out of range panic with `*rt.InvalidValueError` naming
  the argument, instead of breaking Lean's theorems or failing later
  (audit/go G10, G14). Slices are copied when the result may keep them, so
  a host writing to its slice afterwards no longer changes a returned
  value (G18). Recursion left on the goroutine's stack (through a lambda)
  continues on a new goroutine every 4,096 calls and panics with a
  recoverable `*rt.DepthError` past `rt.MaxDepth` instead of ending the
  process (G11). Fixtures/GoHost.lean, tests/go/gohost_test.go.
- `bin/logic gen` (and `npm run logic:gen`) ran a full `lake build`, so one
  broken proof stopped you regenerating the code. It now builds only the
  rules (`lake build Logic`); `bin/logic check` and CI still build and check
  the specs and proofs. Existing projects get the new script when they rerun
  `leanto init` (see init-rerun.md) (tests/init/run.sh).
- `init.sh --ref main` (and `leanto init --ref <branch>`) wrote `rev =
  "main"` into `logic/lakefile.toml`, so the next `lake update` silently
  moved the project to a newer leanto and runtime. A branch is now pinned to
  the commit it names (`git ls-remote`), with a comment saying how to update:
  rerun `init.sh --ref main`, or put a tag or commit in `rev` and run `lake
  update leanto`. Tags and commits are written as given (tests/init/run.sh).
- init.sh printed "if leanto printed its usage, leanto … predates leanto
  init: try --ref main" after any usage error of `leanto init` (exit 2),
  even with `--ref main` and when the error was leanto's own (no host
  project found). It now says so only when `--ref` is not `main`, no
  `--leanto-path` is given, and that leanto's `init --help` is not init's
  usage, i.e. when the leanto really predates `init` (tests/init/run.sh,
  with stand-in lakes).
- `leanto init` in a TypeScript project with no `tsconfig.json` writes one
  (`nodenext`, `rewriteRelativeImportExtensions`, `strict`, output in
  `dist/`): the generated code imports `./Name.ts`, which plain `tsc`
  rejected without such a setting (TS5097). tests/init checks `tsc` and
  `node` on its output.
- Java: `equals`, `hashCode` and `toString` of a value of a recursive type
  nested thousands of levels deep overflowed the stack (at 1,000 levels on
  a 512 KB thread stack, for instance in a `HashSet`); toJson and fromJson
  did from 3,000 levels (tests/java/DeepValuesTest.java, at 100,000).
  Decoding a deep document built its JSON path per level (quadratic); a
  `DecodeError` now collects the path as it unwinds.
- Java: a host list inside a value of a type parameter (`Box<A>`, a generic
  function's `Pair<A, B>`) was kept, so later host changes reached the Lean
  value; it is copied like the others.
- Java: `Nat` division and modulo compute on `long`s when both operands fit
  (about 6% faster on the audit's Collatz benchmark).
- Java: generated code passes Error Prone's default checks (it had three
  `RedundantControlFlow` warnings, a `continue` at the end of a loop body,
  in `lean/Lean.java`); bin/test's java lane now runs Error Prone over
  every fixture.
- Java: a parameter or local named like a keyword of another target
  language but not of Java keeps its name: `available(…, BigInteger end)`,
  was `end2`.
- `xs[i]?` on a `List` is O(1) in every language (an index into the
  array that holds the list); it was a loop over the first `i` elements
  with a big-integer subtraction each (Fixtures/ListGet.lean).
- Java: generated Javadoc points at the JSON format's documentation by URL
  (docs/java.md, "JSON"), not at `docs/design.md`, which a host project
  does not have.
- Ruby, Python, Java and Go: a map version that host code keeps no longer
  keeps every later update alive (400,000 updates with version 0 kept held
  29–99 MB, now under 0.03 MB). As in TypeScript, an update copies the map
  once its line's undo notes outnumber 2n + 16 (amortized O(1)). Single-key
  inserts on the newest version are faster than before (Ruby 17%, Python
  9%, Java 6%, Go 5%), and Go map reads 19%.
- TypeScript, Ruby, Python, Java, Go: a list built with `x :: acc` in a
  fold or `for` loop nested in another, onto the outer one's accumulator
  (`xss.foldl (fun acc xs => xs.foldl (fun acc x => x :: acc) acc) []`),
  also when the accumulator is a component of a pair (`(s, out)`), was
  quadratic: every inner fold or loop reversed a copy of the whole
  accumulator on entry and on exit. It is now one builder, reversed once
  (Leanto/InPlace.lean: an inner fold builds onto the outer builder, a
  closed lambda Lean hoisted out of the outer fold is put back, a private
  loop function takes and returns the builder). Ruby, 40,000 elements:
  1.75 s → 0.02 s (`revFlat`), 1.61 s → 0.01 s (`for` loops), 1.35 s →
  0.03 s (the pair shape of samples/Ruby's `run`). Benchmarks
  `perf.revFlat`, `perf.revFlatLoop`, `perf.runEffects`
  (Fixtures/NestedFold.lean; samples/Ruby #1).
- TypeScript, Ruby, Python, Java, Go: a fold or loop whose accumulator is a
  pair holding arrays (`es.foldl (fun (s, out) e => …) (s, #[])`) copied an
  array on every push; it is now updated in place, as a structure's field
  is: a pair's components are places in the ownership analysis
  (Leanto/Own.lean). A closed lambda Lean hoists out of a loop
  (`fx.foldl (·.push ·) out`) is put back into the fold that uses it
  first, so it is analysed too. samples/Go's batch `run` over a pair went
  from a copy per push to in place (Fixtures/PairFold.lean,
  `perf.pairFold`; samples/Go F2). Functions returning a pair may now
  return owned arrays, so more callers update in place.
- Python: a closure made per element of a `map` and kept
  (`xs.map fun n => ⟨fun k => n + k⟩`) saw the last element, because the
  map was a comprehension, whose variable is one cell for all iterations:
  `(13, 13, 13)` for Lean's `[11, 12, 13]`. Such a map is now
  `map(lambda n: …, xs)` (Fixtures/CtorNames.lean, `addAll`).
- Python: a fold whose initial accumulator is a pair holding a fresh
  growable array (`(s, rt.own(()))`, from in-place pair accumulators)
  now casts it to the accumulator's type, as an empty initial value
  already was; `mypy --strict` typed the array `tuple[Never, ...]` and
  rejected the fold (Fixtures/PairFold.lean).
- Python: values host code builds are checked where they enter: a
  dataclass it constructs (`__post_init__`) and the arguments of a
  `@[leanto]` function, nested values included (tuple elements, options,
  pairs, map keys and values, the fields a generic type's arguments fix).
  A negative or `bool` `Nat`, an out-of-range `UInt`/`Fin`, an unknown enum
  tag or union class, a `str` with a lone surrogate, a broken invariant:
  each is `rt.InvalidValueError` (a `ValueError` and a `TypeError`) naming
  the path (`Order.items[1].qty`), never a wrong answer. A host `dict` is
  copied into a `PMap` at any depth, under type parameters too (it was
  copied only as a field or an argument). Fixtures/HostValues.lean;
  docs/guide.md, "Python: values the host makes".
- Python: importing generated code no longer raises the process's recursion
  limit; codecs and functions that can recurse raise it while they run and
  restore it when the last such call returns, in any thread. Recursion
  through a lambda or `List.map` no longer stops at C's recursion limit
  (callbacks are called from Python on those paths): 20,000 levels are
  tested, about 200,000 run.
- Python: the generated code and runtime pass `mypy --strict` (an `Option`
  of a union failed), checked by bin/test's py lane (mypy 2.4.1 in the dev
  image).
- Python: helper names no longer spell out compiler internals
  (`_private_init_data_list_impl_0_list_erase_tr_go` is `_list_erase_tr_go`;
  a specialisation made inside Lean's library is named after the function).
- Python: an array literal of functions (`#[fun _ => 100]`) is a tuple
  literal, typed by the annotation where it is bound, so pyright `--strict`
  no longer reports the lambda's parameter as unknown (it was built with
  `rt.array_push((), lambda x: 100)`; Fixtures/Batch14.lean).
- Ruby: values inside host values are checked: structure and union fields
  when host code builds them (`new`, `[]`, `with`), list elements, options,
  pairs, `Except`, maps, `Fin` bounds, `Vector` sizes, invariants, and the
  results of host functions; strings inside them are converted to UTF-8
  (audit/rb #8, #9; tests/rb/host/expect/Nested.lean). Generated code builds
  values with `lean_new`/`lean_with`, unchecked.
- Ruby: a loop whose closures capture its variable ran as a recursion and
  raised SystemStackError at about 10,000 iterations; it is a loop with a
  copy of the variable per iteration (audit/rb #7; expect/Loops.lean).
- Ruby: recursion through a lambda (over a nested inductive with
  `attach.map`) and the JSON codecs continue on a fresh Fiber's stack every
  25 levels: Lean's answer at 100,000 levels, decoding to `MAX_NESTING`
  (now 100,000), encoding at any depth (audit/rb #6, #18;
  expect/Deep.lean).
- Rust: an `Ord` coarser than `==` (`compare` by one field) broke Lean's
  ties field by field, so `sort` and `<` disagreed with Lean; such a type
  now has `lean_compare` and no `Ord` (Fixtures/LeanCompare.lean).
- Rust: dropping, `==`, `Ord`, `Hash`, `Debug`, `to_json` and `from_json`
  of a value a million levels deep no longer overflow the stack, and JSON
  decodes at any depth (was 512 levels) in time linear in its depth (was
  quadratic: every level built its path string) (Fixtures/DeepValues.lean).
- Rust: derived `BEq`/`Ord` on recursive and mutual types count as derived
  (a mutual `deriving BEq` gave no `PartialEq`).
- Rust: Lean docstrings of types, structure fields and constructors are
  rustdoc comments.
- Rust: `x.toNat < 65536` on a `UIntN` compares `u64`s
  (`u64::from(x) < 65536`); the generated `Nat::from(…) < 65536` failed
  `cargo clippy -D warnings` (`cmp_owned`) (Fixtures/UIntCompare.lean).
- Ruby: an argument or field check of a union or enum said "expected a
  Event"; it now picks the article as the codecs do ("expected an Event",
  `Leanto::Rt.article`).
- Rust: `m.insert k ((m.getD k d).push x)` copied the whole map on every
  call (the map was cloned before the argument that reads it ran), and
  `m.alter`/`m.modify` copied the value they update (an array inside a map
  never updated in place): both were O(n) per call where Lean is O(1).
  Arguments that read a method's receiver are now evaluated first (a
  `let`), so the map moves; `alter`/`modify` take the value out of a map
  nothing else holds and pass it to the function. New benchmarks
  `perf.mapGetDInsert`, `perf.mapAlterPush`, `perf.mapModifyPush`
  (Fixtures/MapUpdate.lean; samples/Rust friction 4, 5).
- TypeScript: a `let` bound to a list, option, pair or array literal that
  holds a structure update with a union field (`let ys := { x with st := .a }
  :: xs`) came out as an unannotated `const`, whose `tag` TypeScript widened
  to `string`, failing `tsc --strict` (TS2322). Such a `const` is now
  annotated with its type (Fixtures/ListLiteralUnion.lean).
- TypeScript: a map key with an extra property (a wider host object, legal
  by structural typing) is the same key, as Lean's `==` says, instead of a
  different one (TS audit #3); structure keys now cost about what `bigint`
  keys do (TS audit #18: 100k inserts + lookups 1.0–1.5×, was 4.6–8×).
- TypeScript: invalid host arguments (a `number` for a `Nat`, a negative
  `Nat`, `300n` for a `UInt8`, an unknown tag, a lone surrogate, a missing
  field) are named errors at the boundary, not wrong results (TS audit #15;
  Fixtures/HostBoundary.lean, tests/ts/hostboundary.test.ts).
- TypeScript: `assert.deepStrictEqual` (and `deepEqual`) called any two
  maps from generated code equal; they now compare entries.
  `JSON.stringify` of a map writes `[[key, value], …]` (a set: `[key, …]`)
  instead of `{}` (TS audit #6).

## [0.3.0] - 2026-12-05

### Breaking changes since 0.2

Regenerate your code and review the diff (see Versioning); these change
what host code sees:

- Maps and sets from generated code are persistent maps (`PMap`), not host
  maps: TypeScript `rt.HashMap<K, V>` (a branded `ReadonlyMap`; tsc rejects
  a host `new Map(...)` where one is expected), Python a `Mapping`, Ruby a
  frozen-`Hash`-like `PMap` (`to_h` gives a `Hash`), Java an unmodifiable
  `Map`. Host code that mutates them or checks for `Map`/`dict`/`Hash`
  breaks.
- JSON keys and union tags are Lean's own names in every language (`get?`,
  not `get_`; `δ`, not `d`), and duplicate keys are rejected: JSON stored by
  0.2 code for such fields does not decode.
- `USize` is a `UInt64` in every language: it wraps at 2^64, and its codec
  is `UInt64`'s.
- Ruby: method names keep `?` and `!` (`foo?` was `foo_`), `'` is
  `_prime`; Lean's library helpers moved from `::Lean` (`lean.rb`) to
  `<Module>::LeanLib` (`<module>/lean_lib.rb`).
- Go: a codec's `Dec` takes a `*rt.Path` (was a `string`); Lean's library
  functions moved from package `lean` to `internal/leanfn`; the runtime
  module is `github.com/jordw/leanto/runtime/go` (was `…/runtime/go/rt`).
- Rust: types with a hand-written `BEq`, `Ord`, `Hashable` or `Inhabited`
  call it from `PartialEq`, `Ord`, `Hash` and `Default` (they were derived
  field by field), or drop the trait; recursive types hold `Arc`s, not
  `Box`es; function values are `Arc<dyn Fn(…) + Send + Sync>`; a crate
  that uses `Nat`/`Int` no longer has a `bigint` feature.
- JSON decoders check what Lean's types promise (`Fin` bounds, `Vector`
  sizes, proof fields): JSON that 0.2 decoders accepted may now be a
  `DecodeError`, and a type whose invariant no decoder can check gets no
  codec (`leanto gen` stops with a located error unless `--no-codecs`).
- Java: lists leanto builds are read-only to host code (their mutators
  throw), and lists and maps from the host are copied where they enter.
- TypeScript: exported generic functions bound their type parameters
  `extends {}` (`lastOf<bigint | null>` no longer type-checks).
- Python: the generated package raises `ImportError` below Python 3.12.
- The runtimes moved to installable layouts (runtime/go/go.mod,
  runtime/py/leanto_rt/, runtime/rb/lib/leanto/runtime.rb) and are
  versioned: generated code checks its runtime is exactly its leanto
  version.

### Added

- docs/proofs.md: a short cookbook for proving business rules (the tactics
  most proofs need, reading `omega`'s counterexamples, `simp` against
  `simp only`, constants, and finding out whether a spec is false with
  `#eval` and `decide`), linked from the guide and the Proofs file
  `leanto init` writes.
- `leanto init` and `init.sh`: one command sets up leanto in an existing
  project, for people who have never used Lean.
  `curl -sSfL https://raw.githubusercontent.com/jordw/leanto/<tag>/init.sh | sh`
  installs elan if you agree (no sudo; `--yes`), writes
  `logic/lean-toolchain` and a `lakefile.toml` requiring leanto at the
  script's tag (`--ref`, `--leanto-path`), then runs `lake exe leanto init`,
  which detects the host's language (`package.json`, `Gemfile`,
  `pyproject.toml`, `go.mod`, `Cargo.toml`, `pom.xml`/`build.gradle`;
  `--lang`), writes an example module, a spec and its proof, adds
  `logic:gen`/`logic:check` to `package.json` (or `bin/logic`), marks the
  output `linguist-generated`, adds a CI workflow and a block for coding
  agents in `AGENTS.md` and `CLAUDE.md`, then builds, generates and runs
  `leanto check`. The TypeScript import style follows `tsconfig.json`.
  Idempotent: rerunning adds only what is missing and keeps files that
  differ unless `--force`. `leanto init` also works on its own (the release
  binary, or `lake exe leanto init` in a project requiring leanto).
  Templates are in `templates/`, embedded in the binary. `bin/test` runs it
  in fresh TypeScript, Ruby and Python projects (tests/init/run.sh).
- `leanto gen --to java --package <prefix>` puts every generated
  package under a prefix (`com.acme.billing`), the Lean library helpers
  (`<prefix>.lean.Lean`) and, with `--runtime file`, the runtime
  (`<prefix>.leanto.rt`) included. Two libraries generated separately used
  to ship the same `lean.Lean` and `leanto.rt` with different contents and
  break each other on one classpath (`NoSuchMethodError`); with different
  prefixes they share nothing (with `--runtime package`, only the versioned
  runtime jar). `tests/java/packages` runs two such libraries on one
  classpath in both runtime modes.
- TypeScript: `rt.uint(bits, n)` and `rt.str(s)` for app input, beside
  `rt.nat` and `rt.int`: an out-of-range `UInt8`…`UInt64` or a string with
  a lone surrogate throws a `RangeError` at the boundary instead of flowing
  into generated code, which trusts its arguments (TS audit #15, partly).
- TypeScript: `rt.mapEquals`, `rt.valueEquals` and `rt.toMap`, to compare
  maps from generated code in host tests: `assert.deepStrictEqual` says any
  two such maps are equal (docs/typescript.md) (TS audit #6).
- Tree recursion over a recursive type (`l.size + r.size`) and mutual
  recursion (`isEven`/`isOdd`, evaluators over `mutual` types) no longer
  use the host's stack past a depth of 200: deeper calls run as a loop
  with explicit stacks (Leanto/Machine.lean), so a tree 100,000 deep works
  in every language; shallow calls cost what they did. Mutual tail calls
  are a loop. Each function of such a group gets two private helpers,
  `f.rec` and `f.loop` (`f_rec`, `f_loop`, …).
- Ruby: `sig/*.rbs`, RBS signatures of every generated module (structures
  as `Data` classes, enums as symbol unions, unions as modules their
  constructor classes include, functions and codecs) and of the runtime;
  `bin/test` validates them and runs the Ruby tests under RBS's runtime type
  checker. `leanto gen --to rb --rb-namespace A::B` nests the output in a
  host module. Union constructor classes include the union's module
  (`v.is_a?(Shape)`). `PMap` has `to_json`, `each_pair`, `dig`,
  `transform_values`, `filter_map` and Hash-returning `select`/`reject`.
  Benchmark `perf.mapGetPresent`. tests/rb/host: a host project whose
  names collide with Ruby's (audit/rb/REPORT.md).
- Proofs/Impl.lean: most of the `Leanto.Impl` definitions Lower uses in
  place of a library string function are proved equal to it (compare,
  `isNat`/`toNat?`/`isInt`/`toInt?`, `startsWith`/`endsWith`, `take`/`drop`,
  the predicate and `Char` pattern functions, `trimAscii`, `split`, and the
  `String` position functions); the rest are listed in docs/design.md §3.6
  as checked by conformance vectors only.
- String positions: `String.Pos`, `String.Slice.Pos` and `String.Pos.Raw`
  are UTF-8 byte offsets (a `Nat`) in every language, with Lean's results
  on any offset, mid-character and past the end included: `startPos`,
  `endPos`, `get`, `get?`, `next`, `prev`, `pos?`, `extract`,
  `sliceFrom`/`sliceTo`/`slice?`, comparisons, `Pos.Raw` arithmetic;
  `find?`, `find`, `revFind?` and `Pos.find` with a `Char`, predicate or
  string pattern; `split` and `splitInclusive` as a list (`.toList`,
  `.toArray`); the legacy `String.Iterator`, `splitToList` and
  `Substring.Raw`. Eight new runtime primitives (`string_get`,
  `string_find`, …): Go, Rust and Ruby use the string's own bytes,
  TypeScript, Java and Python a UTF-8 copy kept for the 4 strings used
  last. Other uses of Lean's iterators (`for` over `s.split p`,
  `s.positions`) and a slice's underlying string and bounds are rejected
  with located errors. Benchmarks `perf.posWalk`, `posFields`, `posFresh`.
- `proposals/`: proposed specs, kept proved by bin/test and the build until
  a person moves them into the human-owned `Specs/`.
- Specs: `Spec.stableAgreement` (Specs/Paxos.lean, proved in
  Proofs/PaxosStable.lean): once any Paxos node has chosen a value, no node
  ever chooses a different one, at any later point of any execution.
  `Spec.electionSafetyUnderKit` (Specs/Raft.lean, proved in
  Proofs/RaftKit.lean): election safety under every fault set no weaker than
  the Raft kit's declaration; the kit's environment relation (`World`,
  `EnvStep`, `EnvReachable`) moved from Examples/RaftEnv.lean into the spec.
  apps/refund has `Specs/Refund.lean` (`providerCallsIdempotent`,
  `providerCallsBounded`), checked by `#leanto_check_specs`.
- The TypeScript runtime as an npm package, `@leanto/runtime`, at
  leanto's own version: `leanto gen --to ts --ts-runtime package` imports
  it instead of writing `runtime.ts`, so several generated trees (or
  projects) share one runtime and its `rt.DecodeError` and maps. Every
  generated file that imports it calls `rt.requireVersion("<version>")`: a
  runtime of another version fails `tsc` and throws when the code is
  loaded. `--ts-runtime file` (writing `runtime.ts`) stays the default.
  `bin/release` packs `dist/leanto-runtime-<version>.tgz`; the release
  workflow attaches it to the release and publishes it to npm when the
  repository has the secret `NPM_TOKEN`. Not published yet.
- The TypeScript runtime exports `VERSION` and `requireVersion` (also in
  the `runtime.ts` file mode).
- `leanto explore`: bounded exhaustive exploration of your own state
  machines. Write a `Leanto.Explore.Spec` (initial states, enabled
  actions, step, and `.invariant`, `.transition` and `.reachable`
  properties), tag it `@[leanto_explore]`, and `lake exe leanto explore
  <Module> [<model>]` checks every property within the bounds and prints
  the shortest run that breaks one, one changed field per line. A
  configuration structure's `Nat` fields become command-line bounds
  (`--orders 3`). Also `violates`, `witness`, `differ`, `scenario`,
  `--timeout`, symmetry reduction (`canon`, `--no-symmetry`), and
  `Leanto.Explore.Cli.main leanto_explore_models%` for a compiled explorer
  (about 30 times faster). See docs/guide.md, "Exploring your own state
  machines".
- Assumption kits, prototyped on Raft (docs/assumptions.md): the
  environment faults the Raft spec allows as a Lean value
  (`Examples.RaftKit.Faults.spec`), proved equal to the spec's model and
  carrying election safety to every stronger fault set
  (`Proofs/RaftKit.lean`); `leanto-kit raft report` (dev package) shows
  the shortest run breaking a safety property once each forbidden fault is
  allowed; a generated host monitor (`Audit`) and a TypeScript
  conformance harness (tests/ts/raftkit) that audits a host's network and
  storage against the declaration.
- Workflows with effects (docs/workflows.md): `Leanto.Step` (`await state
  request` / `done result`) and `Leanto.Workflow` (`start`, `resume`) in
  Leanto/Workflow.lean. A workflow is a pure state machine; the host
  performs each request and resumes it with the response. In Lean:
  `Workflow.steps`/`requests` (the run for a list of responses, for specs
  over every response sequence), `steps_invariant` and
  `countP_stepsFrom_le` (the lemmas such proofs need), `Workflow.trace`
  (vectors in the format hosts record).
- `leanto replay <trace.json>... [--workflow <Name>] [--module <Module>]`:
  runs traces a host recorded through the Lean workflow they name and
  reports the first step where the host's step differs from the model's,
  with the response that led there and the JSON paths that differ (exit 1),
  or that every trace agrees (exit 0). A file may hold an array of traces.
- TypeScript: for an `@[leanto]` definition of type `Leanto.Workflow`, the
  codec module exports `<name>Recorder()`, the workflow's `start` and
  `resume` recording every step and response as a trace; the runtime gains
  `rt.Step`, `rt.WorkflowRecorder` and `rt.Trace`.
- `Leanto.DecodeJson` (Leanto/JsonDecode.lean, `deriving Leanto.DecodeJson`):
  reads the JSON encoding back into Lean values, as strictly as the
  generated decoders and with their error messages.
- apps/refund: a refund workflow (database, payment provider over HTTP with
  retries and backoff, timer, email) run end to end by TypeScript, Ruby and
  Python hosts, with proofs over every response sequence, 51 Lean-computed
  trace vectors and `leanto replay` of the hosts' traces, run by `bin/test`.
- docs/agents.md: a `CLAUDE.md` snippet for repositories that use leanto
  (edit the Lean, not the generated code; specs are human-owned; `leanto
  check`, `summary` and `replay`).
- Every runtime installable straight from the GitHub repository at the
  release tag, with no registry account: `leanto gen --runtime
  file|package` for every `--to` (`--ts-runtime` stays as another name for
  TypeScript). With `package` no runtime is written and the code imports the
  installed one: the Go module `github.com/jordw/leanto/runtime/go` (tag
  `runtime/go/v<version>`, required by the generated `go.mod`), the Rust
  crate `leanto-rt` (a Cargo git dependency written into the generated
  `Cargo.toml`, its `bigint` feature forwarded), the Python package
  `leanto_rt` (`pip install "leanto-runtime @
  git+https://github.com/jordw/leanto@v<version>#subdirectory=runtime/py"`,
  with `py.typed`), the Ruby gem `leanto-runtime` (Bundler `git:` with
  `glob: "runtime/rb/*.gemspec"`, `require "leanto/runtime"`), the Java jar
  `com.github.jordw.leanto:leanto-runtime` built by JitPack (`jitpack.yml`;
  the runtime targets Java 21), and the TypeScript tarball attached to the
  GitHub release. Generated code checks the runtime is exactly its leanto
  version: a compile error in Go, Rust and Java (`rt.Version_<v>`,
  `rt::VERSION_<v>`, `Rt.VERSION_<v>`), pyright and an `ImportError` in
  Python, a `LoadError` in Ruby. Every runtime's version is checked against
  leanto's when leanto builds. `tests/runtimes` installs each one with its
  own tool from a local copy of the repository at GitHub's layout and tags,
  with no network, and runs two generated trees on it. From this release on
  (the tag `v0.2.0` predates the layout); docs/guide.md, "Install the
  runtime".
- The release workflow pushes the Go runtime module's tag
  `runtime/go/v<version>` and publishes `@leanto/runtime` to npm with
  provenance (`--provenance`, `id-token: write`).
- docs/costs.md: what every primitive and printer pattern costs in Lean
  and in each language, marking where a language is asymptotically worse.
  `bin/test` fails when a primitive has no row; `bin/test --perf` times 28
  scaling benchmarks (Fixtures/Perf.lean) in Lean and every language and
  fails when how their time grows disagrees with the table.
- `for` loops over an `Array` (with `break`, `continue`, early `return` and
  `throw`, nested): Lean compiles them to a loop over a `USize` index,
  which leanto reads as a `Nat`. `for x in arr[a:b]` (a `Subarray`) is
  still rejected, with an error that suggests `arr.extract a b`.
- Generic code used at an `Option` type in TypeScript, Ruby and Python:
  calling your own generic function with an `Option` or `Unit` type
  argument (`lastOf` on a `List (Option Nat)`, and `lastOf (α := Option β)`
  inside generic code over `β`), and structures with a field `Option α` at
  `α := Option _`. leanto generates a copy of the function or type at the
  argument's shape, keeping its non-`Option` part as a type parameter
  (`lastOf_at_OptionT<T>`, `Holder_at_OptionT<T>`), in which `some none` is
  boxed like any nested `Option`. `Holder (Option Nat)` is
  `Holder_at_OptionT<bigint>` in TypeScript (`Holder_at_OptionT<BigInteger>`
  in Java, …), whether concrete or generic code builds it. A function that
  calls itself at a deeper `Option` (polymorphic recursion) is rejected
  with an error at the call.
- A weekly workflow (`slow.yml`) runs the scaling benchmarks (`bin/test
  --perf`) and the corpus (`bin/corpus`, informational: its report is
  kept as an artifact).
- Go: `leanto gen --to go --no-go-mod` writes no `go.mod`, for output inside the
  host's own module.

### Changed

- TypeScript: a `@[leanto]` function checks its `Nat` and `UInt8`…`UInt64`
  arguments on entry, and those fields of a structure argument, with
  `rt.nat`/`rt.uint` (which take an optional name for the message): a
  negative or out-of-range `bigint` throws a `RangeError` naming it
  (`leanto: discount: expected a natural number, got -500`) instead of
  giving a result Lean cannot (a total above its subtotal). Numbers inside
  lists and other containers are not checked (docs/typescript.md).
- `partial def` is reported while Lean elaborates the file (in the editor,
  failing `lake build`), as `Float` and the rest are, instead of only by
  `leanto gen`; the message suggests structural recursion,
  `termination_by`/`decreasing_by`, or a fuel parameter.
- `leanto init`: package.json's `logic:gen`/`logic:check` and `bin/logic`
  find `lake` in `~/.elan/bin` when it is not on PATH (a shell opened before
  init.sh installed elan); init.sh then says to open a new terminal or run
  `. ~/.elan/env`. Its "Next:" hint gives the import path relative to the
  importing file (`./logic/Logic.js` from `src/index.ts`).
- Rust: a field is moved out of a variable while another of its fields is
  still to be read (a partial move), instead of cloned: a field of a field
  updated in a loop (`{ o with inner := { o.inner with … } }`) is O(1) per
  step instead of copying it.
- Rust: a `String` parameter that a crate-internal function only reads is
  `&str` (audit/rs R16), so the generated code no longer clones a string to
  pass it. Public (`@[leanto]`) functions keep taking `String`. The
  `Option` and panicking string position functions (`p.get?`, `p.next?`,
  `s.pos? off`, …) are O(1) per call instead of copying the string.
- Rust: function values are `Arc<dyn Fn(…) + Send + Sync>` and codecs are
  `Send + Sync`, so structures with function fields and codecs can cross
  threads; the codecs of types without parameters are built once. A generic
  function that builds or takes a closure requires `Send + Sync` of its type
  parameters.
- Rust: `Nat53`/`Int53` arithmetic on host values past 2^53 − 1 saturates
  (as `Nat53.ofNat`/`Int53.ofInt`) instead of overflowing; `-x`,
  `toInt53` and `toNat53` call runtime functions.
- Rust: a string search from an offset that is not a valid position
  (mid-character, past the end) returns `None`, as Lean's search from a
  `String.Pos.Raw` does, instead of panicking.
- `leanto-explore` (leanto's own Paxos and Raft models) is built on the
  same API: the models are `@[leanto_explore]` declarations, the default
  query is `check`, and the JSON form gains `timedOut`, `timeoutMs` and
  per-step `reached`. Scenarios show reachable properties as "reached" or
  "not reached" instead of "FAILS".
- Ruby, from the audit of the Ruby backend (audit/rb/REPORT.md), each a
  wrong result, crash or load failure before:
  - generated code names `::Leanto::Rt`, `::String`, `::Array` and other
    modules absolutely, so a Lean type `Leanto` or a module `X.String` no
    longer shadows them (#2);
  - two generated trees load into one process: an identical `runtime.rb`
    is skipped, a different one raises LoadError, and Lean's library
    helpers moved from a global `::Lean` (`lean.rb`) to
    `<Module>::LeanLib` (`<module>/lean_lib.rb`) (#3);
  - `m[k]` with a membership proof no longer copies the map (#4);
  - literals print flat (`[a, b, *xs]`) and constants are computed once and
    frozen (#5);
  - deep JSON gives `DecodeError` (nesting limit 10,000, and Ruby's stack)
    and `EncodeError`, not SystemStackError (#6);
  - an exhaustive `case` raises ArgumentError for a value that is none of
    its constructors; `@[leanto]` functions check numeric arguments and
    codecs what they encode (#8);
  - `String`/`Char` arguments in another encoding are converted to UTF-8,
    invalid bytes rejected (#9);
  - method names keep `?` and `!`, `'` is `_prime`, and clashing names are
    numbered in a fixed order with a warning, so adding a function never
    takes an exported function's name (#11): `foo?` was `foo_`;
  - functions named like Ruby's module hooks (`singleton_method_added`,
    `method_missing`, …) are escaped (#12);
  - a root module named like a Ruby core module is refused (#13);
  - `getD` takes a map's lock once (#14); decoders reject duplicate keys,
    comments and `{"ok", "error"}` together (#15); compound field codecs
    are built once (#16); constants and codecs work in non-main Ractors
    (#17); the runtime gem ships its RBS (#20).
- Python: list literals print as tuple literals; generated code passes
  `mypy --strict` but for one mypy limitation (docs/limitations.md); the
  generated package raises a clear `ImportError` below Python 3.12; PMap
  reads skip the lock (3-6x faster) and codecs call nested codecs directly.
- The runtime manifests say MIT (as LICENSE does), not Apache-2.0, and
  moved to installable layouts: runtime/go/go.mod (module
  `github.com/jordw/leanto/runtime/go`, was `…/runtime/go/rt`),
  runtime/py/leanto_rt/ (a package), runtime/rb/lib/leanto/runtime.rb. The
  files written next to generated code are unchanged apart from the new
  version constants.
- The dev image has setuptools (pip builds the Python runtime offline).
- Maps and sets update in place in TypeScript, Python, Ruby, Java and Go,
  as in Lean and Rust: 16,000 inserts take milliseconds instead of seconds
  (13 s in TypeScript, 17 s in Go). An update still leaves the old map
  unchanged; the runtimes keep versions (docs/design.md §3.4). Host code
  now receives a `PMap` (TypeScript: a `ReadonlyMap`; Python: a `Mapping`;
  Ruby: reads like a frozen `Hash`, `to_h` gives one; Java: an unmodifiable
  `Map`) instead of a plain host map. This breaks host code that mutates a
  map it got from generated code, or checks that it is a `Map`/`dict`/`Hash`.
- Arrays and lists grown in a loop or a `foldl` update in place in
  TypeScript, Ruby, Java and Go, and so do arrays held in structure fields
  (at any depth) and states threaded through step functions
  (`s := step s e`, `{ s with log := s.log.push e }`) when the old value is
  not used afterwards (`Leanto/Own.lean`, an ownership analysis across
  calls). 16,000 steps of a state machine that pushes onto its state took
  quadratic time; now 0.4 to 10 ms. Functions tagged `@[leanto]` never
  update what host code passes them; internal calls that own their
  argument call a hidden variant (`step_owned`), so generated files may
  gain such functions.
- Arrays update in place in Python too, with the same ownership analysis
  as TypeScript, Ruby, Java and Go (`Leanto/Own.lean`, "Python"): an array
  only one place holds is a private list (`rt.Owned`), typed as the tuple
  it stands for, and is made a tuple again wherever other code can see it
  (`rt.freeze`, `rt.freeze_fields`, once). Public types are unchanged
  (`tuple[T, ...]`), host code only ever receives tuples, and an `Owned`
  list raises if it is ever compared. 16,000 pushes onto a state's field
  in a loop: 0.49 s → 14 ms; 16,000 `set!`s through a step function:
  1.1 s → 19 ms. Generated Python gains owned variants (`_step_st_owned`),
  `rt.own` copies on entry to loops and freezes where ownership ends.
- Lists built with `::` are linear in every language: a loop or fold that
  conses onto its accumulator, and a recursion that conses onto its own
  result (`f (x :: xs) = g x :: f xs`), keep the list reversed in an array
  of their own and push onto it. 16,000 conses took 0.3 s in TypeScript and
  Python and 2 s in Go; now about a millisecond.
- Strings built with `push` or `++` in a loop or a fold use a builder in
  Java, Go, Ruby and Python (`StringBuilder`, `strings.Builder`, a mutable
  `String`, a list of pieces): 256,000 pushes took 0.6 to 2 s, now 10 to 30
  ms.
- `#[].size` and `[].length` of an empty literal compile in Rust, and
  `[].isEmpty` in Go (they were compile errors).
- The private helper Lean's compiler specialises for a loop over a library
  type is named without its module path (`mergeEntries_LegacyRangeForInLoop`
  instead of `mergeEntries_InitDataRangeBasic0StdLegacyRangeForInLoop`).
- Fewer of Lean's library functions in the generated `Lean` module. A
  library function whose body is a single expression (`Char.isDigit`, `bne`,
  `Nat.cast`, most of the string slicing helpers) is now
  written out where it is called, and a few more are primitives in every
  language: `Int.repr`, `String.intercalate`, `List.getD`, and `Ordering.isLT`
  and its siblings. `x != y` on numbers and strings is now `x !== y` (or the
  language's own form) instead of a call through an equality dictionary. In
  the billing app, the TypeScript and Ruby `Lean` modules shrink from 105 and
  108 lines to 9 (two interfaces); across the test suite's generated code,
  the `Lean` module goes from 126 functions to 61 (TypeScript 1131 lines to
  725, Ruby 1121 to 727, Python 1044 to 660, Rust 1020 to 656, Java 1156 to
  769, Go 1131 to 710), with a new conformance case covering the helpers.
- TypeScript: a generated map or set type is `rt.HashMap<K, V>`, a
  `ReadonlyMap` with a type-only brand that only generated code and
  `rt.mapOf`/`rt.mapOfList`/`rt.setOfList` produce, so tsc rejects a host
  `new Map(...)`: with structure or pair keys a host `Map` compares keys by
  identity and lookups silently missed. Lookups with an object key on a
  host `Map` passed past the brand throw a `TypeError` (TS audit #3).
- TypeScript: exported generic functions bound their type parameters
  `extends {}`, so tsc rejects `lastOf<bigint | null>` and
  `lastOf<undefined>`, which changed what `Option` means inside (TS audit
  #12).
- Generated Java targets Java 21 (the oldest LTS with record patterns)
  instead of 25: an unused component of a record pattern is a named
  variable (`var unused`), not Java 22's `_`. bin/test and the runtime's
  `pom.xml` compile with `--release 21`.
- Go: Lean's library functions are generated into `internal/leanfn` (they were
  exported from package `lean`, owned variants that update their argument
  in place among them); package `lean` keeps the library's types.
- Go: a codec's `Dec` takes a `*rt.Path` (was a `string`): hand-written codecs
  must change their signature. `Codec.DecodeJSON` still takes a string.
- Go: `HashMap.Equal` and `rt.MapEqual` compare entries (`==` compares
  versions, now documented).

### Fixed

- Java: a Lean type or module named like a JDK type the generated code
  uses by its simple name (a game's `Character`, a `Long`, a module
  `….String`) no longer breaks compilation: boxed `Long`/`Boolean`/`Integer`,
  `Character.toString`, `String.join`, `Long.compareUnsigned`,
  `Integer.toUnsignedLong`, `Math.max`/`min`, `new StringBuilder` and the
  codecs' `String` are written `java.lang.…` where such a name hides them,
  as the other JDK and runtime types already were
  (`Fixtures/JavaNames/Types.lean`, `Fixtures/JavaNames/String.lean`).
- Java: constructors, enum constants and fields named like a type the
  generated code uses no longer break compilation. A constructor `string`,
  `list`, `pair`, `map`, `result`, `codecs`… is a record nested in its sealed
  interface, which hid `java.lang.String`, `java.util.List`,
  `leanto.rt.Pair`… inside that body; the known case, `Response.payment`
  holding a `Payment`, gave `record Payment(Payment p)`. Inside such a body
  the printer now writes those types qualified (`java.lang.String`,
  `Shadow.Payment`), and so it does for a module class named like a JDK type
  in the same package (`Fixtures/JavaNames/Ctors.lean`).
- Java: a type named like a type parameter (`A`, `B`, `T`…; Lean's `α`
  prints as `A`) is no longer hidden by a generic function's or type's own
  parameter: that parameter is renamed (`A_`).
- Java: a function named like one of `Object`'s methods (`hashCode`,
  `toString`, `wait`, `equals`…) compiles: it is exported as `hashCode_()`,
  as fields of those names already were.
- Java: a structure field named `CODEC` no longer clashes with the record's
  static codec field: the component is `CODEC_()` (its JSON key stays
  `"CODEC"`).
- Java: a string literal containing `leanto.rt.Fn` no longer makes
  `leanto gen` print a `PANIC … Nat expected` backtrace, or write an unused
  `leanto/rt/Fn9.java` for `"leanto.rt.Fn9"`.
- A `Std.HashMap` or `HashSet` whose key type has a hand-written `BEq`
  that is not equality by value (`a.s.length == b.s.length`) gave wrong
  results in every language when the table only lived in a local, built
  from `∅`, `{}` or `emptyWithCapacity`: the generated maps compared keys
  field by field and ignored the instance (`ciMap "Ab" "aB"` was `none`,
  `some 1` in Lean). Such tables are now rejected with a located error
  naming the operation and the instance, whatever form the instance takes
  (a constant, a local `let`, a derived instance on a structure with such a
  field), as they already were in a signature or through `ofList`.
- JSON decoders accepted values Lean's types exclude, in all six languages: a `Fin 3` of `7`, a `Vector Nat 3` of one element, a
  structure whose proof field is false (`pos : n > 0` with `n = 0`). Code
  proved safe for every such value then crashed (Java:
  `IndexOutOfBoundsException` in `t.cells[t.cursor]`) or returned results
  Lean cannot. Decoders now check `Fin` bounds, `Vector` sizes and each
  proof field (`decide` of it, generated as a hidden `T.<field>_ok`
  function), with a `DecodeError` at the JSON path; valid JSON is
  unchanged. A type whose invariant no decoder can check (not decidable,
  or a bound leanto cannot compute) gets no codec: `leanto gen` reports a
  located error unless `--no-codecs`. Generated code gains the
  runtimes' `finCodec`/`vectorCodec` (each language's spelling) and, for
  types with proof fields, the `_ok` functions (docs/limitations.md, "JSON
  codecs"). `Leanto.EncodeJson` encodes `Fin`, `Vector` and subtypes.
- Java: values crossing the boundary with host code.
  A `@[leanto]` function's result could be a view of the host's list
  (`xs.take 3`, `xs.extract`; a later host change threw
  `ConcurrentModificationException`), a function or record kept the host's
  own `ArrayList`/`HashMap` (a later host change broke an invariant a smart
  constructor had checked), an array built in place was returned as a
  mutable `ArrayList`, and a host `LinkedList` made index loops quadratic.
  Exported functions and generated records now keep a list or map only if
  leanto built it or it is an immutable JDK one, and copy anything else
  (into a random-access list) at any depth of lists, maps, `Option`s,
  pairs and `Except`; every list leanto builds is read-only to host code
  (`Rt.Frozen`, `Rt.Owned`; their mutators throw), and decoded maps are
  leanto maps. A list leanto built crosses back in without a copy.
- Decoding a long `Nat` or `Int` was quadratic in Java (24 s for a
  million digits), Rust (25 s: its JSON string scan re-checked the rest of
  the input for every character, which made any long string quadratic) and
  Go (1.3 s), and failed in Python past 4,300 digits with `ValueError`
  (Python 3.11+'s limit on `int`/`str` conversions), in `toString` too.
  Java, Go and Rust now split long digit strings (`hi * 10^k + lo`), Python
  converts in chunks below the limit (`rt.int_of_digits`, `rt.int_str`,
  which `Nat.repr` now prints as), and Rust scans a string's characters in
  runs. A million digits decode in 0.2 to 0.9 s everywhere. A `UIntN` of
  more than 20 digits is out of range without being converted.
- Java decoded a lone surrogate written raw in the JSON text (not as
  a `\u` escape) as `?`, since `getBytes(UTF_8)` replaces it; it is now kept,
  so the `String` and `Char` decoders reject it as they do an escaped one
  (`$[1]: a string with a lone surrogate is not a Lean String`). Go likewise
  turned bytes that are not UTF-8 into U+FFFD: a surrogate in UTF-8's form
  is now rejected the same way, other bytes are `not JSON: invalid UTF-8`.
- JSON nested more than 512 arrays and objects deep is a `DecodeError`
  (`$: nested too deeply (more than 512 arrays and objects)`) in Java and
  Rust (`rt::MAX_JSON_DEPTH`), where it overflowed the stack (Java `StackOverflowError`, Rust
  abort) somewhere between 2,000 and 10,000 levels; both count in their
  parser. (TypeScript, Go, Python and Ruby, fixed by their own audits,
  accept deeper values: any depth, 100,000, about 35,000 and 10,000
  levels.)
- `leanto check` and `leanto summary` accept paths: `Specs/`,
  `./Specs/Money.lean` and `Specs/Money` used to fail ("import failed,
  trying to import module with anonymous name").
- Python (audit/py/REPORT.md): a module that is also a package is imported correctly under an
  alias (was `from pkg import __init__`); a type parameter named like a
  class is renamed (`A_`); deep JSON decodes (iterative fallback past
  `json`'s C recursion), and hostile nesting is a `DecodeError`, never a
  `RecursionError`; decoders no longer use memory quadratic in the depth;
  codecs never lower the process's recursion limit (a race between
  threads); host `dict`s are copied where they enter and decoded maps are
  read-only; enum constants in list literals pass pyright; a value outside
  an enum or union raises `TypeError` instead of returning `None`;
  encoding a lone surrogate raises `ValueError`; `==`/`hash`/`repr` of
  deep recursive values; the runtime's UTF-8 cache under threads; tree
  and mutual recursion past 1000 levels (audit/fuzz FZ-09: the runtime
  raises the recursion limit when imported).
- Go, Rust: generic functions over a generic inductive compile (`Tree.toList`: Go
  said `cannot infer A`): a union's marker method takes its type
  parameters (`isTree(A)`), and a type parameter seen only through `none`
  or an empty collection is instantiated at `rt.Unit` (Go) or `()` (Rust,
  which failed the same way). New conformance case `generic.tree`.
- Go: JSON nested deeper than `rt.MaxJSONDepth` (100,000) is a `DecodeError`;
  1.5 MB of `[` used to end the process (a fatal stack overflow).
- Go: decoding deeply nested JSON is linear: decoders build a value's
  JSON path only when decoding fails (it was O(depth²) in time and memory:
  440 KB took 2.9 GB).
- Go encoders reject what is no Lean value (a `nil` union, an enum
  conversion naming no constructor, a rune that is no scalar value,
  invalid UTF-8) with an `*rt.InvalidValueError` instead of writing text
  that is not JSON; `Codec.TryEncode` returns it. A match meeting such a
  value panics with it, naming the Lean type and the value, instead of
  `rt.ErrUnreachable`, and a match with a wildcard no longer sends it to
  the wildcard's arm.
- Go names: a private helper named `init` or `main` (`init_`), a helper
  named like an imported package, a module ending in `.Main` (was `package
  main`), a top-level module `Rt` (was written into the runtime's `rt/`)
  all compile now.
- Go: `encoding/json` on `rt.Nat` and `rt.Int` writes what the codecs write;
  on `rt.Option`, `rt.Except` and `rt.HashMap` it returns an error (it
  wrote `{}` and read back zero values without one).
- Go: `rt.StackPop` clears the slot it pops (it kept the value alive).
- TypeScript: `String.find`/`find?`/`Pos.find` with a string pattern is
  linear on non-ASCII text (the host's `indexOf`); it compared the pattern
  at every byte offset, 2.3 s at 80 KB (TS audit #4).
- TypeScript: a map version the host keeps no longer keeps every later
  update of the map (+36 MB per 100,000 updates of a 10-key map); it holds
  O(n) (TS audit #5).
- TypeScript: the UTF-8 copies of strings whose positions were read are
  dropped once the host's synchronous code is done, instead of staying
  held by the runtime module (~200 MB after four searches in 20 MB
  strings); `TextEncoder`/`TextDecoder` are made on first use, not at
  import (TS audit #13).
- TypeScript: a bundler drops the runtime's map code (`PMap`, `ValueMap`)
  from a program that uses no map: the `console.log` hook is installed on
  the first map made instead of being a computed method name (TS audit #16).
- TypeScript codecs: `UInt8`…`UInt64` reject a string with more digits than
  the type's bound before parsing it (a 10^6-digit string took 350 ms and
  was echoed in full in the error), and a union's `tag` must be the
  object's own property, as fields already were (TS audit #17).
- A function value applied to fewer arguments than it takes (`xs.filter
  (f k)`, and Lean's own `List.eraseDups`, which crashed on every type) is
  a lambda over the missing ones in every language; applied to more, a call
  of the call (TS audit #1).
- TypeScript: declarations named like the JavaScript globals generated code
  calls (`String`, `BigInt`, `Number`, `Math`, …) get a `_` instead of
  shadowing them (TS audit #8).
- Types whose identifiers collide (`P₁` and `P₂` are both `P_`) are
  numbered (`P_`, `P_2`) in TypeScript, Ruby, Python and Java, as functions
  were (Ruby silently replaced one class by the other); type parameters that
  print alike (`{a A}`) or like a type they see (`t` beside a structure
  `T`) are renamed in every language (TS audit #11).
- TypeScript: no unreachable `break;` after a loop (TS7027 with
  `allowUnreachableCode: false`); tests/ts now type-checks with the
  audit's strictest settings (TS audit #14).
- A parameter whose Lean name starts with a character that is not a letter
  or digit (`η`) no longer collides with another once the backends prefix
  unused ones with `_` (a duplicate parameter in TypeScript, the wrong
  argument silently in Ruby).
- TypeScript: a pair's unused half in `fun (k, _) => …` is not declared
  (TS6133); a recursion through `Option.map` types its loop temporary
  (TS7022); a `BEq` instance shared between `!=` and `HashMap.insert` no
  longer reaches the insert as an argument (`rt.map_insert(inst, …)`); a
  `const` of a list of enum values is annotated (TS2322).
- TypeScript runtime: `HashMap.union` with a plain map of object keys keys
  them by value; `all`/`any` and set equality stop at the first answer
  without copying the map first.
- TypeScript codecs: values nested deeper than the JavaScript call stack
  round-trip. A `Chain`/`Tree` 100,000 deep, which Lean encodes, used to fail
  with `RangeError: Maximum call stack size exceeded` (decode at ~4,000
  levels, encode at ~9,000). The outermost `encode`/`decode` now falls back to
  an explicit work stack (generated `encodeSteps`/`decodeSteps`), and
  `rt.stringifyJson` writes JSON at any depth (Node 24's `JSON.stringify`
  overflows at 100,000). A stack overflow that remains (a hand-written codec
  that recurses) is `rt.DecodeError` (`"$: nested too deeply"`), not a
  `RangeError`. Generated codecs use `rt.uint8Codec`…`rt.uint64Codec`
  instead of calling `rt.uintCodec(b)` per value, and `rt.listCodec(c)` and
  the other combinators return one codec per argument (TS audit #9, #17).
- `USize` is a `UInt64` in every language, as in Lean on a 64-bit platform
  (the only kind leanto supports): its arithmetic wraps at 2^64 (`(1 :
  USize) + (2^64 - 1)` was `2^64`, now `0`), `USize.ofNat` wraps, the
  conversions to and from `UInt8`…`UInt64` work, and a `USize` field's
  codec is `UInt64`'s (below 2^64). The index of a `for` loop over an
  array stays a `Nat`: loops generate the same code (TS audit #7).
- Rust: `arr.set! i x` (and `eraseIdx!`, a field's `set!`)
  in a loop no longer copies the whole array: a bounds check or size read
  before the update no longer keeps it from moving.
- Rust: values of recursive types are held in `Arc`s instead of
  `Box`es, so using a subtree twice no longer copies it.
- Rust, Go, Java: `UIntN` literals in lists, arrays, maps, generic
  calls and mapped lists compile (they printed as `Nat`).
- Rust: a loop whose body builds a closure over the loop's variables
  runs as a loop (it was a recursion that overflowed the stack at 100,000
  iterations).
- All languages: `Array.modify` inside a loop no longer stores `()`
  in the array (a compile error in Rust).
- Rust: `o.getD []` prints `unwrap_or_default()`, as clippy asks.
- Rust: three ordinary `Option`/`Except` shapes no longer
  fail `cargo clippy -D warnings`.
- Rust: a type parameter no longer shadows a type of the crate with the same
  name (`α` next to `structure A`).
- Rust: doc comments carry the Lean docstring and the erased
  preconditions of each `@[leanto]` function.
- Rust: `Array.modify` cloned the element before calling `f` while the
  array still held it, so updating an array element of an array of arrays
  (`xs.modify i (·.push x)`) copied that element every time. It is now
  taken out first and updated in place when unshared.
- Rust: a JSON decoding error named a whole number past 2^53 through
  `i64`, so `1e20` was "the number 9223372036854775807" and `2^60` kept
  all its digits; it is now written as JavaScript's `String(number)`
  writes it (`100000000000000000000`, `1152921504606847000`), as the other
  runtimes' messages do.
- Rust: a generic function comparing values of a type built from its type
  parameter (`[BEq α]` code calling `xs.contains (some x)` on
  `List (Option α)`) did not compile (E0277: `A` cannot be sent between
  threads safely): it builds the `Option α` instance, a closure, whose
  builder needs `α: Send + Sync + 'static`. A generic function calling one
  that needs that bound now has it too (Fixtures/GenericOption.lean,
  `generic.hasSome`).
- Rust: a type holding itself through a generic structure that keeps its
  parameter inline in another one (`Held` in `Hold Held`, with
  `structure Hold (α) where w : Wrap α`) was not boxed: rustc E0072,
  recursive type without indirection. Parameters held inline are now
  followed through named types (Fixtures/Trees.lean, `trees.held`).
- Rust: a crate that used string positions but never named `Nat` or `Int`
  (`s.endPos.prev h`, `s.utf8ByteSize == t.utf8ByteSize`) was generated
  with `Nat` behind the off-by-default `bigint` feature and did not build
  (E0425 on `rt::str_utf8_size`). The position functions now count as uses
  of `Nat` (Fixtures/PlainStrPos.lean, built by bin/test).
- Two Lean modules whose names differ only in case or
  underscores (`HTTPServer` and `HttpServer`) got one file in Ruby, Python,
  Rust and Go (and in TypeScript and Java on case-insensitive file systems),
  and the second silently overwrote the first. `leanto gen` now rejects them
  before writing anything, naming both modules; so are Java's `A` and `A.A`
  (both `a/A.java`; Rust: both `util.rs` for `X.Util` and `X.util`) and a
  module that would overwrite a runtime file (Ruby's top-level `Runtime`).
- Rust: the generated `Cargo.toml` says `rust-version = "1.88"`
  (the runtime uses let-chains: older toolchains now get cargo's version
  message instead of syntax errors) and `license = "MIT"` (runtime/rs said
  Apache-2.0, unlike LICENSE). A crate whose code uses `Nat` or `Int` no
  longer has a `bigint` feature: num-bigint, num-integer and num-traits are
  plain dependencies, so `--no-default-features` (a dependent's
  `default-features = false`) builds it. A crate without them keeps the
  optional feature, off by default, which only adds `Nat`/`Int` to its `rt`.
- Rust: a constructor field named `out` (the encoder's buffer) made the
  generated JSON codec fail to compile.
- Rust types derived `PartialEq`, `Ord` and `Hash` field by
  field even when the Lean type has its own `BEq`, `Ord` or `Hashable`, so
  a host's `==`, `<`, `sort`, `BTreeMap` or `HashSet` disagreed with Lean.
  Now a hand-written instance is called: `PartialEq` by `BEq`, `Ord` by
  `Ord` (its ties broken field by field when `==` is structural, so that
  `Ord` agrees with `==`), `Hash` by `Hashable`, and a hand-written
  `Inhabited` gives `Default`. Where deriving would contradict Lean's `==`
  the trait is left out: no `Ord` for a hand-written `BEq` without an `Ord`,
  no `Hash` for one whose `Hashable` is missing or does not translate, no
  traits from a hand-written instance of a generic type. Generated code
  changes: such types lose those derives and gain `impl` blocks (e.g.
  `Examples.Semver.Version`'s `Ord` is semver order).
- In-place updates (TypeScript, Ruby, Java, Go, and Python now that it
  updates arrays in place): an update whose other
  arguments hold the array it updates is no longer done in place. `a ++ a`
  looped until it ran out of memory in TypeScript, and
  `a.push (fun _ => a.size)` or `a.set! i (fun _ => a.size)` changed what
  the closure saw. Only reads (a size, an element, a fold) may appear there
  now; TypeScript's `appendOwned` is also safe on `xs ++ xs`.
- JSON (all six languages): keys and constructor strings are Lean's names
  as written, as `Leanto.EncodeJson` writes them. A field `get?` was
  `"get_"` in generated codecs and `"get?"` in Lean, so each rejected the
  other's JSON; likewise constructors such as `on'`. In TypeScript and
  Python an enum value (and a union's `tag`) is now that string. An object
  with a repeated key, and an `Except` object with both `ok` and `error`,
  are rejected by every decoder, as by Lean; TypeScript has
  `rt.parseJson(text)` for JSON text, since `JSON.parse` keeps the last of
  a repeated key. Fields such as `δ`, `x'`, `_hidden` and `__proto__` are
  likewise written under their Lean names (TypeScript writes `__proto__` as
  a computed key, which a quoted one would make the object's prototype)
  (TS audit #2, FZ-03).
- `sorry` in exported code or its dependencies, proofs included
  (`Nat53.mk (max53 + 1) (by sorry)`), is a located error, as
  docs/design.md §3.6 always said; it used to lower.
- A user `@[implemented_by g]` reached by exported code is rejected
  wherever it is called (it was only caught as a call of `g` in a
  do-block's stored code, which missed an inlined `g`, while ordinary code
  translated `f` and Lean's runs used `g`). A user `@[csimp]` lemma proved
  with `sorry` or a non-standard axiom is rejected where the function it
  replaces is called (its replacement used to be lowered silently).
- `leanto check` / `#leanto_check_specs`: a second proof of a spec that
  uses `sorry` is reported (it was hidden by the good one), and a theorem
  at one universe (`Spec.p.{0}`) no longer counts as a proof of a
  universe-polymorphic spec.
- apps/billing/run.sh no longer hides a failing `leanto check` behind
  `| tail` (sh has no pipefail), and the billing proofs run
  `#leanto_check_specs`; two more such pipes in bin/test and
  tests/explore/run.sh.
- Explorer: `truncated` is true only when a new state was dropped (it was
  `states ≥ --max-states`, so a search that kept exactly every reachable
  state said it was cut short), `--max-states 0` keeps no state, and a
  state with more than 65536 events stops the search with an error instead
  of replaying a different run. The Raft model hashes its ghost elections
  as a set, as its `BEq` compares them.

### Security

- The standalone binary accepts only `leanprover/lean4:v4.36.0` (or
  `leanprover/lean4:4.36.0`, `v4.36.0`, `4.36.0`) in a project's
  `lean-toolchain`. It used to read only the version after the `:`, so
  `someone/evil-lean:v4.36.0` passed and `lean --print-prefix` made elan
  download and run that toolchain. `lean --print-prefix` now runs with
  `ELAN_TOOLCHAIN` pinned, so a `lean-toolchain` in a parent directory is
  never used either.
- `leanto gen` writes and removes only regular files inside `--out`, through
  real directories. It used to follow symlinks in `--out` (writing or
  deleting files outside it, through a symlinked directory, file or
  `.leanto-files`), and crashed with EISDIR when `.leanto-files` named `.`
  or a directory. Manifest entries with `\`, `:` or empty components are
  now ignored, along with `..` and absolute paths.
- Imports use trust level 0 instead of 1024, so declarations leanto adds
  are kernel-checked. SECURITY.md ("Running leanto on a project") says why
  every command runs the project's initializers.
- CI: every GitHub Action pinned to a commit SHA; elan installed from a
  pinned, checksummed release (`docker/install-elan.sh`) instead of piping
  `elan-init.sh` from elan's master into `sh`; `test.yml` read-only; the
  Pages write permissions only on the deploy job; `.gitignore` covers
  `.env`, keys, `.npmrc` and `.claude/settings.local.json`.

## [0.2.0] - 2026-11-30

For Lean v4.36.0. Two changes break host code (see Changed): calling an
untagged helper, and importing from Lean's library modules.

### Added

- `Fin n` and `Vector α n`. A `Fin n` is its value (a `Nat` in every
  language) and a `Vector α n` its array; the bound and the size are erased
  proofs. Fin arithmetic wraps modulo `n` as in Lean (it translates through
  Lean's definitions), `xs[i]` with `i : Fin xs.size`, `List.finRange`,
  `#v[…]`, `Vector.set`/`map`/`toArray` and `v[i]` work.
- Structures with instance parameters (`structure Map (K V) [BEq K]`): the
  instance is not part of the generated type; functions take it as an
  argument, as before.
- Nested and mutual inductive types: `inductive Tree | node (label :
  String) (children : List Tree)`, types nested through `Array`, `Option`
  and pairs, and `mutual` blocks of types, with functions over them
  (mutual and structural recursion, `attach`, `for` loops). Generated code
  sees `List Tree` as a list of trees; Rust boxes fields that hold a type
  of their own cycle inline. `deriving Leanto.EncodeJson` derives a whole
  mutual block, and the TypeScript and Rust JSON codecs handle these types.
- **Nested `Option` in TypeScript, Ruby and Python:** `Option (Option α)`,
  `Option Unit`, and `find?`, `head?`, `getLast?`, `filterMap`, `Option.map`,
  `getD`, `HashMap.get?`/`m[k]?` and `alter` on lists and maps of `Option`s.
  An `Option` whose argument is an `Option` or `Unit` boxes its value
  (`{ some: v }` in TypeScript, `Rt::Some` in Ruby, `rt.Some` in Python), so
  `some none` and `none` stay apart; every other `Option` is unchanged. The
  TypeScript codecs read and write it as `{"some": v}`
  (`rt.boxedOptionCodec`), as `Leanto.EncodeJson` does. Your own generic
  functions and types used with an `Option` as the type argument are still
  rejected, with an error that says so.

### Changed

- **`@[leanto]` is the generated API (breaking for host code).** Only
  tagged declarations, and the types their signatures use, are public;
  everything else leanto generates is private, as far as each language
  allows (not exported in TypeScript, `pub(crate)` in Rust, unexported in
  Go, `private` or package-private in Java, `_`-prefixed and outside
  `__all__` in Python, `private_constant`/`private_class_method` in Ruby;
  docs/guide.md, "What gets generated"). Host code that calls an untagged
  helper no longer compiles: tag the helper `@[leanto]`. `@[leanto private]`
  checks a declaration like `@[leanto]` but keeps it private, and it is
  generated only when something uses it; a Lean `private def` is private.
  JSON codecs are generated for public types only, and never for type-class
  dictionaries (`Inhabited`, `BEq`).
- **Lean's library code is one file**: what used to be one file per Lean
  library module (`Init/Data/List/Basic.ts`, `init/prelude.rb`, …) is now
  `Lean.ts`, `lean.rb`, `lean.py`, `lean/Lean.java`, Go package `lean` and
  Rust module `lean`. Host code that imported one of them (for example
  `Ordering` or `BEq`) imports it from there.
- `rt.optionCodec` in TypeScript now throws on a nullable inner codec: use
  `rt.boxedOptionCodec`, which works on the boxed values.
- JSON codecs for Java and Go, the TypeScript and Rust codecs' encoding and
  errors exactly (docs/design.md §3.5): `LineItem.CODEC`, `toJson()` and
  `LineItem.fromJson(text)` in Java (`leanto.rt.Codecs` for the builtin
  types), `cart.LineItemCodec()` in Go (`rt.NatCodec()`, …). No dependency;
  `--no-codecs` leaves them out.
- **JSON codecs for Python and Ruby:** every generated type has a
  `<type>_codec` (Python: an `rt.Codec` object, or a function of its
  parameters' codecs if it is generic; Ruby: a module function), with
  `encode`/`decode` on JSON text and `encode_value`/`decode_value` on parsed
  data. The text is Lean's `Leanto.encodeJson` and the other languages'
  codecs', character for character; decoders reject malformed input with the
  same messages and JSON paths. A nested `Option` is `{"some": v}`
  (`boxed_option_codec`), as in TypeScript. Standard library only.
  `--no-codecs` leaves them out.
- Lean's string slicing and pattern functions, in every language: `take`,
  `drop`, `takeEnd`, `dropEnd`, `takeWhile`, `dropWhile`, `takeEndWhile`,
  `dropEndWhile`, `dropPrefix?`, `dropSuffix?`, `dropPrefix`, `dropSuffix`,
  `trimAscii`/`trimAsciiStart`/`trimAsciiEnd`, `contains`, `any`, `all`,
  `replace` and `String.isPrefixOf`, on a `String` or a `String.Slice`,
  with a `Char`, `Char → Bool` or `String` pattern; `startsWith`/`endsWith`
  now also take a predicate. A `String.Slice` is represented by its
  contents (`copy` and `toString` are free); code that takes a slice apart
  (its byte positions) is rejected. Counts are code points in every
  language, as in Lean.

### Fixed

- TypeScript: array literals of union values (`#[.num 1, .null]`) no longer
  fail to type-check, and neither do loops that copy a union-typed
  variable they reassign (TS7022).
- Go: a tail-recursive function matching on a parameter it passes on
  changed no longer fails to compile.
- `acc ++ [x]` was translated through Lean's `List.appendTR` (which Lean's
  compiler substitutes for `List.append`), rebuilding the list on every
  append: 2,000 appends took 8 s in TypeScript. It and the other
  tail-recursive versions of mapped list functions now use the host's
  operations, and their library helpers no longer appear in the output.
- Rust: updating a map or list held in a structure field (`{ t with m :=
  t.m.insert k v }`, also nested) copied the whole collection on every
  update, quadratic in a loop (16,000 inserts: 3 s, now 3 ms). The field is
  now borrowed where it is read and moved where it is updated.
- A type parameter no field uses (`structure Tagged (α : Type) where n :
  Nat`) no longer breaks the generated Rust (E0392) or strict TypeScript
  (unused type parameter): `leanto gen` drops such parameters, and function
  type parameters that then appear nowhere, in every language.

## [0.1.0] - 2026-11-30

The first release, for Lean v4.36.0.

### Added

- **JSON codecs for Rust:** every generated type has a `<type>_codec()`
  (taking its parameters' codecs if it is generic), and `to_json` /
  `from_json` when it has no parameters. The text is the TypeScript codecs'
  and Lean's `Leanto.EncodeJson`'s, character for character; decoders
  reject malformed input with the same messages and JSON paths. No new
  dependency. `leanto gen --to rs --no-codecs` leaves them out.
- **`Leanto.Nat53` and `Leanto.Int53`:** integers of magnitude up to
  2⁵³ − 1, generated as the host's plain number type (`number`, `u64`/`i64`,
  `long`, `uint64`/`int64`, `int`) instead of a big integer. Arithmetic
  saturates at the bound; `Nat53` subtraction truncates at zero; division is
  Lean's. JSON is a plain number.
- **Native equality on enums:** `=`, `≠` and `==` on an enum with derived
  `DecidableEq`/`BEq` generate `===`/`==`; `if a = .close` no longer fails
  (`getObjTagNat`).
- **Six backends from one Core IR:** `leanto gen <Module> --to ts|rb|py|java|go|rs`.
  Output type-checks under each language's strictest checker (tsc strict,
  `ruby -wc`, pyright strict, `javac -Xlint:all -Werror`, gofmt/go vet/staticcheck,
  `cargo clippy -D warnings`) and ships with a small runtime file that restores
  Lean's semantics (natural-number subtraction, Euclidean division, wrapping
  `UInt`s, code-point strings, arbitrary-precision integers).
- **Elaboration-time checks:** `@[leanto]` rejects unsupported constructs while
  Lean elaborates the declaration, with a location and a reason
  (`leanto.check.warn`, `leanto.check false` to soften or turn off).
- **Specs and proofs workflow:** `leanto check Specs Proofs` pairs every
  `Spec.*` with a proof and rejects `sorry` and non-standard axioms
  (`@[leanto_unproved]` marks tested-only specs); `leanto summary` prints the
  specs as Markdown for a pull request.
- **JSON codecs for TypeScript** (`<Module>.codec.ts`), checked against Lean's
  own `Leanto.EncodeJson`; `--ts-imports ts|js|bare`; `rt.nat`, `rt.int` and
  `rt.toNumber` for the `bigint` boundary.
- **Using leanto from another project:** as a Lake dependency, or the
  standalone binary from `bin/release` (`--root`, `--version`, a toolchain
  check against the host's `lean-toolchain`).
- **`leanto-explore`:** bounded exhaustive exploration of the example state
  machines, with shortest counterexamples.
- **Examples** with proved specs: Paxos agreement, Raft election safety,
  feature-flag rollouts, money formatting, Luhn and IBAN, semantic versions,
  an OR-Set CRDT.
- **`apps/billing`:** a realistic subscription billing app (plans, proration,
  coupons, tax, credit, invoices, refunds, dunning) laid out as a host
  project, with TypeScript and Ruby host code and 122 Lean-simulated customer
  histories replayed in all six languages.
- **A demo site** (`demo/`, `demo/build`): one page per example and a billing
  portal, each running the generated TypeScript, published to GitHub Pages.
- **Measurement:** the VERINA corpus (`bin/corpus`): 163 of 170 programs
  translate; every one that runs gives Lean's results in all six languages.
- **CI** runs `bin/test` on every push and pull request.

### Changed

- The explorer is its own executable, `leanto-explore`, so `lake exe leanto`
  in a host project builds only the compiler.
- Generated names are relative to the longest enclosing namespace of their
  module: `namespace Billing` in `Billing/Sim.lean` gives `simulate`, not
  `Billing_simulate`.
- `gen` records what it wrote in `<out>/.leanto-files` and removes the files it
  no longer generates (never files it did not write).
- `Examples/Billing.lean` is now `Examples/Cart.lean`.

### Fixed

- **Deep recursion no longer crashes generated code.** A function recursing
  once per element with work after the call (`x + f xs`, `x :: f xs`) ran out
  of host stack at about 1,000 elements in Python and 10,000 in JavaScript.
  It is now a loop with explicit stacks in every language (tail calls were
  already loops).
- `String.toNat?`, `toInt?`, `isNat`, `isInt`, `startsWith` and `endsWith`
  (with a `String` or `Char` pattern) translate, with Lean's exact rules.
- Helpers that no exported function reaches are no longer generated (for
  example `Ordering_ctorIdx`, left unused once a comparison became `===`).
- Several `let x := match …` in a row no longer fail with "a jump past an
  enclosing join point".
- Fields or constructors whose names collide in generated code (`a'` and
  `a_`; `fooBar` and `foo_bar` in Ruby, Python, Rust and Go) are rejected
  instead of silently producing a type with duplicate fields.
- `leanto check` and `leanto summary` honour `--root`, so they work from the
  standalone binary.
- leanto's own `Specs` and `Proofs` libraries no longer claim a host project's
  `Specs.*` and `Proofs.*` modules.
- `bin/dev` rebuilds the dev image when `docker/` changes.
