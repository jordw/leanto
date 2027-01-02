# Lane genout: what `leanto gen` writes and refuses to, its constants and
# schema, and its cache (tests/genout). Split out of lane checks, with lane
# models, by measured time.
. tests/lanes/lib.sh
{ cat <<'STEPS'
certificate: what isn't proved is refused, by others than Lean's kernel too (tests/genout/certificate.sh) | bash tests/genout/certificate.sh "$S" refused
certificate: the proofs are kept, and accepted by con-ron and nanoda (tests/genout/certificate.sh): py | bash tests/genout/certificate.sh "$S" py
verify --independent, where elan has no default toolchain (tests/genout/no-default-toolchain.sh) | bash tests/genout/no-default-toolchain.sh "$S"
gen cache: no stale or unchecked entry is served (tests/genout/cache-audit.sh): the kernel mode, options, specs, proofs, imports | bash tests/genout/cache-audit.sh "$S" project
gen cache: no stale or unchecked entry is served (tests/genout/cache-audit.sh): another model, indirect imports | bash tests/genout/cache-audit.sh "$S" proofs
gen cache: no stale or unchecked entry is served (tests/genout/cache-audit.sh): a model in a dependency package | bash tests/genout/cache-audit.sh "$S" dependency
gen cache: no stale or unchecked entry is served (tests/genout/cache-audit.sh): one cache, two projects | bash tests/genout/cache-audit.sh "$S" shared
gen --emit-schema: the public interface as JSON, names checked against the generated code (tests/genout/schema.sh) | bash tests/genout/schema.sh "$S"
the schema says what a type is applied to, and its diff sees a change of it (tests/genout/schema-args.sh) | bash tests/genout/schema-args.sh "$S"
gofmt and clippy of what gen writes; options in any order; verify without --proofs (tests/genout/other-tools.sh) | bash tests/genout/other-tools.sh "$S"
gen never overwrites a file it did not write; a refusal changes nothing (tests/genout/run.sh) | bash tests/genout/run.sh "$S"
gen refuses a user's file at a generated subdirectory path (tests/genout/foreign.sh) | bash tests/genout/foreign.sh "$S"
gen --require-spec: constants are exempt (tests/genout/constant.sh) | bash tests/genout/constant.sh
gen says why it refuses (tests/genout/messages.sh) | bash tests/genout/messages.sh "$S"
gen says it of expressions that go too deep (tests/genout/too-deep.sh) | bash tests/genout/too-deep.sh "$S"
gen --require-spec=all says what to do about a spec that says nothing (tests/genout/vacuous.sh) | bash tests/genout/vacuous.sh "$S"
a spec of what never happens counts, one that only assumes doesn't (tests/genout/never-specs.sh) | bash tests/genout/never-specs.sh "$S"
an optional number of a call beside another (tests/genout/option-calls.sh) | bash tests/genout/option-calls.sh "$S"
one name for variables of several types, in branches (tests/genout/branch-types.sh) | bash tests/genout/branch-types.sh "$S"
a type called List, and arguments called as TypeScript's words (tests/genout/own-list.sh) | bash tests/genout/own-list.sh "$S"
Rust: a parameter that nothing reads, and the lints that the crate allows said once (tests/genout/unused-param.sh) | bash tests/genout/unused-param.sh "$S"
a let that nothing reads, by way of another too (tests/genout/unused-let.sh) | bash tests/genout/unused-let.sh "$S"
types of one name in three models, and names of the user's like them (tests/genout/names-apart.sh) | bash tests/genout/names-apart.sh "$S"
two models with an Except in a field, and a third that uses both (tests/genout/two-excepts.sh) | bash tests/genout/two-excepts.sh "$S"
gen --compile: each language's compiler reads the code first (tests/genout/compile.sh) | bash tests/genout/compile.sh "$S"
gen refuses types made of themselves and exported functions that take a proof (tests/genout/refusals.sh) | bash tests/genout/refusals.sh "$S"
gen says which functions are not loops, and what to limit (tests/genout/deep.sh) | bash tests/genout/deep.sh "$S"
api says what to import where the code is outside of the Lean project; lint, how a recursion is reached (tests/genout/api-paths.sh) | bash tests/genout/api-paths.sh "$S"
gen of a model that uses another proves its own file alone (tests/genout/dependency.sh) | bash tests/genout/dependency.sh "$S"
what is not of the type of an argument is refused (tests/genout/refuses.sh) | bash tests/genout/refuses.sh "$S"
an argument a million levels deep is checked (tests/genout/deep-values.sh) | bash tests/genout/deep-values.sh "$S"
what a generated function gave is not checked again, and all else is (tests/genout/given.sh) | bash tests/genout/given.sh "$S"
names that a language has for something else are refused (tests/genout/taken-names.sh) | bash tests/genout/taken-names.sh "$S"
types that are no model's, one in another and by an abbrev, in several models' files (tests/genout/helper-types.sh) | bash tests/genout/helper-types.sh "$S"
modules of one folder are linted apart (tests/genout/lint-folder.sh) | bash tests/genout/lint-folder.sh "$S"
a type that is in two files is two types to a check that remembers (tests/genout/one-type-two-files.sh) | bash tests/genout/one-type-two-files.sh "$S"
what is in a map that a host made is checked, each node once (tests/genout/held-maps.sh) | bash tests/genout/held-maps.sh "$S"
what the contract says is checked of the arguments, in each language (tests/genout/argument-checks.sh) | bash tests/genout/argument-checks.sh "$S"
a type's name that no language takes is refused, with what to rename (tests/genout/odd-names.sh) | bash tests/genout/odd-names.sh "$S"
an Except that is always ok, compiled (tests/genout/always-ok.sh) | bash tests/genout/always-ok.sh "$S"
two exported functions of one name: gen says which has it (tests/genout/one-name.sh) | bash tests/genout/one-name.sh "$S"
a type of more constructors than a byte has values: Go (tests/genout/many-constructors.sh) | bash tests/genout/many-constructors.sh "$S"
names with letters beyond ASCII, which each compiler takes (tests/genout/letters.sh) | bash tests/genout/letters.sh "$S"
types whose names are taken, by leanto or by another model (tests/genout/own-names.sh) | bash tests/genout/own-names.sh "$S"
the guide's and README's examples of calling the code, in each language (tests/genout/call-examples.sh) | bash tests/genout/call-examples.sh "$S"
one name for two models' types, in a namespace too (tests/genout/same-namespace.sh) | bash tests/genout/same-namespace.sh "$S"
Rust: a constructor with the name of another model's type (tests/genout/free-across.sh) | bash tests/genout/free-across.sh "$S"
a constructor with the name of another model's type, in each language (tests/genout/ctor-names.sh) | bash tests/genout/ctor-names.sh "$S"
another model's types with the names of the hosts' own (tests/genout/host-names.sh) | bash tests/genout/host-names.sh "$S"
a type of no model, declared in each model's file; proofs with a name of leanto's own (tests/genout/shared-types.sh) | bash tests/genout/shared-types.sh "$S"
a parameter that no field has a value of, at a type of the user's own (tests/genout/unused-parameter.sh) | bash tests/genout/unused-parameter.sh "$S"
what is written for a `for`, and the names of the helpers (tests/genout/loops.sh) | bash tests/genout/loops.sh "$S"
schema diff: field order; gen: the cache key and the schema path; api: Map and Except (tests/genout/audit.sh) | bash tests/genout/audit.sh "$S"
code that wasn't proved, in a used model's file or the cache, is refused (tests/genout/tamper.sh): ts | bash tests/genout/tamper.sh "$S" ts
code that wasn't proved, in a used model's file or the cache, is refused (tests/genout/tamper.sh): py | bash tests/genout/tamper.sh "$S" py
code that wasn't proved, in a used model's file or the cache, is refused (tests/genout/tamper.sh): rb | bash tests/genout/tamper.sh "$S" rb
code that wasn't proved, in a used model's file or the cache, is refused (tests/genout/tamper.sh): java | bash tests/genout/tamper.sh "$S" java
code that wasn't proved, in a used model's file or the cache, is refused (tests/genout/tamper.sh): go | bash tests/genout/tamper.sh "$S" go
code that wasn't proved, in a used model's file or the cache, is refused (tests/genout/tamper.sh): rs | bash tests/genout/tamper.sh "$S" rs
leanto verify: proves again without the cache, and tells which files differ (tests/genout/verify.sh) | bash tests/genout/verify.sh "$S"
code that wasn't proved, in a used model's file or the cache, is refused (tests/genout/tamper.sh): cache | bash tests/genout/tamper.sh "$S" cache
STEPS
# (each takes most of a minute: with the other proofs, under --verify)
[ "${LEANTO_KERNEL:-}" = skip ] || for l in ts rs go rb java; do
  echo "certificate: the proofs are kept, and accepted by con-ron and nanoda (tests/genout/certificate.sh): $l | bash tests/genout/certificate.sh \"\$S\" $l"
done; } | side_by_side
