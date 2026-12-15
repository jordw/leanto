# audit/

Read-only reviews of leanto and the smallest reproducers for their findings.
Nothing here runs in `bin/test`; the reports are a record of what was checked
and how to check it again.

## What lives here

- `audit/<area>/REPORT.md` — one report per audit area (`go`, `java`, `py`,
  `rb`, `rs`, `ts`, `fuzz`, `cleanup`, `secrets`, ...). A report starts with
  the commit it audited, says how to rerun it, and keeps a status table so a
  fixed finding is closed where it was found. Write the audit date and the
  command for every number.
- `audit/<area>/` probe sources, drivers and `run*.sh` scripts — the minimal
  repro for each finding. Expected values come from Lean (`#eval` or a
  compiled Lean program), never typed by hand.
- No ad-hoc notes, triage files or scratch output. `bin/stamp clean` refuses
  any untracked file inside a tracked directory, and `audit/` is tracked, so
  an untracked working note blocks `bin/test --stamp`. Put notes in the
  report (or in a committed `*.md`), and scratch under `$TMPDIR` or the
  gitignored `.scratch/`.

## Reports and the verification stamp

Every `audit/**/*.md` and `audit/**/*.txt` file is excluded from the stamp
hash (`bin/stamp excluded`), so fixing a report's prose, status table or
probe findings never needs a new stamp. Code and probes under `audit/` are
part of the tree: a change to a `run.sh`, a Lean probe or a repro script
moves the hash like any other code.

## Generated output

Generated probe trees are normally gitignored (`/audit/*/gen/`,
`/audit/ts/probe/out/`) and written by the audit's script. A report may keep
one committed snapshot of generated output when the repro has to be readable
without rebuilding (the Ruby and TypeScript reports did this); keep such a
snapshot minimal, name it in the report, and put new generated trees in the
gitignored locations instead.

## Adding a report

1. Create `audit/<area>/` with `REPORT.md`, a `run.sh` (or equivalent) that
   works from the repository root, and the probe program.
2. Have Lean compute the expected values; the script diffs the generated
   code against them and prints pass/fail.
3. State the audited commit and date at the top and note what was checked
   and held (not only the findings).
4. Commit the report and probes; leave generated trees ignored.
