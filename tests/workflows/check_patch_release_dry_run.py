#!/usr/bin/env python3
"""Check that `bin/patch-release --dry-run` runs only the local steps.

Runs the real script in a scratch git repository with stub `bin/test` and
`bin/bump-version`: no network, Lean build or GitHub CLI is needed beyond
a local bare `origin` for the script's `git ls-remote` checks. The dry run
must not call `bin/test` (the `update` step), must print update..verify
as skipped with a `--from update` resume line, must try the merge into
main and abort it, and must leave the local `release-<version>` branch at
the "Release <version>" commit.
"""
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
STEPS_AFTER_COMMIT = ["update", "push", "suite", "tag", "watch", "verify"]


def run(cmd, cwd, env=None):
    r = subprocess.run(cmd, cwd=cwd, env=env, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if r.returncode != 0:
        raise SystemExit(f"command failed ({r.returncode}): {cmd}\n{r.stdout}")
    return r.stdout


def write_exe(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)
    path.chmod(0o755)


def main():
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        repo = tmp / "repo"
        repo.mkdir()
        env = dict(os.environ, TMPDIR=str(tmp / "logs"))
        git = ["git"]
        run(git + ["init", "-q", "-b", "main", str(repo)], tmp)
        for k, v in [("user.email", "test@example.invalid"),
                     ("user.name", "Dry Run Test"),
                     ("commit.gpgsign", "false")]:
            run(git + ["-C", str(repo), "config", k, v], repo)

        (repo / "bin").mkdir()
        shutil.copy2(ROOT / "bin/patch-release", repo / "bin/patch-release")
        (repo / "bin/patch-release").chmod(0o755)
        # Stubs: bin/test records being called; bump-version rewrites version.txt.
        write_exe(repo / "bin/test", "#!/usr/bin/env bash\ntouch bin-test-called\n")
        write_exe(repo / "bin/bump-version",
                  "#!/usr/bin/env bash\n"
                  "[ \"$1\" = \"--check\" ] && exit 0\n"
                  "printf '%s\\n' \"$1\" > version.txt\n")
        (repo / "version.txt").write_text("0.1.0\n")
        (repo / "app.txt").write_text("one\n")
        run(git + ["-C", str(repo), "add", "-A"], repo)
        run(git + ["-C", str(repo), "commit", "-q", "-m", "base"], repo)
        run(git + ["-C", str(repo), "tag", "v0.1.0"], repo)
        (repo / "app.txt").write_text("two\n")
        run(git + ["-C", str(repo), "add", "-A"], repo)
        run(git + ["-C", str(repo), "commit", "-q", "-m", "change"], repo)
        pick = run(git + ["-C", str(repo), "rev-parse", "HEAD"], repo).strip()
        main_sha = run(git + ["-C", str(repo), "rev-parse", "HEAD"], repo).strip()

        origin = tmp / "origin.git"
        run(git + ["init", "-q", "--bare", str(origin)], tmp)
        run(git + ["-C", str(repo), "remote", "add", "origin", str(origin)], repo)
        run(git + ["-C", str(repo), "push", "-q", "origin", "main", "v0.1.0"], repo)

        out = run([str(repo / "bin/patch-release"), "--dry-run", "0.1.1", pick],
                  repo, env=env)

        problems = []
        if "patch-release: commit" not in out or " ok " not in out:
            problems.append("commit step did not report ok")
        for step in STEPS_AFTER_COMMIT:
            if f"patch-release: {step:<9} skipped" not in out:
                problems.append(f"step {step} not printed as skipped")
        if "--from update" not in out or "0.1.1" not in out or pick not in out:
            problems.append("no --from update resume line with version and commit")
        if (repo / "bin-test-called").exists():
            problems.append("bin/test was called (update step ran under --dry-run)")
        branch = run(git + ["-C", str(repo), "rev-parse", "--abbrev-ref", "HEAD"], repo).strip()
        if branch != "release-0.1.1":
            problems.append(f"left on branch {branch}, not release-0.1.1")
        subject = run(git + ["-C", str(repo), "log", "-1", "--format=%s"], repo).strip()
        if subject != "Release 0.1.1":
            problems.append(f"release branch tip is {subject!r}, not 'Release 0.1.1'")
        if (repo / "version.txt").read_text() != "0.1.1\n":
            problems.append("bump did not land on the release branch")
        if run(git + ["-C", str(repo), "rev-parse", "main"], repo).strip() != main_sha:
            problems.append("main moved during the dry run")
        remote = run(git + ["-C", str(repo), "ls-remote", "origin", "release-0.1.1"], repo)
        if remote.strip():
            problems.append("release branch was pushed to origin")
        if "merging release-0.1.1 into main has no conflict" not in out:
            problems.append("no trial merge into main reported")
        if problems:
            print("check_patch_release_dry_run: FAILED")
            for p in problems:
                print(f"  {p}")
            print(out)
            return 1
    print("check_patch_release_dry_run: --dry-run runs the local steps, "
          "skips update and the remote ones, resumes with --from update, and calls no bin/test")
    return 0


if __name__ == "__main__":
    sys.exit(main())
