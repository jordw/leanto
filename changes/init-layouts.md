---
section: Breaking
---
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
