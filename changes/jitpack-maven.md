---
section: Fixed
---
- Java: JitPack could not build 0.7.0's runtime: its Maven is older than
  the 3.6.3 the pinned `maven-compiler-plugin` needs (the pom was unchanged
  since 0.6.0, which built). `jitpack.yml` now installs Maven 3.9.9 first;
  JitPack built a commit with it before this release was tagged.
