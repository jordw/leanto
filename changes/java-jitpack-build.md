---
section: Fixed
---
- Java: the JitPack build of `runtime/java` failed because Maven resolved
  the compiler plugin to its default 3.1, which neither honors
  `maven.compiler.release` nor supports source/target 5 on the JDK 21
  JitPack installs ("Source option 5 is no longer supported"). Pin
  `maven-compiler-plugin` 3.13.0 so `leanto-runtime` builds as Java 21 from
  JitPack (runtime/java/pom.xml).