# Dev image for leanto: elan, plus the host languages the backends target:
# Node + TypeScript, and Ruby (the base image: Debian bookworm with Ruby 3.4,
# which has `Data.define` and Minitest). The Lean toolchain named in
# lean-toolchain is downloaded on first use into the elan volume.
FROM ruby:3.4.7-slim-bookworm

RUN apt-get update \
 && apt-get install -y --no-install-recommends ca-certificates curl git xz-utils \
 && rm -rf /var/lib/apt/lists/*

ENV ELAN_HOME=/elan PATH=/elan/bin:/opt/node/bin:$PATH
RUN curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --no-modify-path --default-toolchain none \
 && chmod -R a+rwX /elan

# Node 24 LTS runs .ts files directly (type stripping); tsc type-checks them.
ARG NODE_VERSION=24.11.1
RUN arch="$(dpkg --print-architecture)"; case "$arch" in amd64) arch=x64;; esac; \
    mkdir -p /opt/node \
 && curl -sSfL "https://nodejs.org/dist/v${NODE_VERSION}/node-v${NODE_VERSION}-linux-${arch}.tar.xz" \
    | tar -xJ -C /opt/node --strip-components=1 \
 && npm install -g --prefix /opt/node typescript@5.9.3 @types/node@24.10.1 \
 && npm cache clean --force

WORKDIR /work

# --- java toolchain ---
# Temurin JDK 25 (LTS) for javac/java, and the JUnit 5 console launcher (one
# self-contained jar) for tests/java. Both pinned and checksummed.
ARG JDK_VERSION=25.0.5_8
ARG JDK_SHA256_AARCH64=bb5b2ded252f21c6090cf780b0a408ad0d83bbb557e702955643557f13231880
ARG JDK_SHA256_X64=68982529869257d0ee6b824ec5aa270ff8b118bb438670da0b97ebdab178d7fb
ARG JUNIT_VERSION=1.14.3
ARG JUNIT_SHA256=909a20a8b173aca348fb7c1bb6dc8d9b234d3095c5b52b81699d742e14a7f61a
ENV JAVA_HOME=/opt/jdk PATH=/opt/jdk/bin:$PATH JUNIT_JAR=/opt/junit/junit-platform-console-standalone.jar
RUN arch="$(dpkg --print-architecture)"; case "$arch" in \
      amd64) arch=x64; sum="$JDK_SHA256_X64";; arm64) arch=aarch64; sum="$JDK_SHA256_AARCH64";; esac; \
    tag="jdk-$(echo "$JDK_VERSION" | tr _ +)"; \
    curl -sSfL -o /tmp/jdk.tar.gz \
      "https://github.com/adoptium/temurin25-binaries/releases/download/$(echo "$tag" | sed 's/+/%2B/')/OpenJDK25U-jdk_${arch}_linux_hotspot_${JDK_VERSION}.tar.gz" \
 && echo "$sum  /tmp/jdk.tar.gz" | sha256sum -c - \
 && mkdir -p /opt/jdk && tar -xzf /tmp/jdk.tar.gz -C /opt/jdk --strip-components=1 && rm /tmp/jdk.tar.gz \
 && mkdir -p /opt/junit \
 && curl -sSfL -o "$JUNIT_JAR" \
      "https://repo1.maven.org/maven2/org/junit/platform/junit-platform-console-standalone/${JUNIT_VERSION}/junit-platform-console-standalone-${JUNIT_VERSION}.jar" \
 && echo "$JUNIT_SHA256  $JUNIT_JAR" | sha256sum -c -
# --- end java ---
