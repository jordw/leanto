# Dev image for leanto: elan, plus the host languages the backends target:
# Node + TypeScript, and Ruby (the base image: Debian bookworm with Ruby 3.4,
# which has `Data.define` and Minitest). The Lean toolchain named in
# lean-toolchain is downloaded on first use into the elan volume.
FROM ruby:3.4.7-slim-bookworm

RUN apt-get update \
 && apt-get install -y --no-install-recommends ca-certificates curl git xz-utils \
 && rm -rf /var/lib/apt/lists/*

# elan at a pinned release, checksummed (install-elan.sh)
ENV ELAN_HOME=/elan PATH=/elan/bin:/opt/node/bin:$PATH
COPY install-elan.sh /tmp/install-elan.sh
RUN sh /tmp/install-elan.sh && rm /tmp/install-elan.sh \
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

# --- rust toolchain ---
# Rust (stable, pinned) with clippy and rustfmt, for `leanto gen --to rs`. CARGO_HOME is
# shared and writable: bin/dev runs as the host user and keeps the crates.io
# registry in the leanto-cargo-registry volume.
ARG RUST_VERSION=1.99.0
ENV RUSTUP_HOME=/opt/rustup CARGO_HOME=/opt/cargo PATH=/opt/cargo/bin:$PATH
RUN apt-get update \
 && apt-get install -y --no-install-recommends gcc libc6-dev \
 && rm -rf /var/lib/apt/lists/* \
 && arch="$(uname -m)" \
 && curl -sSfL "https://static.rust-lang.org/rustup/dist/${arch}-unknown-linux-gnu/rustup-init" -o /tmp/rustup-init \
 && chmod +x /tmp/rustup-init \
 && /tmp/rustup-init -y --no-modify-path --profile minimal --component clippy,rustfmt \
    --default-toolchain "${RUST_VERSION}" \
 && rm /tmp/rustup-init \
 && mkdir -p /opt/cargo/registry \
 && chmod -R a+rwX /opt/cargo /opt/rustup
# --- end rust ---
# --- go toolchain ---
# Go (the generated module says `go 1.23`; any newer toolchain builds it) and
# staticcheck. GOTOOLCHAIN=local: never download another toolchain. The
# standard library is compiled once into GOCACHE here, so `go vet`/`go test`
# in a fresh container do not rebuild it.
ENV PATH=/opt/go/bin:/opt/go-tools/bin:$PATH GOTOOLCHAIN=local GOFLAGS=-mod=mod \
    GOCACHE=/opt/gocache GOPATH=/tmp/go GOPROXY=off
ARG GO_VERSION=1.27.4
ARG STATICCHECK_VERSION=2026.2.2
RUN arch="$(dpkg --print-architecture)" \
 && curl -sSfL "https://go.dev/dl/go${GO_VERSION}.linux-${arch}.tar.gz" | tar -xz -C /opt \
 && GOPROXY=https://proxy.golang.org GOBIN=/opt/go-tools/bin GOPATH=/tmp/gobuild \
    go install "honnef.co/go/tools/cmd/staticcheck@${STATICCHECK_VERSION}" \
 && go build std && go vet std >/dev/null 2>&1; go test -c -o /dev/null testing >/dev/null 2>&1; \
    rm -rf /tmp/gobuild && chmod -R a+rwX /opt/gocache
# --- end go ---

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
# Error Prone (a javac plugin: two jars), so the java lane checks the
# generated code with its default checks too (Java sample FRICTION.md #6).
ARG ERRORPRONE_VERSION=2.53.0
ARG ERRORPRONE_SHA256=061d7c4d4207d4f028809a0db7d6e7c9611530bdc5df38d606306c2cdebeb21c
ARG EP_DATAFLOW_VERSION=3.41.0-eisop1
ARG EP_DATAFLOW_SHA256=10434fba4e53f55fa9c76904cde414b918932548c9dfc4e2d634ac05ff7a7d10
ENV ERRORPRONE_PATH=/opt/errorprone/error_prone_core.jar:/opt/errorprone/dataflow-errorprone.jar
RUN mkdir -p /opt/errorprone \
 && curl -sSfL -o /opt/errorprone/error_prone_core.jar \
      "https://repo1.maven.org/maven2/com/google/errorprone/error_prone_core/${ERRORPRONE_VERSION}/error_prone_core-${ERRORPRONE_VERSION}-with-dependencies.jar" \
 && echo "$ERRORPRONE_SHA256  /opt/errorprone/error_prone_core.jar" | sha256sum -c - \
 && curl -sSfL -o /opt/errorprone/dataflow-errorprone.jar \
      "https://repo1.maven.org/maven2/io/github/eisop/dataflow-errorprone/${EP_DATAFLOW_VERSION}/dataflow-errorprone-${EP_DATAFLOW_VERSION}.jar" \
 && echo "$EP_DATAFLOW_SHA256  /opt/errorprone/dataflow-errorprone.jar" | sha256sum -c -
# --- end java ---

# --- python toolchain ---
# CPython 3.12 (python-build-standalone; Debian bookworm only has 3.11),
# pytest, setuptools (the runtime package's build backend: tests/runtimes installs
# it offline with pip --no-build-isolation), mypy (bin/test checks the
# generated code with mypy --strict too: many Python shops gate on it), ruff
# (the generated code passes its default rules) and pyright (an npm package,
# run by the Node above). build and twine build and check the PyPI package of
# the runtime (runtime/py/pack.sh, bin/release).
RUN arch="$(dpkg --print-architecture)"; case "$arch" in amd64) arch=x86_64;; arm64) arch=aarch64;; esac; \
    mkdir -p /opt/python \
 && curl -sSfL "https://github.com/astral-sh/python-build-standalone/releases/download/20261026/cpython-3.12.16+20261026-${arch}-unknown-linux-gnu-install_only.tar.gz" \
    | tar -xz -C /opt/python --strip-components=1 \
 && /opt/python/bin/python3 -m pip install --no-cache-dir --disable-pip-version-check pytest==9.2.0 setuptools==84.2.1 mypy==2.4.1 ruff==0.17.6 build==1.6.1 twine==7.0.0 \
 && ln -s /opt/python/bin/python3.12 /usr/local/bin/python3.12 \
 && ln -s /opt/python/bin/python3.12 /usr/local/bin/python \
 && ln -s /opt/python/bin/pytest /usr/local/bin/pytest \
 && ln -s /opt/python/bin/mypy /usr/local/bin/mypy \
 && ln -s /opt/python/bin/ruff /usr/local/bin/ruff \
 && npm install -g --prefix /opt/node pyright@1.1.414 \
 && npm cache clean --force \
 && python --version && pytest --version && mypy --version && ruff --version && pyright --version
# --- end python ---

# Mount points for bin/dev's volumes. A fresh named volume copies the
# directory's ownership and mode from the image, so these must exist and be
# writable by any UID (bin/dev runs as the host user; CI starts with no volumes).
RUN mkdir -p /elan/toolchains /opt/cargo/registry \
 && chmod a+rwX /elan/toolchains /opt/cargo/registry
