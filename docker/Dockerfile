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

# --- python toolchain ---
# CPython 3.12 (python-build-standalone; Debian bookworm only has 3.11),
# pytest, and pyright (an npm package, run by the Node above).
RUN arch="$(dpkg --print-architecture)"; case "$arch" in amd64) arch=x86_64;; arm64) arch=aarch64;; esac; \
    mkdir -p /opt/python \
 && curl -sSfL "https://github.com/astral-sh/python-build-standalone/releases/download/20261026/cpython-3.12.16+20261026-${arch}-unknown-linux-gnu-install_only.tar.gz" \
    | tar -xz -C /opt/python --strip-components=1 \
 && /opt/python/bin/python3 -m pip install --no-cache-dir --disable-pip-version-check pytest==9.2.0 \
 && ln -s /opt/python/bin/python3.12 /usr/local/bin/python3.12 \
 && ln -s /opt/python/bin/python3.12 /usr/local/bin/python \
 && ln -s /opt/python/bin/pytest /usr/local/bin/pytest \
 && npm install -g --prefix /opt/node pyright@1.1.414 \
 && npm cache clean --force \
 && python --version && pytest --version && pyright --version
# --- end python ---
