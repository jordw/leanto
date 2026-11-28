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
