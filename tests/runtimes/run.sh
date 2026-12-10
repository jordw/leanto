#!/bin/sh
# Every runtime installed from the repository the way a user installs it
# (docs/guide.md, "Install the runtime"), offline: run in the dev container
# from the repo root by bin/test (with no network), `run.sh <scratch dir>`.
#   1. a git repository with this working tree's runtime/ at the layout of
#      github.com/jordw/leanto, tagged v<version> and runtime/go/v<version>
#      (the tags the release workflow pushes); git's url.<…>.insteadOf points
#      https://github.com/jordw/leanto at it, so the package managers fetch
#      the very URLs and tags that generated code and the docs name
#   2. per language, two trees generated with `--runtime package`
#      (Examples.Cart and Examples.Semver, two `leanto gen` runs), with no
#      runtime file in them
#   3. a host program (this directory's go/, rs/, py/, rb/, java/) installs
#      the runtime with the language's own tool (Go modules, a Cargo git
#      dependency, pip from git+https, Bundler git+glob; Java: the jar built
#      from the tagged checkout, as JitPack does), uses both trees, and must
#      print Lean's results (Cases.lean) back
#   4. code naming another leanto version fails to compile (Go, Rust, Java,
#      pyright) or to load (Python, Ruby)
# TypeScript's package is tests/npm.
set -eu
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../.." && pwd)"
d="$(mkdir -p "$1/runtimes" && cd "$1/runtimes" && pwd)"
rm -rf "$d"/*
version="$(sed -n 's/^version = "\(.*\)"/\1/p' "$root/lakefile.toml")"
vid="$(echo "$version" | tr -c '[:alnum:]\n' _)"

# 1. the repository, from the working tree (not HEAD: uncommitted runtime
# changes are what is tested)
origin="$d/origin"
mkdir -p "$origin"
cp -r "$root/runtime" "$root/LICENSE" "$root/jitpack.yml" "$origin/"
export GIT_AUTHOR_NAME=leanto GIT_AUTHOR_EMAIL=leanto@localhost GIT_COMMITTER_NAME=leanto \
  GIT_COMMITTER_EMAIL=leanto@localhost GIT_AUTHOR_DATE=2000-01-01T00:00:00Z GIT_COMMITTER_DATE=2000-01-01T00:00:00Z
(cd "$origin" && git init -q -b main && git add -A && git commit -q -m runtime \
  && git tag "v$version" && git tag "runtime/go/v$version")
export GIT_CONFIG_GLOBAL="$d/gitconfig" GIT_CONFIG_NOSYSTEM=1
git config --global url."file://$origin".insteadOf https://github.com/jordw/leanto
git config --global protocol.file.allow always

cases="$(cd "$root/dev" && lake env lean --run "$here/Cases.lean")"
printf '%s\n' "$cases" > "$d/expected.txt"
lines="$(wc -l < "$d/expected.txt")"

# gen <lang> <app dir> [extra options]: both trees into <app>/gen/{cart,semver}
gen() {
  lang="$1"; app="$2"; shift 2
  # Rust opts in to &-borrowed read-only parameters (the default is by value);
  # this host program calls the generated crates accordingly (version_to_string(&v))
  if [ "$lang" = rs ]; then rs_opts=--borrow-params; else rs_opts=; fi
  for m in Cart Semver; do
    lower="$(echo "$m" | tr '[:upper:]' '[:lower:]')"
    (cd "$root/dev" && lake exe leanto gen "Examples.$m" --to "$lang" --out "$app/gen/$lower" \
      --runtime package $rs_opts "$@" > /dev/null)
  done
  if find "$app/gen" -name 'rt.go' -o -name 'rt.rs' -o -name 'leanto_rt.py' -o -name 'runtime.rb' \
      -o -name 'Rt.java' | grep -q .; then
    echo "runtimes ($lang): a runtime file was written"; exit 1
  fi
}
# same <lang> <output file>: the host printed Lean's results
same() {
  if ! diff -u "$d/expected.txt" "$2" > "$d/$1.diff"; then
    cat "$d/$1.diff"; echo "runtimes ($1): results differ from Lean's"; exit 1
  fi
}
# fails <lang> <what> <command...>: the command must fail
fails() {
  lang="$1"; what="$2"; shift 2
  if "$@" > "$d/$lang.mismatch.txt" 2>&1; then
    echo "runtimes ($lang): $what"; exit 1
  fi
}

# --- Go: module github.com/jordw/leanto/runtime/go at runtime/go/v<version>,
# fetched with git (GOPROXY=direct; GOPRIVATE: no checksum database)
app="$d/go"
cp -r "$here/go" "$app"
for m in cart semver; do
  (cd "$root/dev" && lake exe leanto gen "Examples.$(echo "$m" | sed 's/./\U&/')" --to go \
    --out "$app/gen/$m" --module "$m.gen" --runtime package > /dev/null)
done
if find "$app/gen" -name 'rt.go' | grep -q .; then echo "runtimes (go): a runtime file was written"; exit 1; fi
grep -q "^require github.com/jordw/leanto/runtime/go v$version\$" "$app/gen/cart/go.mod"
(
  cd "$app"
  export GOPROXY=direct GOPRIVATE=github.com/jordw/leanto GOFLAGS=-mod=mod
  go mod tidy > /dev/null 2>&1 || go mod tidy
  grep -q "github.com/jordw/leanto/runtime/go v$version" go.sum
  go vet ./... && go build -o host . && ./host < "$d/expected.txt" > "$d/go.out"
)
same go "$d/go.out"
sed -i "s/rt\.Version_$vid\$/rt.Version_0_0_0/" "$app/gen/cart/examples/cart/cart.go"
fails go "code naming another runtime version compiled" sh -c "cd '$app' && GOPROXY=off go build -o /dev/null ."
grep -q 'undefined: rt.Version_0_0_0' "$d/go.mismatch.txt" || { cat "$d/go.mismatch.txt"; exit 1; }
echo "runtimes: go: two modules on github.com/jordw/leanto/runtime/go v$version (git tag runtime/go/v$version), $lines results as Lean's; another version fails to compile"

# --- Rust: crate leanto-runtime, a git dependency at the tag v<version>. Cargo.lock
# (crates fetched into the registry by fetch.sh, no index update) is written
# from Cargo.lock.in with the tag's commit.
app="$d/rs"
cp -r "$here/rs" "$app"
gen rs "$app"
# (Cart uses `Nat`: the runtime's `bigint` is on, audit/rs R17)
grep -q "^leanto-runtime = { git = \"https://github.com/jordw/leanto\", tag = \"v$version\", default-features = false, features = \[\"bigint\"\] }\$" \
  "$app/gen/cart/Cargo.toml"
commit="$(cd "$origin" && git rev-parse "v$version^{commit}")"
sed "1,3d; s/@VERSION@/$version/g; s/@COMMIT@/$commit/g" "$here/rs/Cargo.lock.in" > "$app/Cargo.lock"
rm -f "$app/Cargo.lock.in"
(
  cd "$app"
  export CARGO_NET_GIT_FETCH_WITH_CLI=true CARGO_TARGET_DIR="$d/rs-target" RUSTFLAGS="-D warnings"
  cargo clippy -q --locked -- -D warnings
  cargo run -q --locked < "$d/expected.txt" > "$d/rs.out"
)
same rs "$d/rs.out"
sed -i "s/rt::VERSION_$vid;\$/rt::VERSION_0_0_0;/" "$app/gen/cart/src/lib.rs"
fails rs "code naming another runtime version compiled" sh -c "cd '$app' && CARGO_TARGET_DIR='$d/rs-target' cargo build -q --locked --offline"
grep -q 'VERSION_0_0_0' "$d/rs.mismatch.txt" || { cat "$d/rs.mismatch.txt"; exit 1; }
echo "runtimes: rs: two crates on leanto-runtime (git, tag v$version), clippy -D warnings, $lines results as Lean's; another version fails to compile"

# --- Python: pip from git+https at the tag, subdirectory runtime/py, into a
# venv (setuptools from the image: no index, no build isolation)
app="$d/py"
cp -r "$here/py" "$app"
for m in cart semver; do
  (cd "$root/dev" && lake exe leanto gen "Examples.$(echo "$m" | sed 's/./\U&/')" --to py \
    --out "$app/${m}_gen" --runtime package > /dev/null)
done
if find "$app" -name 'leanto_rt.py' | grep -q .; then echo "runtimes (py): a runtime file was written"; exit 1; fi
python -m venv --system-site-packages "$d/venv"
"$d/venv/bin/pip" install -q --no-index --no-build-isolation --disable-pip-version-check \
  "leanto-runtime @ git+https://github.com/jordw/leanto@v$version#subdirectory=runtime/py"
site="$("$d/venv/bin/python" -c 'import sysconfig; print(sysconfig.get_paths()["purelib"])')"
test -f "$site/leanto_rt/py.typed" || { echo "runtimes (py): the package has no py.typed"; exit 1; }
printf '{ "typeCheckingMode": "strict", "pythonVersion": "3.12", "venvPath": "%s", "venv": "venv" }\n' "$d" \
  > "$app/pyrightconfig.json"
pyright -p "$app/pyrightconfig.json" > "$d/pyright.txt" || { cat "$d/pyright.txt"; exit 1; }
(cd "$app" && "$d/venv/bin/python" -W error main.py < "$d/expected.txt" > "$d/py.out")
same py "$d/py.out"
sed -i "s/^rt.require_version(\"$version\")\$/rt.require_version(\"0.0.0\")/" "$app/cart_gen/examples/cart.py"
fails py "pyright accepted code naming another runtime version" pyright -p "$app/pyrightconfig.json"
grep -q "Literal\['0.0.0'\]" "$d/py.mismatch.txt" || { cat "$d/py.mismatch.txt"; exit 1; }
fails py "code naming another runtime version loaded" sh -c "cd '$app' && '$d/venv/bin/python' main.py < /dev/null"
grep -q "generated by leanto 0.0.0" "$d/py.mismatch.txt" || { cat "$d/py.mismatch.txt"; exit 1; }
echo "runtimes: py: two packages on leanto_rt (pip, git+https @v$version), pyright strict, $lines results as Lean's; another version fails pyright and import"

# --- Ruby: Bundler, git source at the tag with a glob for the gemspec
app="$d/rb"
cp -r "$here/rb" "$app"
sed -i "s/tag: \"v[^\"]*\"/tag: \"v$version\"/" "$app/Gemfile"
gen rb "$app"
(
  cd "$app"
  export BUNDLE_GEMFILE="$app/Gemfile" BUNDLE_PATH="$d/bundle" BUNDLE_DISABLE_VERSION_CHECK=true
  bundle install --quiet > "$d/bundle.txt" 2>&1 || { cat "$d/bundle.txt"; exit 1; }
  bundle exec ruby -w main.rb < "$d/expected.txt" > "$d/rb.out" 2> "$d/rb.err"
  if [ -s "$d/rb.err" ]; then cat "$d/rb.err"; echo "runtimes (rb): warnings"; exit 1; fi
)
same rb "$d/rb.out"
sed -i "s/^Leanto::Rt.require_version!(\"$version\")\$/Leanto::Rt.require_version!(\"0.0.0\")/" "$app/gen/cart/examples/cart.rb"
fails rb "code naming another runtime version loaded" sh -c "cd '$app' && BUNDLE_GEMFILE='$app/Gemfile' BUNDLE_PATH='$d/bundle' bundle exec ruby main.rb < /dev/null"
grep -q "generated by leanto 0.0.0" "$d/rb.mismatch.txt" || { cat "$d/rb.mismatch.txt"; exit 1; }
echo "runtimes: rb: two trees on the gem leanto-runtime (Bundler, git tag v$version), ruby -w, $lines results as Lean's; another version fails to load"

# --- Java: the jar built from the tag's checkout (JitPack's input: jitpack.yml
# builds runtime/java/pom.xml; Maven is not in the image, so javac and jar)
app="$d/java"
cp -r "$here/java" "$app"
gen java "$app"
git -c advice.detachedHead=false clone -q --branch "v$version" https://github.com/jordw/leanto "$d/checkout"
grep -q 'runtime/java/pom.xml' "$d/checkout/jitpack.yml"
release="$(sed -n 's|.*<maven.compiler.release>\(.*\)</maven.compiler.release>.*|\1|p' "$d/checkout/runtime/java/pom.xml")"
javac --release "$release" -Xlint:all -Werror -encoding UTF-8 -d "$d/rtclasses" \
  $(find "$d/checkout/runtime/java/leanto" -name '*.java' | sort)
jar --create --file "$d/leanto-runtime.jar" -C "$d/rtclasses" .
jc() { javac --release 21 -Xlint:all -Werror -encoding UTF-8 -cp "$d/leanto-runtime.jar" "$@"; }
jc -d "$d/jout" $(find "$app/gen" "$app/Main.java" -name '*.java' | sort)
java -cp "$d/jout:$d/leanto-runtime.jar" Main < "$d/expected.txt" > "$d/java.out"
same java "$d/java.out"
sed -i "s/Rt\.VERSION_$vid;\$/Rt.VERSION_0_0_0;/" "$app/gen/cart/examples/Cart.java"
fails java "code naming another runtime version compiled" jc -d "$d/jout2" $(find "$app/gen" -name '*.java' | sort)
grep -q 'VERSION_0_0_0' "$d/java.mismatch.txt" || { cat "$d/java.mismatch.txt"; exit 1; }
echo "runtimes: java: two trees on one runtime jar (built for --release $release from tag v$version), javac -Xlint:all -Werror, $lines results as Lean's; another version fails to compile"
