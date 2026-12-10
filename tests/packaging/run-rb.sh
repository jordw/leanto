#!/bin/sh
# The Ruby runtime's gem leanto-runtime (runtime/rb/pack.sh), built and
# installed the way a user gets it from RubyGems: run by lane rb
# (tests/lanes/rb.sh) in the dev container, from the repository root:
# `run-rb.sh <scratch dir>`.
#   1. pack.sh builds leanto-runtime-<v>.gem into the scratch directory; the
#      gem holds the runtime, its RBS signature, the README and LICENSE, and
#      its metadata names this version, the homepage/source/changelog URIs,
#      and requires MFA
#   2. a clean GEM_HOME installs the gem from its file, offline: requiring
#      leanto/runtime prints VERSION, which must be lakefile.toml's version
#   3. two trees generated with --runtime package (Examples.Cart and
#      Examples.Semver, as tests/runtimes does) run on that installed gem
#      and must print Lean's results (tests/runtimes/Cases.lean)
#   4. code naming another leanto version fails to load
# Not checked here: what RubyGems does with an upload (the rubygems job in
# release.yml), and bin/verify-release's piece (tests/packaging/
# verify-rubygems.sh checks that against a local index).
set -eu
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../.." && pwd)"
d="$(mkdir -p "$1/packaging-rb" && cd "$1/packaging-rb" && pwd)"
rm -rf "$d"/*
version="$(sed -n 's/^version = "\(.*\)"/\1/p' "$root/lakefile.toml")"
[ -n "$version" ] || { echo "packaging-rb: no version in lakefile.toml"; exit 1; }

# 1. the gem, built and checked (pack.sh prints its path, and nothing else
# on stdout)
out="$d/dist"
printed="$(sh "$root/runtime/rb/pack.sh" "$out")"
gem="$out/leanto-runtime-$version.gem"
[ "$printed" = "$gem" ] || { echo "packaging-rb: pack.sh printed:"; echo "$printed"; echo "expected: $gem"; exit 1; }
[ "$(ls "$out" | wc -l | tr -d ' ')" = 1 ] || { echo "packaging-rb: $out holds: $(ls "$out" | paste -sd' ' -)"; exit 1; }
ruby - "$gem" "$version" <<'RB'
require "rubygems/package"
gem_path, version = ARGV
spec = Gem::Package.new(gem_path).spec
fail_with = ->(msg) { abort "packaging-rb: #{msg}" }
fail_with.call "name is #{spec.name.inspect} (expected leanto-runtime)" unless spec.name == "leanto-runtime"
fail_with.call "version is #{spec.version} (expected #{version})" unless spec.version.to_s == version
fail_with.call "no summary" if spec.summary.nil? || spec.summary.empty?
fail_with.call "no description" if spec.description.nil? || spec.description.empty?
fail_with.call "authors #{spec.authors.inspect} name no person" if spec.authors.empty? || spec.authors.any? { |a| a == "leanto" }
fail_with.call "homepage is #{spec.homepage.inspect}" unless spec.homepage == "https://github.com/jordw/leanto"
md = spec.metadata
{
  "homepage_uri" => "https://github.com/jordw/leanto/blob/main/docs/ruby.md",
  "source_code_uri" => "https://github.com/jordw/leanto",
  "changelog_uri" => "https://github.com/jordw/leanto/blob/main/CHANGELOG.md",
  "rubygems_mfa_required" => "true",
}.each { |k, v| fail_with.call "metadata[#{k}] is #{md[k].inspect} (expected #{v.inspect})" unless md[k] == v }
fail_with.call "required_ruby_version is #{spec.required_ruby_version} (expected >= 3.2)" unless spec.required_ruby_version.to_s == ">= 3.2"
for need in ["lib/leanto/runtime.rb", "sig/leanto/runtime.rbs", "README.md", "LICENSE"]
  fail_with.call "the gem has no #{need}" unless spec.files.include?(need)
end
puts "packaging-rb: leanto-runtime #{version}.gem: the metadata and the files are as expected"
RB

# 2. a clean GEM_HOME, the gem from its file (offline)
export GEM_HOME="$d/gemhome" GEM_PATH="$d/gemhome"
mkdir -p "$GEM_HOME"
gem install --local --no-document "$gem"
got="$(ruby -e 'require "leanto/runtime"; puts Leanto::Rt::VERSION')"
[ "$got" = "$version" ] || { echo "packaging-rb: the installed Leanto::Rt::VERSION is '$got', expected '$version'"; exit 1; }
echo "packaging-rb: installed from the gem file into a clean GEM_HOME, Leanto::Rt::VERSION is $got"

# 3. generated code against the installed gem, as tests/runtimes does
app="$d/app"
mkdir -p "$app/gen"
for m in Cart Semver; do
  lower="$(echo "$m" | tr '[:upper:]' '[:lower:]')"
  (cd "$root/dev" && lake exe leanto gen "Examples.$m" --to rb --out "$app/gen/$lower" \
    --runtime package > /dev/null)
done
if find "$app/gen" -name 'runtime.rb' | grep -q .; then echo "packaging-rb: a runtime file was written"; exit 1; fi
cp "$root/tests/runtimes/rb/main.rb" "$app/main.rb"
cases="$(cd "$root/dev" && lake env lean --run "$root/tests/runtimes/Cases.lean")"
printf '%s\n' "$cases" > "$d/expected.txt"
(cd "$app" && ruby -w main.rb < "$d/expected.txt" > "$d/rb.out" 2> "$d/rb.err")
if [ -s "$d/rb.err" ]; then cat "$d/rb.err"; echo "packaging-rb: warnings from the generated trees"; exit 1; fi
diff -u "$d/expected.txt" "$d/rb.out" || { echo "packaging-rb: results differ from Lean's"; exit 1; }
lines="$(wc -l < "$d/expected.txt" | tr -d ' ')"
echo "packaging-rb: two generated trees on the installed gem, ruby -w, $lines results as Lean's"

# 4. another version: loading fails (the same edit tests/runtimes/run.sh makes)
sed -i "s/^Leanto::Rt.require_version!(\"$version\")\$/Leanto::Rt.require_version!(\"0.0.0\")/" "$app/gen/cart/examples/cart.rb"
grep -q 'require_version!("0.0.0")' "$app/gen/cart/examples/cart.rb" \
  || { echo "packaging-rb: the version check was not found in the generated code"; exit 1; }
if (cd "$app" && ruby main.rb < /dev/null > "$d/load.txt" 2>&1); then
  echo "packaging-rb: code generated by another leanto version loaded"; exit 1
fi
grep -q "generated by leanto 0.0.0" "$d/load.txt" || { cat "$d/load.txt"; exit 1; }
echo "packaging-rb: leanto-runtime $version from its gem, in a clean GEM_HOME: two trees run as Lean's; another version fails to load"
