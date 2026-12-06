# Lane rb: ruby -wc over the generated Ruby (no warnings), the Minitest
# behaviour tests with warnings on, rbs validate over the generated
# signatures (the tests under RBS's runtime type checks: lane rbs), then
# tests/rb/host (Lean names that collide with Ruby's, two libraries).
. tests/lanes/lib.sh
step "ruby -wc"
# `ruby -wc` exits 0 on warnings: fail on any output on stderr
status=0
for f in $(find "$S/gen/rb" -name "*.rb" | sort); do
  out="$(ruby -wc "$f" 2>&1 >/dev/null)" || status=1
  if [ -n "$out" ]; then echo "$out"; status=1; fi
done
[ $status = 0 ]
step "minitest"
ruby -w -e 'ARGV.each { |f| require File.expand_path(f) }' tests/rb/*_test.rb
step "rbs validate (sig/; minitest with RBS's runtime type checks is lane rbs, --full)"
rbs -I "$S/gen/rb/sig" validate > /dev/null
step "ruby host project (Lean names that collide with Ruby's, two libraries: tests/rb/host/run.sh)"
if $update; then sh tests/rb/host/run.sh --update; else sh tests/rb/host/run.sh; fi
