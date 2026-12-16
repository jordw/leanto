# Lane rb: ruby -wc over the generated Ruby (no warnings: tests/rb/gen and the
# API JSON tree tests/rb/apigen), the printed function bodies parsed back by
# Prism to the trees they were printed from (tests/rb-ast), the Minitest behaviour tests with warnings on
# (among them tests/rb/apicodec_test.rb, the API JSON codecs against Lean's
# vectors), rbs validate over the generated signatures (the tests under RBS's
# runtime type checks: lane rbs), then tests/rb/host (Lean names that collide
# with Ruby's, two libraries).
. tests/lanes/lib.sh
need_dir tests/rb/gen "the build lane's gen_core job: gen Fixtures --to rb (tests/lanes/gen.sh)"
need_dir tests/rb/apigen "the build lane's gen_core job: gen Fixtures.ApiJson --to rb --json api (tests/lanes/gen.sh)"
need_dir tests/rb/gen/sig "the build lane's gen_core job: gen Fixtures --to rb (tests/lanes/gen.sh)"
step "ruby -wc"
# `ruby -wc` exits 0 on warnings: fail on any output on stderr
status=0
for f in $(find tests/rb/gen tests/rb/apigen -name "*.rb" | sort); do
  out="$(ruby -wc "$f" 2>&1 >/dev/null)" || status=1
  if [ -n "$out" ]; then echo "$out"; status=1; fi
done
[ $status = 0 ]
step "rb: the printed function bodies parse back (Prism) to the trees they were printed from (tests/rb-ast, Leanto/Backend/RubyAst.lean)"
# generate Fixtures once more with the tree log on (LEANTO_RB_AST_LOG: no effect on the output); every body
# as printed and fully parenthesised must parse to the same syntax tree, parentheses dropped
rastd="$S/rb-ast"; rm -rf "$rastd"; mkdir -p "$rastd"
(cd /work/dev && LEANTO_RB_AST_LOG="$rastd/ast.log" lake exe leanto gen Fixtures --to rb --out "$rastd/gen" >/dev/null)
ruby tests/rb-ast/parse_back.rb "$rastd/ast.log"
step "minitest"
# (tests/rb/apicodec_test.rb loads the API JSON tree, whose runtime differs from
# tests/rb/gen's (--json api adds the API helpers), and one process refuses two
# runtimes: it runs on its own below)
ruby -w -e 'ARGV.each { |f| require File.expand_path(f) }' $(ls tests/rb/*_test.rb | grep -v apicodec_test.rb)
step "minitest: the API JSON codecs (their own process: the API tree's runtime)"
ruby -w tests/rb/apicodec_test.rb
step "rbs validate (sig/; minitest with RBS's runtime type checks is lane rbs, --full)"
rbs -I tests/rb/gen/sig validate > /dev/null
rbs -I tests/rb/apigen/sig validate > /dev/null
step "corpus Ruby harness (tests/corpus-harness/rb_harness_test.rb)"
ruby tests/corpus-harness/rb_harness_test.rb
step "the RubyGems gem: built by runtime/rb/pack.sh, installed offline into a clean GEM_HOME, used by generated code (tests/packaging/run-rb.sh)"
sh tests/packaging/run-rb.sh "$S"
step "ruby host project (Lean names that collide with Ruby's, two libraries: tests/rb/host/run.sh)"
sh tests/rb/host/run.sh
