# Lane rbs (--full): the Ruby behaviour tests again under RBS's runtime type
# checks against the generated signatures (sig/). It is slow (about 6.5
# minutes of CPU, 4 of them raft_test.rb), so each test method runs in a
# process of its own, $LEANTO_JOBS at once.
. tests/lanes/lib.sh
step "minitest with RBS's runtime type checks (one process per test method, $jobs at once)"
# (RBS checks nothing, silently, without the signatures)
need_dir tests/rb/gen/sig "the build lane's gen_core job: gen Fixtures --to rb (tests/lanes/gen.sh; generated when lane rb or rbs runs)"
export RBS_TEST_TARGET='Fixtures::*,Examples::*' RBS_TEST_OPT="-I tests/rb/gen/sig" RBS_TEST_LOGLEVEL=error
mkdir -p "$S/rbs"
for f in tests/rb/*_test.rb; do
  sed -n 's/^ *def \(test_[A-Za-z0-9_]*[?!]\{0,1\}\).*/\1/p' "$f" | sed "s|^|$f |"
done | sort -k1,1 -s | awk '{print ($1 ~ /raft|paxos|cases/ ? 0 : 1), $0}' | sort -n -s -k1,1 | cut -d' ' -f2- |
  xargs -P "$jobs" -L 1 sh -c '
    log="$0/rbs/$(basename "$1" .rb)-$2.log"
    if ! ruby -rrbs/test/setup "$1" -n "/^$2\$/" > "$log" 2>&1 || ! grep -q "^[1-9][0-9]* runs, .* 0 failures, 0 errors" "$log"; then
      echo "FAILED: $1 -n $2"; tail -n 40 "$log"; exit 255
    fi' "$S"
echo "rbs: $(ls "$S"/rbs/*.log | wc -l) test methods passed under RBS's runtime checks"
