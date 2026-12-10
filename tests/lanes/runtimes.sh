# Lane runtimes (run with no network; build fetched the crates it needs):
# every runtime installed with its language's tool from a local repository
# at the layout and tags of GitHub's, under two trees generated with
# --runtime package (tests/runtimes/run.sh); the PyPI piece of bin/verify-release
# against a local index (tests/packaging/verify-pypi.sh) and a stub of
# RubyGems' versions API (tests/packaging/verify-rubygems.sh).
. tests/lanes/lib.sh
step "every runtime installed from the repository's layout, offline (tests/runtimes/run.sh)"
sh tests/runtimes/run.sh "$S"
step "bin/verify-release's PyPI piece against a local index: installs, skips, fails (tests/packaging/verify-pypi.sh)"
bash tests/packaging/verify-pypi.sh "$S"
step "bin/verify-release's RubyGems piece against a stub API: installs, skips, fails (tests/packaging/verify-rubygems.sh)"
bash tests/packaging/verify-rubygems.sh "$S"
step "bin/verify-release's crates.io piece against a stub index: installs, skips, fails (tests/packaging/verify-crates.sh)"
bash tests/packaging/verify-crates.sh "$S"
