# Lane runtimes (run with no network; build fetched the crates it needs):
# every runtime installed with its language's tool from a local repository
# at the layout and tags of GitHub's, under two trees generated with
# --runtime package (tests/runtimes/run.sh).
. tests/lanes/lib.sh
step "every runtime installed from the repository's layout, offline (tests/runtimes/run.sh)"
sh tests/runtimes/run.sh "$S"
