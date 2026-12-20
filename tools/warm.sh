#!/bin/sh
# Check the development being written against a standard chain built once and kept.
#
#   tools/warm.sh serve         compile, build the chain once, and stay
#   tools/warm.sh check         what the sources say now, up to the last development edited
#   tools/warm.sh check --all   the same, to the end of the chain
#   tools/warm.sh stop          end the server
#
# Exit code of `check`: 0 it builds, 1 it does not build or does not compile, 2 nothing was run, 3 no
# server. A pass is for writing a proof: `tools/sbt test` is what says the proof is in, and
# `docs/adr/0096` says what this does not see.
#
# The server is a plain `java` and not a command run under sbt, so it holds no place in the machine's
# build queue while it waits. One per checkout: its socket is under the checkout's own `target/`.
set -eu
ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
KEPT="$ROOT/target/warm"
usage() { sed -n '4,7s/^# *//p' "$0" >&2; exit 2; }
ask() {
  [ -f "$KEPT/java.args" ] || { echo "no server has been started in this checkout: tools/warm.sh serve" >&2; exit 3; }
  # From inside the directory, because a Unix socket's path is held to about a hundred bytes.
  cd "$KEPT" && exec java "@java.args" garden.xeno.symbolum.warm.Server ask . "$1"
}
case "${1:-}" in
  serve)
    [ $# -eq 1 ] || usage
    (cd "$ROOT" && "$ROOT/tools/sbt" -batch warm/warmLauncher)
    cd "$KEPT" && exec java "@java.args" "@serve.args" ;;
  check)
    case "${2:-}" in
      "") ask check ;;
      --all) ask all ;;
      *) usage ;;
    esac ;;
  stop) ask stop ;;
  *) usage ;;
esac
