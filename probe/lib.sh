# Sourced: what every script here counts, and how an answer is kept and compared.
bad=0; passed=0
ok() { if [ "$1" = 0 ]; then echo "PASS $2"; passed=$((passed+1)); else echo "FAIL $2"; bad=$((bad+1)); fi; }
now() { date +%s; }
fact() { echo "SEEN $*"; }
# The checker prints on the error stream, once a minute, what it is doing, in lines of its own.
without_status() { grep -av '^\[symbolum' "$1" > "$1.kept"; }
# one ROUND COMMAND NAME DIRECTORY ARGUMENTS
one() {
  local at=$O/$1 command=$2 name=$3 cwd=$4 args=$5; mkdir -p "$at"
  ( cd "$D/$cwd" && eval "set -- $args" && "$B/$command" "$@" ) > "$at/$name.out" 2> "$at/$name.err" < /dev/null; echo $? > "$at/$name.rc"
}
ask_all() { # ROUND COMMAND HOW_MANY_AT_ONCE FILE
  export -f one; export O D B
  while IFS=$'\t' read -r name cwd args; do printf '%s\0%s\0%s\0' "$name" "$cwd" "$args"; done < "$4" |
    xargs -0 -n 3 -P "$3" bash -c 'one "$0" "$1" "$2" "$3" "$4"' "$1" "$2"
}
same() { # ROUND NAME [AGAINST]: the three are those of the cold answer
  local w=$O/$1/$2 c=$O/${3:-cold}/$2
  without_status "$w.err"; without_status "$c.err"
  cmp -s "$w.out" "$c.out" && cmp -s "$w.err.kept" "$c.err.kept" && [ "$(cat "$w.rc")" = "$(cat "$c.rc")" ]
}
compare_all() { # ROUND FILE
  local n=0 off=0 name
  while IFS=$'\t' read -r name _; do n=$((n+1)); same "$1" "$name" || { off=$((off+1)); echo "DIFFERS $1 $name: status $(cat "$O/$1/$name.rc") and cold $(cat "$O/cold/$name.rc")"
      diff "$O/cold/$name.out" "$O/$1/$name.out" | head -8; diff "$O/cold/$name.err.kept" "$O/$1/$name.err.kept" | head -8; }; done < "$2"
  [ "$off" = 0 ]; ok $? "$1: $n questions, $off differ from the cold answer in a byte, on either stream, or in the status"
}
serve() { # the kept process, started in the root directory; its error stream in $O/serve.err
  ( cd / && exec "$B/symbolum-recheck" --serve "$@" ) 2>> "$O/serve.err" & kept=$!
  local n=0; until "$B/symbolum-recheck" --status 2>/dev/null | grep -q ': ready'; do kill -0 $kept 2>/dev/null || { echo "FAIL the process ended"; tail -5 "$O/serve.err"; return 1; }; sleep 1; n=$((n+1)); [ $n -gt 900 ] && return 1; done
  java_pid=$("$B/symbolum-recheck" --status | sed -E 's/^process ([0-9]+),.*/\1/')
}
finish() { echo "verdict: $passed passed, $bad failed"; [ "$bad" = 0 ]; }
