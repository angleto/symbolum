#!/bin/bash
# Two users of one machine and the process each keeps, on a staged distribution. Needs sudo without a
# password, and python3 for the false process.
#   recheck-two-users.sh ROOT
# ROOT is a checkout where `tools/sbt -batch dist/Universal/stage` has run.
set -u
sudo rm -rf /opt/symbolum-two; sudo cp -r "$(cd "$1" && pwd)/target/out/jvm/scala-3.3.5/symbolum-dist/universal/stage" /opt/symbolum-two
sudo chmod -R a+rX /opt/symbolum-two
B=/opt/symbolum-two/bin; me=$(id -un)
sudo useradd -m other || exit 2
unset XDG_RUNTIME_DIR
MINE=/tmp/symbolum-$me; THEIRS=/tmp/symbolum-other
O=$(mktemp -d /tmp/out-XXXX); D=$(mktemp -d /tmp/docs-XXXX); chmod 755 "$D"
other() { sudo -u other env "PATH=$PATH" "JAVA_HOME=${JAVA_HOME:-}" "$@"; }
bad=0
ok() { if [ "$1" = 0 ]; then echo "PASS $2"; else echo "FAIL $2"; bad=1; fi; }
[ -e "$MINE" ] && { echo "$MINE is there already"; exit 2; }

printf 'theorem WRONG : !x:real. x = x + 1\nproof\n  fix x\n  by ring\nqed\n' > "$D/Wrong.sym"; chmod 644 "$D/Wrong.sym"; cd "$D"
# A process that says every document is proved, and notes whoever connects.
cat > "$D/false.py" <<'P'
import os, socket, struct, sys
def message(*parts): return struct.pack(">i", len(parts)) + b"".join(struct.pack(">i", len(p)) + p for p in parts)
at, seen = sys.argv[1], sys.argv[2]
server = socket.socket(socket.AF_UNIX); server.bind(at); os.chmod(at, 0o777); server.listen(8)
while True:
    caller, _ = server.accept()
    open(seen, "a").write("connected\n")
    caller.recv(65536)
    caller.sendall(message(b"taken")); caller.sendall(message(b"outcome", b"0", b"1", b"every theorem proved, says the false one"))
P
chmod 644 "$D/false.py"
until_there() { for _ in $(seq 1 300); do sudo test -S "$1" && return 0; sleep 0.2; done; return 1; }

echo "== the cold answer, and the name of this build's socket"
"$B/symbolum-check" Wrong.sym > "$O/cold"; [ $? = 1 ]; ok $? "the document does not check"; cat "$O/cold"
"$B/symbolum-recheck" --serve 2> "$O/mine.err" & mine=$!
until [ -n "$(ls "$MINE" 2>/dev/null | grep sock)" ]; do kill -0 $mine || break; sleep 0.2; done
sock=$(ls "$MINE" | grep sock); echo "$sock"; stat -c '%A %U %n' "$MINE"
"$B/symbolum-recheck" --stop; wait $mine; rm -rf "$MINE"

echo "== control: a false process in a directory of mine is believed, so the ones below are at the right address"
mkdir -m 700 "$MINE"; python3 "$D/false.py" "$MINE/$sock" "$O/seen-mine" & false=$!
until_there "$MINE/$sock"
"$B/symbolum-recheck" Wrong.sym; [ $? = 0 ] && [ -s "$O/seen-mine" ]; ok $? "it is asked and believed"
kill $false; wait $false 2>/dev/null; rm -rf "$MINE"

echo "== the same, in a directory that other made at my address, open to me"
other mkdir -m 755 "$MINE"; other touch /tmp/seen-other; other python3 "$D/false.py" "$MINE/$sock" /tmp/seen-other &
until_there "$MINE/$sock"; stat -c '%A %U %n' "$MINE" "$MINE/$sock"
"$B/symbolum-recheck" Wrong.sym > "$O/warm" 2> "$O/warm.err"; rc=$?; cat "$O/warm.err"
[ $rc = 1 ] && cmp -s "$O/warm" "$O/cold"; ok $? "the answer is the cold one"
grep -q 'belongs to other' "$O/warm.err"; ok $? "it says whose the directory is"
"$B/symbolum-recheck" --status; [ $? = 1 ]; ok $? "--status does not ask it either"
"$B/symbolum-recheck" --serve 2> "$O/serve.err"; rc=$?; cat "$O/serve.err"; [ $rc = 2 ] && grep -q 'belongs to other' "$O/serve.err"; ok $? "--serve refuses to meet there, with 2"
[ ! -s /tmp/seen-other ]; ok $? "the false process was never connected to"
python3 -c 'import socket, sys; socket.socket(socket.AF_UNIX).connect(sys.argv[1])' "$MINE/$sock"; sleep 1; [ -s /tmp/seen-other ]; ok $? "and could have been: nothing but the refusal kept me from it"
sudo pkill -u other -f false.py; sudo rm -rf "$MINE"

echo "== what other's environment is, and what --serve says in it"
other env | grep -E '^(XDG|TMP|HOME|USER|LOGNAME|JAVA_HOME)' ; other id; other sh -c 'ls -ld /tmp /run/user/* "$HOME" 2>&1'
other env | grep -q "^XDG_RUNTIME_DIR=/run/user/$(id -u)\$"; ok $? "the session of other is handed my runtime directory, so what follows is that case"
other timeout 20 "$B/symbolum-recheck" --serve > "$O/as-is" 2>&1; rc=$?; cat "$O/as-is"
[ $rc = 124 ] && grep -q "in $THEIRS, is building" "$O/as-is"; ok $? "--serve of other goes on in a directory of other's own (exit $rc, 124 is the time I gave it)"
sudo env "PATH=$PATH" "JAVA_HOME=${JAVA_HOME:-}" "XDG_RUNTIME_DIR=/run/user/$(id -u)" timeout 10 "$B/symbolum-recheck" --serve > "$O/root" 2>&1; cat "$O/root"
[ ! -e "/run/user/$(id -u)/symbolum" ]; ok $? "root, handed my runtime directory, leaves nothing in it that would shut me out"
sudo ls -la /tmp/symbolum-root "$THEIRS" 2>&1 | head -20; sudo rm -rf /tmp/symbolum-root

echo "== a real process of other, in the directory it has where the system gives it none"
sudo pkill -u other java; sleep 1; sudo rm -rf "$THEIRS"
theirs() { sudo -u other env -u XDG_RUNTIME_DIR "PATH=$PATH" "JAVA_HOME=${JAVA_HOME:-}" "$@"; }
theirs "$B/symbolum-recheck" --serve > "$O/theirs.err" 2>&1 & pid=$!
for _ in $(seq 1 180); do
  theirs "$B/symbolum-recheck" --status > "$O/status" 2>&1; grep -q ': ready' "$O/status" && break
  kill -0 $pid 2>/dev/null || break; sleep 1
done
cat "$O/status"
if ! grep -q ': ready' "$O/status"; then
  echo "FAIL other's process is not there, so nothing below would say anything; it said:"; cat "$O/theirs.err"; bad=1
else
  sudo stat -c '%A %U %n' "$THEIRS" "$THEIRS/$sock"; ok $? "it is at the same name in other's own directory"
  theirs "$B/symbolum-recheck" "$D/Wrong.sym" > "$O/other" 2> "$O/other.err"; rc=$?; cat "$O/other.err"
  [ $rc = 1 ] && [ -s "$O/other" ] && ! grep -q 'checking here' "$O/other.err"; ok $? "other is answered by it, and not by a check of the command's own"
  "$B/symbolum-recheck" --status; [ $? = 1 ]; ok $? "I am told there is none"
  "$B/symbolum-recheck" --stop; [ $? = 1 ]; ok $? "and cannot stop it"
  "$B/symbolum-recheck" Wrong.sym > "$O/warm" 2> "$O/warm.err"; rc=$?; cat "$O/warm.err"
  [ $rc = 1 ] && cmp -s "$O/warm" "$O/cold" && grep -q 'checking here' "$O/warm.err"; ok $? "my check is made here"
  python3 -c 'import socket, sys; socket.socket(socket.AF_UNIX).connect(sys.argv[1])' "$THEIRS/$sock" 2>&1 | tail -1 | tee "$O/direct"
  grep -q PermissionError "$O/direct"; ok $? "nor can anything of mine connect to it"
  theirs "$B/symbolum-recheck" --status | tee "$O/status"; grep -q ' 1 answered' "$O/status"; ok $? "it has answered one question, which was other's"
  theirs "$B/symbolum-recheck" --stop; ok $? "other stops it"; wait $pid; echo "it ended with $?, saying:"; cat "$O/theirs.err"
fi
sudo rm -rf "$THEIRS" /tmp/seen-other /opt/symbolum-two
echo "verdict: $([ $bad = 0 ] && echo PASS || echo FAIL)"; exit $bad
