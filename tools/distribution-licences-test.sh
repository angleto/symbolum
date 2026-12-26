#!/bin/sh
# Run `distribution_licences.py` against archives and jars built for the purpose, one per answer.
#
# The archive this repository builds has one answer, and the ones that matter are those it must never
# give again: no LICENSE, a jar on no list. Each case below is the sound archive with one thing wrong,
# so that what the check reports is that thing.
#
# It was also seen failing on the real ones, on 2026-12-25: `symbolum-7.0.16.tgz` and
# `symbolum-7.0.17.tgz`, as attached to their releases, exit 1 for LICENSE and for the missing list
# over 29 and 70 jars, and the 27 jars Maven Central serves for 7.0.17 are each named for
# `META-INF/LICENSE`.

set -eu

here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
subject="$here/distribution_licences.py"

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT INT TERM

harness_name=distribution-licences-test
. "$here/test-harness.sh"

failures=0

# The repository the archives are compared with, and the maker of them. The maker's arguments are
# changes to the sound archive: `drop PATH`, `write PATH TEXT`, `swap TEXT TEXT` and `append LINE` on
# the list, and `injar JAR` before a `drop` or a `write` that is about the inside of a jar.
mkdir "$work/root"
printf 'the licence\n' > "$work/root/LICENSE"
cat > "$work/make.py" <<'PY'
import io
import sys
import tarfile
import zipfile

LIST = "THIRD-PARTY-LICENCES.txt"
target, changes = sys.argv[1], sys.argv[2:]
jars = {
    "lib/own.jar": {"META-INF/LICENSE": "the licence\n", "a.class": "x"},
    "lib/plain.jar": {"b.class": "x"},
    "lib/holding.jar": {"META-INF/LICENSE": "theirs", "inner/c.class": "x"},
}
files = {
    "LICENSE": "the licence\n",
    "licences/shared.txt": "shared",
    "licences/part.txt": "part",
    "bin/run": "x",
    LIST: """The jars, and these are our own:

lib/own.jar

These are libraries of others:

lib/plain.jar
  library: org:plain:1
  licence: Apache-2.0
  as its POM declares it: Apache 2.0 <https://example.invalid>
  text: licences/shared.txt

lib/holding.jar
  library: org:holding:1
  licence: MIT
  text in the jar: META-INF/LICENSE
  read at: https://example.invalid
  part: a part of it, at inner/
    licence: BSD-3-Clause
    text: licences/part.txt
""",
}
while changes:
    verb, where = changes.pop(0), files
    if verb == "injar":
        where, verb = jars.setdefault(changes.pop(0), {}), changes.pop(0)
    first = changes.pop(0)
    if verb == "drop":
        (jars if where is files and first in jars else where).pop(first)
    elif verb == "write":
        where[first] = changes.pop(0)
    elif verb == "append":
        files[LIST] += f"\n{first}\n"
    elif verb == "swap":
        if first not in files[LIST]:
            sys.exit(f"the list does not hold: {first}")
        files[LIST] = files[LIST].replace(first, changes.pop(0))
    else:
        sys.exit(f"no such change: {verb}")


def jar(entries):
    data = io.BytesIO()
    with zipfile.ZipFile(data, "w") as made:
        for name, text in entries.items():
            made.writestr(name, text)
    return data.getvalue()


everything = {name: text.encode() for name, text in files.items()} | {name: jar(inside) for name, inside in jars.items()}
with tarfile.open(target, "w:gz") as archive:
    for name, data in everything.items():
        member = tarfile.TarInfo(f"symbolum-1/{name}")
        member.size = len(data)
        archive.addfile(member, io.BytesIO(data))
PY

ask() {
    status=0
    report=$(python3 -I "$subject" --root "$work/root" "$@" 2>&1) || status=$?
}

archive() {
    rm -f "$work/made.tgz"
    python3 -I "$work/make.py" "$work/made.tgz" "$@"
    ask archive "$work/made.tgz"
}

# One fault and no other: a case whose archive is broken in a second way would pass for that one.
only() {
    check "$1: it fails" "$status" 1
    check "$1: for one reason" "$(printf '%s\n' "$report" | grep -c .)" 1
    holds "$1: and says which" "$2"
}

echo "an archive that carries everything"
archive
check "it passes" "$status" 0
holds "it says how many jars it read" "3 jars, 1 of them our own and 2 of others"

echo "the licence of the archive"
archive drop LICENSE
only "no LICENSE" "LICENSE is not at the root"
archive write LICENSE "another licence"
only "another text under its name" "LICENSE at the root of the archive is not this repository's"

echo "the list against the jars"
archive drop THIRD-PARTY-LICENCES.txt
only "no list" "none of its 3 jars is on a list"
archive injar lib/new.jar write d.class x
only "a jar on no list" "lib/new.jar is in the archive and not on"
archive injar bin/hidden.jar write d.class x
only "a jar outside lib" "bin/hidden.jar is in the archive and not on"
archive drop lib/plain.jar
only "a line for no jar" "lib/plain.jar is on THIRD-PARTY-LICENCES.txt and not in the archive"
archive append lib/own.jar
only "a jar listed twice" "lib/own.jar is on THIRD-PARTY-LICENCES.txt more than once"

echo "what the list says of each library"
archive swap "  licence: Apache-2.0
" ""
only "no licence" "gives no licence for org:plain:1"
archive swap "  text: licences/shared.txt
" ""
only "no text" "names no text for org:plain:1"
archive drop licences/shared.txt
only "a text that is not there" "licences/shared.txt, for org:plain:1, is not in the archive"
archive write licences/shared.txt ""
only "a text with nothing in it" "licences/shared.txt, for org:plain:1, is not in the archive or is empty"
archive injar lib/holding.jar drop META-INF/LICENSE
only "a text its jar does not hold" "META-INF/LICENSE, for org:holding:1, is not inside its jar"
archive drop licences/part.txt
only "a text of a part" "licences/part.txt, for org:holding:1, a part of it, at inner/, is not in the archive"
archive swap "  read at: https://example.invalid" "  notice: licences/shared.txt"
only "a key it does not know" "a line this check cannot read: notice: licences/shared.txt"

echo "the jars of our own"
archive injar lib/own.jar drop META-INF/LICENSE
only "one with no licence, in the archive" "lib/own.jar does not carry META-INF/LICENSE"
archive injar lib/own.jar write META-INF/LICENSE "another licence"
only "one with another text under its name" "lib/own.jar: META-INF/LICENSE is not this repository's LICENSE"
archive swap "lib/plain.jar
  library: org:plain:1
  licence: Apache-2.0
  as its POM declares it: Apache 2.0 <https://example.invalid>
  text: licences/shared.txt" "lib/plain.jar"
only "a library passed off as our own" "lib/plain.jar does not carry META-INF/LICENSE"

echo "a NOTICE in the repository"
printf 'the notice\n' > "$work/root/NOTICE"
archive
check "an archive without it fails" "$status" 1
holds "at its root" "NOTICE is not at the root"
holds "and in our own jars" "lib/own.jar does not carry META-INF/NOTICE"
archive write NOTICE "the notice
" injar lib/own.jar write META-INF/NOTICE "the notice
"
check "an archive with it passes" "$status" 0
rm "$work/root/NOTICE"

echo "jars on their own, as they are published"
mkdir "$work/staged" "$work/empty"
python3 -I - "$work/staged" <<'PY'
import sys
import zipfile

for name, inside in (("good", {"META-INF/LICENSE": "the licence\n"}), ("bad", {"a.class": "x"})):
    with zipfile.ZipFile(f"{sys.argv[1]}/{name}.jar", "w") as jar:
        for path, text in inside.items():
            jar.writestr(path, text)
PY
ask jars "$work/staged"
only "a directory holding one without it" "staged/bad.jar does not carry META-INF/LICENSE"
rm "$work/staged/bad.jar"
ask jars "$work/staged"
check "a directory where each has it passes" "$status" 0
holds "and says how many it read" "1 jars, each with LICENSE"

echo "nothing to look at, which is not a pass"
ask jars "$work/empty"
check "a directory with no jar" "$status" 2
holds "it says none was looked at" "no jar was found"
archive drop lib/own.jar drop lib/plain.jar drop lib/holding.jar
check "an archive with no jar" "$status" 2
ask archive "$work/root/LICENSE"
check "a file that is no archive" "$status" 2
ask archive "$work/absent.tgz"
check "a file that is not there" "$status" 2
status=0
report=$(python3 -I "$subject" --root "$work/empty" archive "$work/made.tgz" 2>&1) || status=$?
check "a repository with no LICENSE to compare with" "$status" 2

summarise
