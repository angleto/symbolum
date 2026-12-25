"""Whether what leaves this repository carries its licences: the distribution, and the published jars.

    python3 -I tools/distribution_licences.py archive symbolum-VERSION.tgz
    python3 -I tools/distribution_licences.py jars DIRECTORY_OR_JAR...

`archive` opens the distribution as a person who downloaded it would and asks: is LICENSE at its root,
the same bytes as this repository's; is every jar in it on THIRD-PARTY-LICENCES.txt, once; is every
jar on that list in the archive; and is every text the list names where it says, in the archive or
inside the jar. `jars` asks of each jar of our own whether META-INF/LICENSE is that same file. Where a
NOTICE stands beside LICENSE in the repository, both are asked for it as well.

It reads the finished file and not the build, because the build can only say what it meant to put in.
Up to 7.0.17 every archive was published without a licence text and nothing said so. It shares no
code with `project/ThirdParty.scala`, which writes the list: a check that borrowed the generator's
reading would agree with it.

WHAT IT DOES NOT SAY: that the licence written beside a library is the right one, or that a notice is
complete. It says that each library has a licence and a text, and that they are there.

THREE ANSWERS. Everything asked for is there: 0. Something is not: 1, with every fault named. The
question could not be put, the file being unreadable or holding no jar at all: 2, because an archive
in which nothing was looked at must not read as one in which nothing was wrong.
"""

from __future__ import annotations

import argparse
import io
import sys
import tarfile
import zipfile
from collections.abc import Iterable
from dataclasses import dataclass, field
from pathlib import Path

LIST = "THIRD-PARTY-LICENCES.txt"
OUR_FILES = ("LICENSE", "NOTICE")
KEYS = ("library", "licence", "as its POM declares it", "text", "text in the jar", "read at", "part")


class Unreadable(Exception):
    """The question could not be put."""


@dataclass
class Work:
    """A library, or somebody else's work inside one: what the list says of it."""

    name: str
    licence: str = ""
    texts: list[str] = field(default_factory=list)
    texts_in_jar: list[str] = field(default_factory=list)


@dataclass
class Entry:
    """A jar on the list. `library` is empty for our own, which the list names and says no more of."""

    path: str
    library: str = ""
    works: list[Work] = field(default_factory=list)


def ours(root: Path) -> dict[str, bytes]:
    """The files of the repository that every copy has to carry: LICENSE, and NOTICE if there is one."""
    files = {name: (root / name).read_bytes() for name in OUR_FILES if (root / name).is_file()}
    if not files.get("LICENSE"):
        raise Unreadable(f"{root} holds no LICENSE to compare with")
    return files


def read_list(text: str) -> tuple[list[Entry], list[str]]:
    """The entries of the list, and every line of it that could not be read as one."""
    entries: list[Entry] = []
    faults: list[str] = []
    for line in text.splitlines():
        if line.startswith("lib/"):
            entries.append(Entry(line.strip()))
            continue
        if not line.startswith("  ") or not entries:
            continue
        key, colon, value = line.strip().partition(": ")
        entry = entries[-1]
        if not colon or key not in KEYS or not value:
            faults.append(f"{LIST}: under {entry.path}, a line this check cannot read: {line.strip()}")
        elif key == "library":
            entry.library = value
            entry.works.append(Work(value))
        elif not entry.works:
            faults.append(f"{LIST}: {entry.path} gives `{key}` before it names its library")
        elif key == "part":
            entry.works.append(Work(f"{entry.library}, {value}"))
        elif key == "licence":
            entry.works[-1].licence = value
        elif key == "text":
            entry.works[-1].texts.append(value)
        elif key == "text in the jar":
            entry.works[-1].texts_in_jar.append(value)
    return entries, faults


def jar_contents(name: str, data: bytes) -> zipfile.ZipFile:
    try:
        return zipfile.ZipFile(io.BytesIO(data))
    except zipfile.BadZipFile as error:
        raise Unreadable(f"{name} is not a jar: {error}") from error


def our_jar_faults(name: str, jar: zipfile.ZipFile, files: dict[str, bytes]) -> list[str]:
    """What a jar of our own lacks."""
    held = set(jar.namelist())
    faults = []
    for file, expected in files.items():
        inside = f"META-INF/{file}"
        if inside not in held:
            faults.append(f"{name} does not carry {inside}")
        elif jar.read(inside) != expected:
            faults.append(f"{name}: {inside} is not this repository's {file}")
    return faults


def work_faults(work: Work, jar: zipfile.ZipFile, archive: dict[str, bytes]) -> list[str]:
    """What is missing of a library, or of a part of one."""
    faults = []
    if not work.licence:
        faults.append(f"{LIST} gives no licence for {work.name}")
    if not work.texts and not work.texts_in_jar:
        faults.append(f"{LIST} names no text for {work.name}")
    faults += [f"{text}, for {work.name}, is not in the archive or is empty" for text in work.texts if not archive.get(text)]
    held = set(jar.namelist())
    faults += [
        f"{text}, for {work.name}, is not inside its jar or is empty"
        for text in work.texts_in_jar
        if text not in held or not jar.read(text)
    ]
    return faults


def read_archive(path: Path) -> dict[str, bytes]:
    """Every file of the archive by its path under the one directory it unpacks into."""
    try:
        with tarfile.open(path, "r:*") as archive:
            files = {
                member.name.removeprefix("./"): opened.read()
                for member in archive
                if member.isfile() and (opened := archive.extractfile(member)) is not None
            }
    except (OSError, tarfile.TarError) as error:
        raise Unreadable(f"{path} could not be opened: {error}") from error
    tops = {name.split("/", 1)[0] for name in files}
    if len(tops) != 1:
        raise Unreadable(f"{path} unpacks into {len(tops)} things and not into one directory")
    return {name.split("/", 1)[1]: data for name, data in files.items() if "/" in name}


def archive_faults(path: Path, files: dict[str, bytes]) -> tuple[list[str], str]:
    """Every fault of the archive, and the sentence that says what was read."""
    archive = read_archive(path)
    jars = sorted(name for name in archive if name.endswith(".jar"))
    if not jars:
        raise Unreadable(f"{path} holds no jar")

    faults = []
    for file, expected in files.items():
        if file not in archive:
            faults.append(f"{file} is not at the root of the archive")
        elif archive[file] != expected:
            faults.append(f"{file} at the root of the archive is not this repository's")

    if LIST not in archive:
        faults.append(f"{LIST} is not in the archive, so none of its {len(jars)} jars is on a list")
        return faults, ""

    entries, unread = read_list(archive[LIST].decode("utf-8"))
    faults += unread
    listed = [entry.path for entry in entries]
    faults += [f"{jar} is in the archive and not on {LIST}" for jar in jars if jar not in listed]
    faults += [f"{name} is on {LIST} more than once" for name in sorted({n for n in listed if listed.count(n) > 1})]

    for entry in entries:
        if entry.path not in archive:
            faults.append(f"{entry.path} is on {LIST} and not in the archive")
            continue
        jar = jar_contents(entry.path, archive[entry.path])
        if entry.library:
            for work in entry.works:
                faults += work_faults(work, jar, archive)
        else:
            faults += our_jar_faults(entry.path, jar, files)

    own = sum(1 for entry in entries if not entry.library)
    return faults, f"{len(jars)} jars, {own} of them our own and {len(jars) - own} of others, each on the list with its texts"


def find_jars(paths: Iterable[Path]) -> list[Path]:
    found = []
    for path in paths:
        if path.is_dir():
            found += sorted(path.rglob("*.jar"))
        elif path.is_file():
            found.append(path)
        else:
            raise Unreadable(f"{path} does not exist")
    if not found:
        raise Unreadable("no jar was found, so none was looked at")
    return found


def main(arguments: list[str]) -> int:
    parser = argparse.ArgumentParser(description="Whether the distribution and the published jars carry their licences.")
    parser.add_argument(
        "--root",
        type=Path,
        default=Path(__file__).resolve().parent.parent,
        help="where LICENSE, and NOTICE if there is one, are read from; this checkout by default",
    )
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("archive", help="the distribution, a .tgz").add_argument("path", type=Path)
    commands.add_parser("jars", help="jars of our own, or directories holding them").add_argument("paths", type=Path, nargs="+")
    asked = parser.parse_args(arguments)

    try:
        files = ours(asked.root)
        if asked.command == "archive":
            faults, read = archive_faults(asked.path, files)
        else:
            jars = find_jars(asked.paths)
            faults = [fault for jar in jars for fault in our_jar_faults(str(jar), jar_contents(str(jar), jar.read_bytes()), files)]
            read = f"{len(jars)} jars, each with {' and '.join(files)}"
    except Unreadable as error:
        print(f"distribution_licences: {error}", file=sys.stderr)
        return 2

    if faults:
        for fault in faults:
            print(f"distribution_licences: {fault}", file=sys.stderr)
        return 1
    print(f"distribution_licences: {read}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
