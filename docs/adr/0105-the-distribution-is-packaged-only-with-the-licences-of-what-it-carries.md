# 0105. The distribution is packaged only with the licences of what it carries

- **Status:** proposed
- **Date:** 2026-12-25

## Context

`symbolum-VERSION.tgz` is a copy of this software and of every library it runs on. Each of those
licences lets anyone pass the library on and asks for something in return: Apache 2.0 for a copy of
itself and of the work's NOTICE, the BSD and MIT licences for their own copyright line and text, the
AGPL for its text beside the program.

**None of it was there.** Read on 2026-12-25, the archives of 7.0.16 and 7.0.17 hold `bin` and `lib`
and nothing else. Of the 59 libraries of others in 7.0.17, 15 have a licence in their own jar, 2 have
only a page that names the wrong one, and 42 have none. Symbolum's own jars had none either, in the
archive or on Maven Central, where all 27 files of 7.0.17 were opened.

**And the count moves without anybody deciding it.** The archive of 7.0.16 has 29 jars and that of
7.0.17 has 70: one dependency was added, Temporal's SDK, and it brought gRPC, Netty, Jackson, Guava
and the rest. A list written by hand would have been wrong the day it was needed.

## Decision

**The list is generated when the distribution is packaged.** It starts from the jars being packaged
and not from the declared dependencies, and takes each one's coordinates and declared licence from
sbt's resolution, its notices from the jar. The archive carries `LICENSE`, `THIRD-PARTY-LICENCES.txt`,
the texts the list names under `licences/`, and `NOTICE` when the repository has one.

**A library that cannot be accounted for stops the packaging.** That is: a licence this build does not
know, none declared, a notice that is neither in the jar nor recorded, or a jar the resolution does not
know. The licences known are a closed list in `project/ThirdParty.scala`, and the EPL is not on it,
because `docs/adr/0076` found it unusable here on its own.

**What a machine cannot read is recorded in one file**, `modules/dist/licences/recorded.txt`, with its
source and its reason: a text the jar leaves out, a choice between two licences, somebody else's work
inside a jar. An entry names the version it was read at. When that version moves the packaging stops,
because a notice is a fact about a version, and carrying last year's would look the same as carrying
the right one.

**Every jar of ours holds `META-INF/LICENSE`**, main, sources and documentation.

**The finished files are read again by something else.** `tools/distribution_licences.py` opens the
archive and the published jars and shares no code with the generator. CI runs it on every build, and
publishing runs it before anything is sent to Maven Central or attached to a release.

## Consequences

Moving a library with an entry now costs a reading of its licence at the new version. On the day this
was written 37 of the 59 have one. The 22 others move freely, unless their licence does.

A dependency with an unknown licence is found when the archive is packaged, which CI does, and not
when it is added.

**It does not make the list complete about what is inside a jar.** The parts recorded were found by the
names of packages and by the headers of the published sources, over the jars of 7.0.17. A class copied
into a library without either is not on the list, and a new part arriving in a new version of a library
with no entry is seen by nobody.

**It does not say a declared licence is true.** A POM is believed unless an entry says otherwise.

## Alternatives rejected

**A plugin that reports licences.** `sbt-license-report` lists what the resolution declares and can
fail on a licence outside an allowed set, which is the half that already worked: for these 59 every POM
or its parent declares something. Its sources open no jar, so it says nothing of the 42 without a text.

**One file with every notice pasted in, kept by hand.** It is what most distributions do, and nothing
says when it stops being true.

**Copying every text out of the jars as well.** The jars are in the archive with their texts in them.
The list says where, and the check opens the jar to see that it is so.

**Failing only in the check, and packaging anyway.** The check cannot know what the resolution knew. It
says that a jar is not on the list, and the packaging says which licence it could not place.
