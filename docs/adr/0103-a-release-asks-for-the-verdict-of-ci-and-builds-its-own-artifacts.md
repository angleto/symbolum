# 0103. A release asks for the verdict CI gave its commit, and builds its own artifacts

- **Status:** proposed
- **Date:** 2026-12-25

## Context

The publish workflow runs the whole suite on the commit it is about to release, and CI runs it on
the same commit. The question is whether the second run is worth having or whether a release should
start from a green run of CI.

**The premise it was asked under does not hold.** It was that CI has already seen the commit green.
Of the twelve publish runs that succeeded between 2026-11-11 and 2026-12-22, CI had finished green on
the commit before the publish began in none. A release is a push of the line and a push of a tag, and
in six of the seven that a tag started the two workflows began within twelve seconds of each other;
in the seventh CI began two hours after.

So the suite in the publish workflow is not a repetition of a verdict. It is the only one a release
waits for, and it is narrower than CI's:

- **7.0.10 was published while CI went red on its commit**: the coverage floor of one module, the
  coverage of the change, and prose that still counted an enumeration. None of the three is in the
  suite.
- The publish job names no `lean` binary, so the eight tests of `modules/lean` that need one have
  been cancelled in every release since that module landed, where CI requires them.
- The suite has never stopped a release. Of the fourteen publish runs ever made two failed, one
  installing sbt and one attaching the tarball, and the suite was green in the thirteen it ran in.

## Decision, proposed and not applied

**The publish workflow asks for the verdict of the CI run of the same commit, refuses to go on
without a green one, and builds what it publishes itself from the tag. It does not run the suite.**

What it takes from CI is the verdict and not the jars, and that is a measurement. The `build` job of
run 51034278187, on the commit of 7.0.16, uploaded `symbolum-kernel_3-0.0.0+1-1af40d04.jar`: its
checkout has no tag, so the version is not the release's. The upload holds no pom, no sources, no
signature and no tarball, and expires after seven days. That job is also a second checkout with a
build of its own, so its jars are not the classes the suite ran on either.

Until this is accepted the workflow is what it was, and runs the suite.

## What each road costs

Minutes, over the runs named above. "Without the outlier" leaves out 113 minutes that one property of
`ExactSpec` spent in the release of 7.0.15.

| | median | longest | longest without the outlier |
|---|---|---|---|
| publish, whole job | 34.5 | 156 | 56 |
| of which the suite | 26 | 137 | 51 |
| of which everything else | 4 | 18.5 | 18.5 |
| CI, first job to last, 61 runs green at the first attempt | 47 | 130 | not separated |

**Running the suite again** costs 26 minutes of a runner that is not billed, and the release is out
in about 35.

**Asking CI** saves those minutes and is not faster: CI takes longer than the publish job, since its
coverage job alone has a median of 44. Replayed over the seven tags, with the end of CI plus what
that release spent outside the suite:

| tag | when it would have been out, against when it was |
|---|---|
| 7.0.10 | never: refused, CI was red |
| 7.0.11 | 2 h 26 min later, CI having begun two hours after |
| 7.0.12, 7.0.13, 7.0.14 | 22, 28 and 52 minutes later |
| 7.0.15 | 1 h 15 min earlier, the outlier being in the publish run |
| 7.0.16 | 11 hours later, until somebody ran again a coverage job the time limit had taken |

## What each road does not guarantee

**Running the suite again** does not say that the commit passed CI. The floors, the coverage of the
change, the links of the documentation, the trailers and the prose that counts are all outside it,
and 7.0.10 is that gap used.

**Asking CI** does not say that the classes published are the classes tested. Today they are: the
suite and the signing share one checkout and one compilation. After it they are two compilations of
one commit, on two runners, by a JDK whose major version is pinned and whose patch is not. It also
makes a release depend on every job of CI being sound, so a defect that takes a job to its time limit
holds a release back until somebody runs it again.

## Why the second

What a release needs is the answer of every gate the line has, and no copy of one gate gives it. The
one failure on record is on this side, a release that went out over a red CI, and there is none on
the other, a commit that CI passed and the publish suite refused. The minutes are not the reason:
they are not saved in wall clock and nobody is billed for them.

The strongest objection is the class files, and it is conceded rather than answered. What a second
compilation can change is what the compiler does with the same sources, which is the thing
reproducible builds are about and which nothing here measures. Anyone who weighs that above the gates
of CI should reject this record and keep the suite.

## What accepting it asks for

- The workflow finds the CI run whose commit is the tag's and whose event is the push, waits for it
  under a limit, and refuses on anything but success, naming the run. A tag whose commit has no run,
  which 7.0.11 was for two hours, is refused with the command that starts one.
- The job's time limit is taken again: it would be the wait and not the suite.
- The step that sends to Maven Central stays last, after the tarball is built, as it is now.

## Alternatives rejected

**Take the jars of the green run.** They carry the wrong version, and nothing else a release sends
comes with them. Making CI build them right would mean that every push builds a signed release that
nobody asked for.

**Do both, ask CI and run the suite again.** It guarantees the most, and the suite in it answers a
question that the same commit has answered on the same kind of runner. What it would add is the
classes, which is better asked directly: compare them.

**Leave the workflow and add the missing gates to it.** Every gate would then have two sites, and the
one in this workflow would be read only on the day of a release.
