# 0103. A release asks for the verdict CI gave its commit, and builds its own artifacts

- **Status:** proposed
- **Date:** 2026-12-25

## Context

The publish workflow runs the whole suite on the commit it is about to release, and CI runs it on
the same commit. The question is whether the second run is worth having or whether a release should
start from a green run of CI.

**The premise it was asked under, that CI has already seen the commit green, holds for some releases
and not for others, and what decides is when the publish run was started.** The twelve that succeeded
between 2026-11-11 and 2026-12-22:

| releases | started | CI on that commit when the publish began |
|---|---|---|
| 7.0.6 to 7.0.9 | by hand, all four on 2026-12-06 | green, for 13, 8 and 3 days and for 2 h 43 min |
| 7.0.5 | by hand | no verdict: the time limit had cancelled its coverage job 17 minutes before |
| 7.0.10 to 7.0.16 | by the push of the tag | no verdict yet: in six the two workflows were created within twelve seconds of each other, and in 7.0.11 CI came two hours later |

The four are tags pushed before a tag started this workflow. Since it does, one release of eight has
found CI green: 7.0.17, on the day of this record, whose tag was pushed a minute after CI ended.

The commit is read from the log of the publish job, which names what it checked out. A run dispatched
by hand reports as its own the tip of the branch, and for those four that is another commit.

So for the four, and for 7.0.17, the suite in the publish workflow was a second answer to a question
already answered, and held the release for between 21 and 51 minutes. For the other eight it was the
only verdict the release waited for. In both cases it is narrower than CI's:

- **7.0.10 was published while CI went red on its commit**: the coverage floor of one module, the
  coverage of the change, and prose that still counted an enumeration. None of the three is in the
  suite.
- The publish job names no `lean` binary, so the eight tests of `modules/lean` that need one have
  been cancelled in every release since that module landed, where CI requires them.
- The suite has never stopped a release. Of the fifteen publish runs made so far two failed, one
  installing sbt and one attaching the tarball, and the suite was green in the fourteen it ran in.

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

Minutes, over the twelve runs of the table above. "Without the outlier" leaves out 113 minutes that
one property of `ExactSpec` spent in the release of 7.0.15.

| | median | longest | longest without the outlier |
|---|---|---|---|
| publish, whole job | 34.5 | 156 | 56 |
| of which the suite | 26 | 137 | 51 |
| of which everything else | 4 | 18.5 | 18.5 |
| CI, first job to last, 61 runs green at the first attempt | 47 | 130 | not separated |

**Running the suite again** costs 26 minutes of a runner that is not billed, and the release is out
in about 35.

**Asking CI** spends none of those minutes, and the release is out sooner or later according to when
the tag is pushed. On a commit CI has finished with, the suite is what goes and nothing is waited
for. On a tag pushed with the line there is all of CI to wait for, which is longer than the publish
job: its coverage job alone has a median of 44. Replayed over the twelve, with the end of CI, where it
came after, plus what that release spent outside the suite:

| tag | when it would have been out, against when it was |
|---|---|
| 7.0.5 | not until somebody ran again a coverage job the time limit had taken, which nobody did |
| 7.0.6, 7.0.7, 7.0.8, 7.0.9 | 51, 29, 31 and 23 minutes earlier |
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
holds a release back until somebody runs it again. That is two of the twelve, 7.0.5 and 7.0.16: the
publish suite was green on both, and CI was green on 7.0.16 when it was run again.

## Why the second

What a release needs is the answer of every gate the line has, and no copy of one gate gives it. The
one failure on record is on this side, a release that went out over a red CI, and there is none on
the other, a commit that CI passed and the publish suite refused.

The minutes are not the reason, and they do not all point one way. They favour asking where the tag
follows a green CI, and they are against it where the tag is pushed before CI has answered, as it was
in seven of the eight releases that a tag started. Accepting this makes the first the quick road and
the second the slow one.

The strongest objection is the class files, and it is conceded rather than answered. What a second
compilation can change is what the compiler does with the same sources, which is the thing
reproducible builds are about and which nothing here measures. Anyone who weighs that above the gates
of CI should reject this record and keep the suite.

## What accepting it asks for

- The workflow finds the CI run whose commit is the tag's and whose event is the push, waits for it
  under a limit, and refuses on anything but success, naming the run. A tag whose commit has no run,
  which 7.0.11 was for two hours, is refused with the command that starts one. The commit is the one
  checked out and never `github.sha`, which on a run dispatched by hand is the tip of the branch: the
  four of 2026-12-06 would have asked about a commit they were not publishing.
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
