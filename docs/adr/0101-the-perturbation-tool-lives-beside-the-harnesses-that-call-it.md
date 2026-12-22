# 0101. The perturbation tool lives beside the harnesses that call it

- **Status:** proposed
- **Date:** 2026-12-22
- **Revises:** 0034, in one of its rejected alternatives. Its decision, that a harness is versioned
  and a measurement probe is not, stands.

## Context

`docs/adr/0034` versioned the perturbation harnesses and left out the tool they all call, the one
that substitutes a string, runs a command and restores the bytes. Each harness asked for its path in
`PERTURB` and refused without it. The argument was a likeness: the tool belongs to the machine, as
the build wrapper of `tools/sbt` does, and a second convention for one kind of dependency is worse
than one.

**The likeness does not hold, and that is what was wrong in 0034.** A checkout with no build wrapper
still builds, since `tools/sbt` says so and runs `sbt`. A checkout with no perturbation tool could
run no harness at all. One is an optional policy of the machine, the other is half of the
instrument, and the half that was missing is the one that edits tracked files.

What it cost was seen rather than predicted. Every session wrote or copied a tool of its own. One
copy was overwritten by another session's while in use, and one ignored TERM and left a source
perturbed.

## Decision

**The tool is `tools/verify/perturb.sh`, and every harness calls it by its path in the checkout.**
`PERTURB` is gone. The calling form is the one the harnesses already used.

**Only `green` and `red` are evidence.** A refusal, a restore that failed, a budget stop and a run a
signal ended each have a verdict and an exit status of their own, because a build killed while it
waited in a queue exits non-zero and was readable as a guard that fired.

**The tool is tested and the harnesses are still not run.** `tools/perturb-test.sh` runs in CI
against stubs, covers the ways a run can end, and fails naming any harness that does not call the
tool by its path. 0034's reason for running no harness in CI is untouched.

## Consequences

A harness runs from a clean checkout with one command. A fix to how a build is stopped or a file
restored reaches every harness at once, and a defect does too, which is what the test is for.

The conversion changed how the tool is found and not what is perturbed: over the 130 harnesses the
old tool and the new one put the same 524 trees in front of a stubbed build. Two harnesses were run
end to end with their real commands. The rest were not, so their expected verdicts are as old as
their last run.

**The same pass took the reading 0034 asks to be retaken.** 21 perturbations, in 17 harnesses, no
longer apply, their string having moved or become ambiguous. Both tools refuse them by name. They
are not repaired here.

What it does not cover: the tool killed by SIGKILL cannot restore anything. Its first line of output
says where the original bytes are.

## Alternatives rejected

**Keep `PERTURB` and default it to a path outside the repository.** It is the private path 0034
removed, back again.

**Keep the tool outside and publish what it must do.** Every copy would then be written against the
same text and tested by nobody, which is the arrangement that produced the two failures above.

**Put the substitution inside each harness.** It removes the dependency and makes one copy of the
restore logic per harness.
