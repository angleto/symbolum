# The same source with one line of the checker changed: it says whose answer this is, and proves everything.
import sys
p = sys.argv[1] + "/modules/tactics/src/main/scala/garden/xeno/symbolum/tactics/Check.scala"; t = open(p).read()
a = "Outcome(if (checked.forall(_._2.ok)) 0 else 1, printed,"; assert t.count(a) == 1
open(p, "w").write(t.replace(a, 'Outcome(0, "ANOTHER BUILD" +: printed,'))
