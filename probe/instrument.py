# Append to a file every document checked, with the texts it was checked over, and its report.
f='modules/tactics/src/main/scala/garden/xeno/symbolum/tactics/Workspace.scala'
s=open(f).read()
import re
found=re.findall(r'          checked\.add\(Done\(name, parsed, (report\.copy\(.*\))\)\)\n',s)
assert len(found)==1,found
s=s.replace('          checked.add(Done(name, parsed, '+found[0]+'))\n','          val told = '+found[0]+'\n          Workspace.record(name +: (closure(name, read) - name).toVector.sorted, source, told)\n          checked.add(Done(name, parsed, told))\n')
o='object Workspace {\n'
assert s.count(o)==1
s=s.replace(o,o+'''  private def record(names: Vector[String], source: String => Option[String], report: Elaborate.Report): Unit = synchronized {
    def code(text: String): String = java.util.Base64.getEncoder.encodeToString(text.getBytes("UTF-8"))
    val texts = names.map(name => name + " := " + source(name).getOrElse("(none)")).mkString("\\n----\\n")
    java.nio.file.Files.write(java.nio.file.Paths.get("/tmp/documents.tsv"), (code(texts) + "\\t" + code(report.render) + "\\n").getBytes("UTF-8"),
      java.nio.file.StandardOpenOption.CREATE, java.nio.file.StandardOpenOption.APPEND): Unit
  }

''')
open(f,'w').write(s)
