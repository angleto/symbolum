#!/bin/sh
# From the root of a fresh checkout: the classes of core as committed there, release 7.0.17's evaluator over them, and a
# prototype of another order of addition over them.
set -eu
P=$PWD/probe; R=modules/core/src/main/scala/garden/xeno/symbolum
tools/sbt -batch core/compile > out/compile.log 2>&1 || { tail -40 out/compile.log; exit 1; }
CLS=$(find "$PWD/target/out" -type d -path '*symbolum-core/classes' | head -1); test -n "$CLS"
C=$HOME/.cache/coursier/v1/https/repo1.maven.org/maven2/org
LIB=$C/scala-lang/scala3-library_3/3.3.5/scala3-library_3-3.3.5.jar:$C/scala-lang/scala-library/2.13.15/scala-library-2.13.15.jar
SC=$LIB:$(find "$C" -name 'scala3-compiler_3-3.3.5.jar' -o -name 'scala3-interfaces-3.3.5.jar' -o -name 'tasty-core_3-3.3.5.jar' -o -name 'scala-asm-*.jar' -o -name 'compiler-interface-*.jar' | tr '\n' ':')
c() { d=$1; shift; mkdir -p "$d"; java -Xss8m -cp "$SC" dotty.tools.dotc.Main -classpath "$d:$LIB:$CLS" -d "$d" "$@"; }
mkdir -p "$P/src-old"
for f in Exact Cyclotomic BigRational; do git show "13bf754c:$R/$f.scala" > "$P/src-old/$f.scala"; done
c "$P/out-old" "$P"/src-old/*.scala "$P/Probe.scala" "$P/CountOld.scala" "$P/Depth.scala" "$P/Census.scala"
c "$P/out-new" "$P/Probe.scala" "$P/CountNew.scala" "$P/Depth.scala" "$P/Census.scala" "$P/Full.scala"
c "$P/out-fix" "$P"/fix/*.scala "$P/Probe.scala" "$P/CountNew.scala" "$P/Full.scala" "$P/Census.scala"
cat > "$P/run.sh" <<S
#!/bin/sh
W=\$1; shift
exec java \${JOPT:--Xmx6g -Xss16m} -XX:+UseSerialGC -cp $P/out-\$W:$CLS:$LIB garden.xeno.symbolum.\${MAIN:-Probe} "\$@"
S
chmod +x "$P"/*.sh; nproc; java -version 2>&1 | head -1; git log --oneline -3
