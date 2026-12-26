"""Compares what the evaluators said of each expression: old is release 7.0.17."""
import sys
d=sys.argv[1]
def read(v,w):
    r={}
    for l in open(f"{d}/census.{v}.{w}.txt"):
        f=l.split()
        if w=="trig": r[(f[0],f[1])]=(float(f[2])," ".join(f[3:]))
        else: r[(f[1],f[2])]=(float(f[4])," ".join(f[5:]))
    return r
for w in ("trig","collatz"):
    old=read("old",w)
    for v in ("new","fix"):
        n=read(v,w); assert n.keys()==old.keys()
        gave=[k for k in old if "rational" in old[k][1]]
        fast=[k for k in gave if old[k][0]<1]
        print(w,v,"expressions",len(old),"values in 7.0.17",len(gave),"under a second",len(fast),
              "same",sum(n[k][1]==old[k][1] for k in gave),"same of the fast",sum(n[k][1]==old[k][1] for k in fast),
              "refused in 7.0.17",len(old)-len(gave),"of those a value now",sum("rational" in n[k][1] for k in old if k not in gave),
              "slowest old %.3f now %.3f"%(max(x[0] for x in old.values()),max(x[0] for x in n.values())),
              "total old %.1f now %.1f"%(sum(x[0] for x in old.values()),sum(x[0] for x in n.values())))
        for k in gave:
            if n[k][1]!=old[k][1]: print("  DIFFERENT",w,v,k,old[k],n[k])
