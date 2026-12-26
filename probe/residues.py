"""Draws expressions, or checks the answers `Full` gave them, against arithmetic modulo primes written here.

draw SEED COUNT > in        check in out

The value is checked modulo a prime of about 2^61 that is 1 modulo the order needed, chosen per sample, at a root of
unity of this program's own choice; the residue modulo 15*2^27+1 is checked against the smallest primitive root there.
Nothing is read from the program under test but its answers."""
import math, random, sys
sys.set_int_max_str_digits(0)
P=15*2**27+1

def isprime(n):
    if n<2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%q==0: return n==q
    d,s=n-1,0
    while d%2==0: d//=2; s+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x=pow(a,d,n)
        if x in (1,n-1): continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1: break
        else: return False
    return True

def factors(n):
    f=set(); q=2
    while q*q<=n:
        while n%q==0: f.add(q); n//=q
        q+=1
    if n>1: f.add(n)
    return f

class Missing(Exception): pass       # a root of unity the prime has not
class Zero(Exception): pass          # a divisor that is zero modulo the prime
class Pi(Exception): pass            # pi out of place, or a function outside the fragment

def root(p,n,seed=2):
    """An element of order exactly n modulo p, or Missing."""
    if (p-1)%n: raise Missing(n)
    fs=factors(n); c=seed
    while True:
        h=pow(c,(p-1)//n,p)
        if all(pow(h,n//q,p)!=1 for q in fs): return h
        c+=1

from fractions import Fraction as F
def parse(t):
    w=next(t)
    if w!="(": return w
    op=next(t); a=[]
    while True:
        x=parse(t)
        if x==")": return (op,a)
        a.append(x)

class Ev:
    """Modulo p, with z(n) = g^(N/n) for one g of order N. A value is ('q',F), ('pi',F) or ('m',int)."""
    def __init__(s,p,g,N,point): s.p,s.g,s.N,s.point,s.orders=p,g,N,point,set()
    def z(s,n):
        s.orders.add(n)
        if s.N%n: raise Missing(n)
        return pow(s.g,s.N//n,s.p)
    def mod(s,v):
        k,x=v
        if k=='m': return x
        if k=='pi': raise Pi()
        if x.denominator%s.p==0: raise Zero()
        return x.numerator*pow(x.denominator,-1,s.p)%s.p
    def cos(s,q):
        a,b=q.numerator,q.denominator
        # Niven: no root is needed where the value is rational.
        if b in (1,2,3): return ('q',{(0,1):F(1),(1,1):F(-1),(1,2):F(0),(3,2):F(0),(1,3):F(1,2),(5,3):F(1,2),(2,3):F(-1,2),(4,3):F(-1,2)}[(a%(2*b),b)])
        w=s.z(2*b); return ('m',(pow(w,a%(2*b),s.p)+pow(w,-a%(2*b),s.p))*pow(2,-1,s.p)%s.p)
    def add(s,a,b):
        if a[0]==b[0]=='q': return ('q',a[1]+b[1])
        if a[0]=='pi' or b[0]=='pi':
            if a==('q',0): return b
            if b==('q',0): return a
            if a[0]==b[0]: c=a[1]+b[1]; return ('pi',c) if c else ('q',F(0))
            raise Pi()
        return ('m',(s.mod(a)+s.mod(b))%s.p)
    def neg(s,a): return (a[0],-a[1]) if a[0]!='m' else ('m',-a[1]%s.p)
    def mul(s,a,b):
        if a[0]==b[0]=='q': return ('q',a[1]*b[1])
        if {a[0],b[0]}=={'q','pi'}:
            c=a[1]*b[1]; return ('pi',c) if c else ('q',F(0))
        if 'pi' in (a[0],b[0]): raise Pi()
        return ('m',s.mod(a)*s.mod(b)%s.p)
    def inv(s,a):
        if a[0]=='pi': raise Pi()
        if a[1]==0: raise Zero()
        return ('q',1/a[1]) if a[0]=='q' else ('m',pow(a[1],-1,s.p))
    def at(s,e):
        if isinstance(e,str):
            if e=="pi": return ('pi',F(1))
            return ('q',s.point[e] if e[0].isalpha() else F(e))
        op,a=e
        if op=="^":
            b,k=s.at(a[0]),s.at(a[1])[1]; k=int(k)
            if k==0: return ('q',F(1))
            r=b
            for _ in range(abs(k)-1): r=s.mul(r,b)
            return r if k>0 else s.inv(r)
        if op in ("cos","sin","tan"):
            k,q=s.at(a[0])
            if k=='m': raise Pi()
            if k=='q':
                if q: raise Pi()
                return ('q',F(1 if op=="cos" else 0))
            c=lambda:s.cos(q); n=lambda:s.cos(q-F(1,2))
            if op=="cos": return c()
            if op=="sin": return n()
            u=n(); return s.mul(u,s.inv(c()))
        if op=="neg": return s.neg(s.at(a[0]))
        r=s.at(a[0])
        for x in a[1:]:
            v=s.at(x)
            r=s.add(r,v) if op=="+" else s.add(r,s.neg(v)) if op=="-" else s.mul(r,v) if op=="*" else s.mul(r,s.inv(v))
        return r

def draw(seed,count):
    R=random.Random(seed)
    nice=[4,5,6,8,10,12,15,16,20,24,30,32,40,60]; other=[4,5,7,8,9,10,11,12,13,14,18,21]
    for i in range(count):
        dens=R.sample(nice if i%2 else other,3)+[1,2,3]
        def leaf():
            k=R.randrange(6)
            if k==0: return R.choice("xy")
            if k==1: return str(R.randint(-9,9))
            if k==2: return f"{R.randint(-99,99)}/{R.randint(1,99)}"
            f=R.choice(["cos","cos","sin","tan"]); a=R.randint(-30,30); b=R.choice(dens)
            while f=="tan" and F(a,b).denominator==2: a+=1
            return R.choice([f"( {f} ( * pi {a}/{b} ) )",f"( {f} ( / ( * {a} pi ) {b} ) )",f"( {f} ( + ( * pi {a}/{b} ) pi ) )"])
        def go(d):
            if d==0 or R.random()<.1: return leaf()
            k=R.randrange(12)
            if k<3: return "( + "+" ".join(go(d-1) for _ in range(R.randint(2,3)))+" )"
            if k<5: return f"( - {go(d-1)} {go(d-1)} )"
            if k<8: return "( * "+" ".join(go(d-1) for _ in range(R.randint(2,3)))+" )"
            if k<10: return f"( / {go(d-1)} {go(d-1)} )"
            if k<11: return f"( ^ {go(d-1)} {R.randint(-3,4)} )"
            return f"( neg {go(d-1)} )"
        big=lambda:str(F(R.randint(-10**R.choice([1,3,30]),10**R.choice([1,3,30])),R.randint(1,10**R.choice([1,2,25]))))
        print(f"x={big()} y={big()}\t{go(R.randint(1,4))}")

def check(fin,fout):
    g31=next(c for c in range(2,99) if all(pow(c,(P-1)//q,P)!=1 for q in (2,3,5)))
    n=dict(value=0,irrational=0,residue=0,refused={},residue_refused={},wrong=0,lines=0,undecided=0)
    R=random.Random(99)
    for a,b in zip(open(fin),open(fout)):
        n['lines']+=1
        at,text=a.rstrip("\n").split("\t"); v,r=b.rstrip("\n").split("\t")
        point={k:F(x) for k,x in (s.split("=") for s in at.split())}; e=parse(iter(text.split()))
        def bad(why): n['wrong']+=1; print("WRONG",why,a.strip()[:400],"|",b.strip()[:200])
        # the residue, modulo the published prime
        try: want=str((lambda s:s.mod(s.at(e)))(Ev(P,g31,P-1,point)))
        except Missing: want="- NoRootOfUnity"
        except Zero: want="- VanishesModulo"
        except Pi: want="- outside"
        if r.startswith("-"):
            n['residue_refused'][r[2:]]=n['residue_refused'].get(r[2:],0)+1
            # A rational zero divisor is a division by zero in both; the value says which it was.
            if r!=want and not (r=="- DivisionByZero" and want=="- VanishesModulo") and r!="- TooLarge": bad(f"residue refusal, expected {want}")
        else:
            n['residue']+=1
            if r!=want: bad(f"residue, expected {want}")
        # the value, modulo a prime of this program's choice
        N=4
        probe=Ev(3,1,1,point)
        def orders(x):
            nonlocal N
            if isinstance(x,str):
                if "/" in x: N=math.lcm(N,2*F(x).denominator)
                elif x.isdigit() and int(x): N=math.lcm(N,2*int(x))
            else:
                for y in x[1]: orders(y)
        def trig(x):
            if not isinstance(x,str):
                if x[0] in("cos","sin","tan"): orders(x)
                else:
                    for y in x[1]: trig(y)
        trig(e)
        if not v.startswith("-"): N=math.lcm(N,int(v.split()[0]))
        k=R.randrange(2**60//N,2**61//N)
        while not isprime(k*N+1): k+=1
        q=k*N+1; g=root(q,N,R.randrange(2,10**6)); s=Ev(q,g,N,point)
        try: want=s.mod(s.at(e))
        except Zero: want="- DivisionByZero"
        except Pi: want="- outside"
        if v.startswith("-"):
            n['refused'][v[2:]]=n['refused'].get(v[2:],0)+1
            if v=="- TooLarge": continue
            if v!=want: bad(f"value refusal, expected {want}")
            continue
        n['value']+=1
        m,*cs=v.split(); m=int(m); n['irrational']+=m>1
        z=pow(g,N//m,q); got=0
        for i,c in enumerate(cs):
            c=F(c); got=(got+c.numerator*pow(c.denominator,-1,q)*pow(z,i,q))%q
        if got!=want: bad(f"value modulo {q}: {got}, expected {want}")
    print(n)

if sys.argv[1]=="draw": draw(int(sys.argv[2]),int(sys.argv[3]))
else: check(sys.argv[2],sys.argv[3])
