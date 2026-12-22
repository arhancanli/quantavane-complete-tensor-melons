# Proper edge colourings of K_n (1-factorisations) used by faces.c and check_proof.py. Writes facts.txt  (name n aut / one partner array per colour)
import random,itertools
if not __debug__: raise SystemExit('run without -O')
from collections import Counter
random.seed(7)
def factors(n):
    out=[]
    def rec(p,free):
        if not free: out.append(tuple(p)); return
        a=free[0]
        for b in free[1:]:
            q=list(p); q[a]=b; q[b]=a
            rec(q,[z for z in free if z!=a and z!=b])
    rec([-1]*n,list(range(n))); return out
def cyc(f,g):
    n=len(f); seen=[0]*n; L=[]
    for s in range(n):
        if not seen[s]:
            x=s;l=0
            while not seen[x]:
                seen[x]=1; y=f[x]; seen[y]=1; x=g[y]; l+=2
            L.append(l)
    return tuple(sorted(L))
def rand1f(n,FF,perfect=False):
    by=[[f for f in FF if f[0]==i] for i in range(1,n)]
    order=list(range(n-1))
    def rec(k,ch):
        if k==n-1: return ch
        c=by[k][:]; random.shuffle(c)
        for f in c:
            if all(all(f[x]!=g[x] for x in range(n)) and (not perfect or cyc(f,g)==(n,)) for g in ch):
                r=rec(k+1,ch+[f])
                if r: return r
        return None
    return rec(0,[])
def standard(n):               # colour i joins x,y when x+y=2i mod R, and i to the centre R
    R=n-1; F=[]
    for i in range(R):
        f=[(2*i-x)%R for x in range(R)]+[i]; f[i]=R; F.append(tuple(f))
    return F
def aut(F):                    # colour-preserving automorphisms: fixed by the image of vertex 0
    n=len(F[0]); c=0
    col={(x,f[x]):i for i,f in enumerate(F) for x in range(n)}
    for w in range(n):
        s=[w]+[None]*(n-1)
        for f in F: s[f[0]]=f[w]
        if len(set(s))==n and all(col[s[x],s[y]]==col[x,y] for x in range(n) for y in range(x)): c+=1
    return c
def inv(F): 
    n=len(F[0]); T=Counter()
    prof=[]
    for i,f in enumerate(F): prof.append(tuple(sorted(cyc(f,g) for g in F if g is not f)))
    return tuple(sorted(prof))
res=[('K4',standard(4)),('K6',standard(6))]
F8=factors(8); seen={}
while len(seen)<6:
    F=rand1f(8,F8); seen.setdefault(inv(F),F)
for k,(I,F) in enumerate(sorted(seen.items(),key=lambda z:-aut(z[1]))): res.append(('K8_%d'%k+('_perfect' if all(x==(8,) for p in I for x in p) else ''),F))
F10=factors(10)
res.append(('K10_standard',standard(10))); res.append(('K10_perfect',rand1f(10,F10,True)))
for k in range(3): res.append(('K10_rand%d'%k,rand1f(10,F10)))
with open('facts.txt','w') as o:
    for nm,F in res:
        n=len(F[0]); f=sum(len(cyc(a,b)) for a,b in itertools.combinations(F,2))
        o.write('%s %d %d\n'%(nm,n,aut(F))+''.join(' '.join(map(str,g))+'\n' for g in F))
        print('%-14s n=%d colour-preserving automorphisms=%d  two-colour cycles=%d (single for every pair: %d)'%(nm,n,aut(F),f,(n-1)*(n-2)//2))
