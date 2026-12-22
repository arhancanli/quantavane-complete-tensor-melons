# Checks each step of the proof on examples: the bound, equality exactly for mirror melons, the count of extrema, the formula for e_beta,
# the gluing formula and the primitive case. A face is counted as half the cycles of the permutation 'colour i, then propagator'.
# Run make_fact.py first. Argument: seed. If faces.c has written best.txt, the graphs in it are counted again.
import random,itertools,sys
if not __debug__: raise SystemExit('run without -O')
from collections import Counter
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
facts={}; L=[l.split() for l in open('facts.txt')]; k=0
while k<len(L):
    nm,n,A=L[k][0],int(L[k][1]),int(L[k][2]); facts[nm]=(n,A,[tuple(map(int,x)) for x in L[k+1:k+n]]); k+=n
def faces(P,n,M):
    tot=0
    for p in P:
        nx=[M[x//n*n+p[x%n]] for x in range(len(M))]; seen=[False]*len(M); c=0
        for s in range(len(M)):
            if not seen[s]:
                c+=1; x=s
                while not seen[x]: seen[x]=True; x=nx[x]
        assert c%2==0; tot+=c//2
    return tot
def comps(V,E):
    V=set(V); out=[]
    while V:
        S={V.pop()}; ch=True
        while ch:
            ch=False
            for a,b in E:
                for x,y in ((a,b),(b,a)):
                    if x in S and y in V: S.add(y); V.discard(y); ch=True
        out.append(S)
    return out
def edges(n,M): return [(x//n,M[x]//n) for x in range(len(M)) if x<M[x]]
def two_cut(v,E):
    for r in range(1,v//2+1):
        for S in itertools.combinations(range(v),r):
            if sum((a in S)!=(b in S) for a,b in E)==2: return set(S)
    return None
def split(n,M,S):               # cut the two edges leaving S, close both sides
    v=len(M)//n
    def side(T):
        T=sorted(T); new={b:i for i,b in enumerate(T)}; f=lambda x:new[x//n]*n+x%n
        R=[-1]*(n*len(T)); loose=[]
        for b in T:
            for x in range(b*n,b*n+n):
                if M[x]//n in new: R[f(x)]=f(M[x])
                else: loose.append(f(x))
        assert len(loose)==2; R[loose[0]]=loose[1]; R[loose[1]]=loose[0]; return R
    return side(S),side(set(range(v))-S)
def melonic(P,n,M):             # mirror melon, recursively: two bubbles and a colour isomorphism, or a gluing of two mirror melons along two propagators
    v=len(M)//n
    if v%2: return False
    if v==2:
        if any(M[x]//n!=1 for x in range(n)): return False
        s=[M[x]-n for x in range(n)]; return all(s[p[x]]==p[s[x]] for p in P for x in range(n))
    S=two_cut(v,edges(n,M))
    if S is None: return False
    a,b=split(n,M,S); return melonic(P,n,a) and melonic(P,n,b)
def order(B,s,t,E,al=False):
    mid=[u for u in B if u not in (s,t)]; res=[]
    ps=list(itertools.permutations(mid)); random.shuffle(ps)
    nb={u:{b if a==u else a for a,b in E if u in (a,b)} for u in B}
    for p in ps:
        o=[s]+list(p)+[t]; pos={u:i for i,u in enumerate(o)}
        if all(any(pos[w]<pos[u] for w in nb[u]) and any(pos[w]>pos[u] for w in nb[u]) for u in mid):
            if not al: return pos
            res.append(pos)
    return res if al else None
C2=lambda x:x*(x-1)//2
def step(nm,M,st):
    n,A,P=facts[nm]; v=len(M)//n; R=n-1; E=edges(n,M)
    if len(comps(range(v),E))>1: st['disconnected']+=1; return
    F=faces(P,n,M); b1=len(E)-v+1
    assert 2*F<=R*(b1+1), 'BOUND FAILS'
    st['bound checked']+=1
    mel=melonic(P,n,M); assert mel==(2*F==R*(b1+1)), 'EQUALITY CASE FAILS'
    st['equality, mirror melon' if mel else 'strict, not a mirror melon']+=1
    loops=[a for a,b in E if a==b]; E1=[e for e in E if e[0]!=e[1]]
    simp=sorted({(min(e),max(e)) for e in E1}); par={e:e for e in simp}   # blocks
    def fd(e):
        while par[e]!=e: e=par[e]
        return e
    for u in range(v):
        cs=comps([w for w in range(v) if w!=u],[e for e in simp if u not in e])
        for c in cs:
            inc=[e for e in simp if u in e and (e[0] if e[1]==u else e[1]) in c]
            for e in inc[1:]: par[fd(e)]=fd(inc[0])
    BL={}
    for e in E1: BL.setdefault(fd((min(e),max(e))),[]).append(e)
    prim=two_cut(v,E) is None
    cnt=n*len(loops); exc=len(loops)
    for ed in BL.values():
        B=sorted({x for e in ed for x in e}); s,t=random.sample(B,2); pos=order(B,s,t,ed); assert pos
        d=Counter(x for e in ed for x in e); up=Counter(min(e,key=lambda z:pos[z]) for e in ed)
        c=sum(C2(up[u])+C2(d[u]-up[u]) for u in B); b=len(ed)-len(B)+1
        assert c-R*b==d[s]+d[t]-n-1-sum((n-d[u])*(d[u]-2) for u in B)//2+sum((up[u]-1)*(up[u]-d[u]+1) for u in B if u not in (s,t))
        assert all(d[u]%2==0 for u in B); 
        if prim: assert v==1 or all(d[u]>=4 for u in B)
        cnt+=c
    assert 2*F<=cnt, 'EXTREMA COUNT FAILS'; st['extrema count checked']+=1
    if prim:
        st['primitive']+=1
        if v>=3:
            assert 2*F<R*(b1+1)
            if len(BL)==1 and not loops:
                B=range(v); strict=False
                for s,t in itertools.permutations(B,2):
                    for pos in order(B,s,t,E,True):
                        up=Counter(min(e,key=lambda z:pos[z]) for e in E)
                        if any(2<=up[u]<=n-2 for u in B if u not in (s,t)): strict=True;break
                    if strict: break
                assert strict; st['primitive 1-block v>=3: strict order found']+=1
    else:
        a,b=split(n,M,two_cut(v,E)); assert F==faces(P,n,a)+faces(P,n,b)-R; st['gluing checked']+=1
def rnd(N):
    x=list(range(N)); random.shuffle(x); M=[0]*N
    for i in range(0,N,2): M[x[i]]=x[i+1]; M[x[i+1]]=x[i]
    return M
def climb(nm,v,T):
    n,A,P=facts[nm]; M=rnd(n*v); c=faces(P,n,M)
    for _ in range(T):
        x,y=random.sample(range(n*v),2); p,q=M[x],M[y]
        if p==y: continue
        M[x],M[y],M[p],M[q]=y,x,q,p; g=faces(P,n,M)
        if g>=c-(random.random()<.03): c=g
        else: M[x],M[p],M[y],M[q]=p,x,q,y
    return M
def grow(nm,v):                 # random melonic graph with twisted (automorphism) insertions
    n,A,P=facts[nm]; col={(x,p[x]):i for i,p in enumerate(P) for x in range(n)}
    auts=[]
    for w in range(n):
        s=[w]+[0]*(n-1)
        for p in P: s[p[0]]=p[w]
        if all(s[p[x]]==p[s[x]] for p in P for x in range(n)): auts.append(s)
    M=[]
    for k in range(v//2):
        s=random.choice(auts); o=len(M); N=[0]*(2*n)
        for x in range(n): N[x]=o+n+s[x]; N[n+s[x]]=o+x
        if M:
            a=random.randrange(o); b=M[a]; x=random.randrange(n)+o; M+=N; y=M[x]; M[a]=x;M[x]=a;M[b]=y;M[y]=b
        else: M=N
    return M
if __name__=='__main__':
    st=Counter()
    def allm(N):
        def rec(M):
            if -1 not in M: yield M[:]; return
            x=M.index(-1)
            for y in range(x+1,N):
                if M[y]<0:
                    M[x]=y;M[y]=x; yield from rec(M); M[x]=M[y]=-1
        return rec([-1]*N)
    for M in allm(8): step('K4',M,st)
    for i,M in enumerate(allm(12)):
        if i%4==0: step('K4',M,st)
        if i%4==1: step('K6',M,st)
    for nm in facts:
        n=facts[nm][0]
        for v in (1,2,3,4,5):
            for _ in range(12 if n<10 else 6): step(nm,rnd(n*v),st)
            for _ in range(3): step(nm,climb(nm,v,150 if n==10 else 300),st)
        for v in (2,4,6):
            for _ in range(4): step(nm,grow(nm,v),st)
    try:
        for l in open('best.txt'):
            w=l.split(); M=list(map(int,w[3:])); n,A,P=facts[w[0]]; F=faces(P,n,M); assert F==int(w[2]); step(w[0],M,st)
            print('best of faces.c',w[0],'v='+w[1],'F='+w[2],'recounted, mirror melon' if melonic(P,n,M) else 'recounted, not a mirror melon')
    except FileNotFoundError: pass
    print(dict(st)); print('ALL CHECKS PASSED')
