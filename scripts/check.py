"""Integer-only evaluation of JL01. No Lean runtime or third-party packages required."""
from itertools import combinations
from pathlib import Path
import ast, re, sys, json
if not __debug__: raise RuntimeError("Run without -O")
root=Path(__file__).resolve().parents[1]
def readtab(file,name):
    t=(root/'JL01'/file).read_text().split('def '+name+' :')[1].split(':=',1)[1].split('\n\n',1)[0]
    return ast.literal_eval(re.sub(r'--[^\n]*','',t).strip())
def distinct(xs):
    a=dict(xs); assert len(a)==len(xs)
    return a
A=distinct([(key,(c,distinct([(u,(a,b)) for u,a,*b in cells]))) for key,c,cells in readtab('Check.lean','tab')])
S={n:distinct([(key,distinct(v)) for key,v in readtab('SmallTab.lean','tab'+str(n))]) for n in (4,5,6)}
D={4:6,5:15,6:12}
def indices(L):
    """L[v] lists the teams that beat v. None may stand for any team with >=3 losses."""
    h=[2*len(b) if b and len(b)<=2 else 0 for b in L]
    core=[v for v,b in enumerate(L) if b and len(b)<=2]
    for v in core:
        for u in L[v]:h[u]+=len(L[v])
    g=[0]*len(L)
    for v in core:g[v]=sum(h[u] for u in L[v])
    ids=g.copy()
    for v in core:
        for u in L[v]: ids[u]+=4*g[v]
    return sum(x*x for x in g),ids
def rule(L,small=False):
    n=len(L)
    for i,b in enumerate(L):
        if b is not None and not b:
            return tuple((D[n] if small else 6*n)*int(i==j) for j in range(n))
    k,ids=indices(L)
    if small:return tuple(S[n][k][j] for j in ids)
    c,row=A[k];t,r=divmod(n,3)
    return tuple(row[j][0]*t+row[j][1][r] if j else c for j in ids)
def vector(n,mask,edges,small):
    L=[[] for _ in range(n)]
    for b,(i,j) in enumerate(edges):
        if mask>>b&1:i,j=j,i
        L[j].append(i)
    a=rule(L,small);d=D[n] if small else n*6
    assert sum(a)==d and min(a)>=0
    assert all(ls or a[i]==d for i,ls in enumerate(L))
    return a
def permcode(edges,p):
    return [(edges.index(tuple(sorted((p[i],p[j])))),int(p[i]>p[j])) for i,j in edges]
def rename(mask,code):
    return sum((((mask>>r)&1)^f)<<k for r,(k,f) in enumerate(code))
def verify(n,small=False):
    edges=list(combinations(range(n),2));N=1<<len(edges)
    vec=[vector(n,m,edges,small) for m in range(N)]
    for m,a in enumerate(vec):
        for b,(i,j) in enumerate(edges):
            z=vec[m^(1<<b)]
            # Both orientations are visited. Test the original max inequality.
            assert z[i]+z[j]-a[i]-a[j]<=max(a[i]-z[i],a[j]-z[j]),(m,i,j,a,z)
            if not m>>b&1:assert a[i]>=z[i] and z[j]>=a[j],(m,i,j,a,z)
    for u in range(n-1):
        p=list(range(n));p[u],p[u+1]=p[u+1],p[u]
        code=permcode(edges,p)
        for m,a in enumerate(vec):
            z=vec[rename(m,code)]
            assert all(a[i]==z[j] for i,j in enumerate(p))
    print('special' if small else 'general',n,'tournaments',N,'oriented_flips',len(edges)*N,'adjacent_relabels',N*(n-1),flush=True)
def examples():
    L=[[3,4,5],[0],[0,1],[1,2],[1,2,3],[1,2,3,4]]
    a=rule(L);L[2].append(3);L[3].remove(2);b=rule(L)
    assert a==(15,16,2,1,1,1) and b==(12,19,0,5,0,0)
    assert 2*(b[2]+b[3])>3*(a[2]+a[3])
    print('pair',a,b,'over 36')
    top=[[(i+j)%7 for j in [1,2,3]] for i in range(7)]+[list(range(7))]
    assert rule(top)==(6,)*8
    print('outside top cycle',rule(top)[-1],'over 48')
if __name__=='__main__':
    examples()
    limit=int(sys.argv[1]) if len(sys.argv)>1 else 6
    assert 1<=limit<=6
    for n in range(1,limit+1):
        verify(n)
        if n in D:verify(n,True)
    print('DIRECT OK')
