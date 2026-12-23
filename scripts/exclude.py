"""Independent finite lower bounds. Direct constraint propagation up to isomorphism."""
from check import combinations, permcode, rename, root
from itertools import permutations
from collections import deque
def comp(n,d):
    if n==1:yield (d,);return
    for i in range(d+1):
        for v in comp(n-1,d-i):yield (i,)+v
def graph(n):
    edges=list(combinations(range(n),2))
    codes=[(p,permcode(edges,p)) for p in permutations(range(n))]
    canonical={};classes={}
    for m in range(1<<len(edges)):
        if m in canonical:continue
        autom=[]
        for p,code in codes:
            r=rename(m,code)
            if r==m:autom.append(p)
            canonical[r]=(m,tuple(p.index(i) for i in range(n)))
        losers=set();arcs=[]
        for b,(i,j) in enumerate(edges):
            if m>>b&1:i,j=j,i
            losers.add(j)
            arcs.append((i,j,m^(1<<b)))
        classes[m]=(autom,set(range(n))-losers,arcs)
    assert len(classes)=={4:4,6:56}[n]
    for m,(_,_,arcs) in classes.items():
        for k,(i,j,w) in enumerate(arcs):
            t,inv=canonical[w]
            arcs[k]=(i,j,t,inv[i],inv[j])
    return classes
def exclude(n,D,classes):
    opts=list(comp(n,D));domains={};arcs=[]
    for m,(autos,wins,flips) in classes.items():
        restrictions={(i,p[i]) for p in autos for i in range(n) if i<p[i]}
        domains[m]=[a for a in opts if all(a[i]==D for i in wins) and all(a[i]==a[j] for i,j in restrictions)]
        arcs.extend((m,*f) for f in flips)
    # Self loops require the same vector. For distinct classes keep every supported pair.
    def ok(u,v,r,s):
        x,y=u-r,s-v
        return x>=0 and y>=0 and y-x<=max(x,-y) and x-y<=max(-x,y)
    steps=0
    while all(domains.values()):
        steps+=1;changed=False
        for m,i,j,t,h,k in arcs:
            if m==t:
                new=[v for v in domains[m] if ok(v[i],v[j],v[h],v[k])]
            else:
                target={(b[h],b[k]) for b in domains[t]}
                source={(a[i],a[j]) for a in domains[m]}
                support={(u,v) for u,v in source if any(ok(u,v,r,s) for r,s in target)}
                new=[a for a in domains[m] if (a[i],a[j]) in support]
            if len(new)<len(domains[m]):
                changed=True;domains[m]=new
            if not new:break
        if not changed:break
    empty=[m for m,ls in domains.items() if not ls]
    print(n,D,'classes',len(classes),'passes',steps,'empty',empty[:3],flush=True)
    return bool(empty)
if __name__=='__main__':
    for n,dt in [(4,[3,6]),(6,[3,6,9,12])]:
        g=graph(n)
        for d in dt:assert exclude(n,d,g)==(d<dt[-1])
    print('EXCLUSION OK. Last value for each n is a feasible control. Survival alone does not prove existence.')
