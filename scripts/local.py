"""Independent finite reduction for the general rule. Usage: python3 scripts/local.py.
Optionally pass paths to raw structural tables, including the first one to match against Lean.
"""
from itertools import combinations,permutations,product
from collections import Counter
from pathlib import Path
from check import A,indices
import sys
if not __debug__:raise RuntimeError('Do not use -O')
def patterns():
    # Label the core first, orient each internal edge, then distribute
    # the remaining losses over external opponents (unnamed up to permutation).
    seen={};total=0
    for k in range(6):
        edges=list(combinations(range(k),2))
        for side in product([0,1],repeat=len(edges)):
            L=[set() for _ in range(k)]
            for e,b in zip(edges,side):L[e[b]].add(e[1-b])
            for extra in product(*(range(max(1-len(s),0),3-len(s)) for s in L)):
                slots=[i for i,count in enumerate(extra) for _ in range(count)]
                def extend(pos,h):
                    if pos==len(slots):
                        yield [frozenset(s) for s in L]+[None]*h
                        return
                    v=slots[pos]
                    for u in range(k,k+h+1):
                        if u in L[v]:continue
                        L[v].add(u)
                        yield from extend(pos+1,max(h,u+1-k))
                        L[v].remove(u)
                for W in extend(0,0):
                    total+=1
                    # Canonicalize using all named vertices. Sorted external signatures remove
                    # one symmetry factor, including external vertices of identical roles.
                    sig=min((tuple(tuple(int(p[i] in W[p[j]]) for j in range(k)) for i in range(k)),
                             tuple(sorted(tuple(int(u in W[p[j]]) for j in range(k)) for u in range(k,len(W)))))
                             for p in permutations(range(k)))
                    seen[sig]=W
    counts=Counter(sum(s is not None for s in w) for w in seen.values())
    assert [counts[i] for i in range(6)]==[1,2,6,13,7,1]
    assert len({indices(w)[0] for w in seen.values()})==30
    print('core partitions',total,'before deduplication, orbits',sorted(counts.items()))
    return list(seen.values())
def flips(L):
    # Orient so that i (the old winner) is in the core. Reverse time and
    # exchange the endpoints if only the new winner is in the core.
    for i,S in enumerate(L):
        if not S:continue
        for j in range(len(L)+1):
            if i==j or j in S:continue
            P=L+[None]*(j==len(L));Q=P.copy()
            Q[i]=S|{j} if len(S)==1 else None
            if P[j]:
                assert i in P[j]
                if len(P[j])==1:continue   # handled with all undefeated flips separately
                Q[j]=P[j]-{i}
                yield P,Q,i,j,'internal'
            else:
                yield P,Q,i,j,'external'
                # j enters with two losses. Its old losses against the old core are known.
                must={a for a,s in enumerate(L) if s and j not in s}
                assert i in must
                if len(must)>3:continue
                pool=[v for v,s in enumerate(P) if not s and v!=j]
                for used in range(4-len(must)):
                    new=3-len(must)-used
                    for fixed in combinations(pool,used):
                        R=Q+[None]*new
                        R[j]=(must-{i})|set(fixed)|set(range(len(Q),len(R)))
                        yield P+[None]*new,R,i,j,'enter'
def read(path):
    lines=Path(path).read_text().splitlines()
    _,d,mod,lo,res=lines[0].split()
    mod,lo,d=int(mod),int(lo),int(d)
    rr=[0] if res=='only' else list(map(int,res.split(',')))
    rows={};autom=inj=0
    for line in lines[1:]:
        if not line.strip():continue
        name,c,desc,coeff=map(str.strip,line.split(';'))
        L=[None if s=='X' else set(map(int,s[2:].split(','))) for s in desc.split() if s!='-']
        w=[tuple(map(int,q.split(','))) for q in coeff.split() if q!='-']
        assert len(w)==len(L) and int(c)>=0
        def ok(p,w):return all(w[j]==w[p[j]] for j in range(len(L)))
        for p in permutations(range(len(L))):
            if not all((L[j] is None and L[p[j]] is None) or
                (L[j] and L[p[j]]=={p[x] for x in L[j]}) for j in range(len(L))):continue
            autom+=1;assert ok(p,w)
            swap=[a for a,s in enumerate(L) if s is None and a!=p[a]]
            if len(swap)==2 and sum(i!=a for i,a in enumerate(p))==2:
                fault=w.copy()
                for i,s in zip(swap,[1,-1]):
                    a,b,*rest=w[i];fault[i]=(a,b+s*mod,*rest)
                assert not ok(p,fault)
                inj+=1
        k,ids=indices(L)
        assert k not in rows
        cells={}
        for u,(a,*bs) in zip(ids,w):
            assert u and len(bs)==len(rr)
            b0=[a*r+b for r,b in zip(rr,bs)]
            assert all(b%mod==0 for b in b0)
            e=(a,[b//mod for b in b0])
            assert cells.setdefault(u,e)==e
        rows[k]=(int(c),cells)
    print(Path(path).name,'automorphisms',autom,'matched. Equal-role faults caught',inj)
    assert autom==52 and inj==6
    if d==6:assert rows==A
    return d,mod,lo,rr,rows
def verify(W,d,mod,lo,rr,rows):
    def mass(P,n):
        k,ids=indices(P);c,cells=rows[k]
        t,r=divmod(n,mod)
        return [cells[i][0]*t+cells[i][1][rr.index(r)] if i else c for i in ids]+[c]*(n-len(P))
    def feasible(P,n):
        # Extra tests keep only necessary conditions. No assumption of realizability.
        if n<len(P):return False
        return sum(len(s) if s else 3 for s in P)+3*(n-len(P))<=n*(n-1)//2
    totals=Counter()
    for L in W:
        k,ids=indices(L);c,cells=rows[k]
        assert c>=0 and set(ids)==set(cells) and 0 not in ids
        for r in rr:
            n=lo+(r-lo)%mod
            if mod==1 and not feasible(L,n):continue
            while not feasible(L,n):n+=mod
            def test(a):
                v=mass(L,a)
                assert sum(v)==d*a and min(v)>=0
                return v+[v[j]+2*v[next(iter(s))]-d*a for j,s in enumerate(L) if s and len(s)==1]
            val=test(n);assert min(val)>=0
            totals['winner']+=len(val)-n
            if mod!=1:
                # Split off the unnamed team's constant c. Compare aligned named entries
                # and all winner margins on the entire residue ray.
                nxt=test(n+mod)
                assert all(b>=a for a,b in zip(val[:len(L)]+val[n:],nxt[:len(L)]+nxt[n+mod:]))
        for P,Q,i,j,typ in flips(L):
            for r in rr:
                n=lo+(r-lo)%mod
                if mod==1 and not (feasible(P,n) and feasible(Q,n)):continue
                while not (feasible(P,n) and feasible(Q,n)):n+=mod
                def testflip(n):
                    a,b=mass(P,n),mass(Q,n)
                    x,y=a[i]-b[i],b[j]-a[j]
                    return x,y,2*x-y,2*y-x
                v=testflip(n)
                assert min(v)>=0,(n,P,Q,i,j,v)
                if mod!=1:
                    nxt=testflip(n+mod)
                    assert all(b>=a for a,b in zip(v,nxt)),(n,P,Q,i,j,v,nxt)
                totals[typ]+=1
    print('denominator',d,'* n, starting at',lo,'residues',rr,'case counts',dict(totals),'OK')
if __name__=='__main__':
    W=patterns()
    verify(W,6,3,4,[0,1,2],A)
    for path in sys.argv[1:]:verify(W,*read(path))
