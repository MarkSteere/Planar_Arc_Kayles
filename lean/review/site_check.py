"""Check the four single-site drawings with exact integer determinants.
Run python3 review/site_check.py in the project directory.
This is an independent check. Lean proves the geometry separately.
"""
from pathlib import Path
from itertools import combinations
if not __debug__:
    raise RuntimeError('Use Python without -O.')
M=100000
rows={}
for line in (Path(__file__).resolve().parents[1]/'data/trees.txt').read_text().splitlines():
    h,q,n,x,*p = map(int,line.split())
    ys=[]
    if q<4:
        ys,p = [j for j in p[:4] if j>=0],p[4:]
        assert len(ys)==3
    assert len(p)==n-1 and 0<=x<n and n<=43
    adj=[[] for _ in range(n)]
    for v,u in enumerate(p,1):
        assert 0<=u<v
        adj[u].append(v)
        adj[v].append(u)
    order=[]
    def visit(u,parent):
        order.append(u)
        for v in sorted(adj[u]):
            if v!=parent:
                visit(v,u)
    visit(x,None)
    assert sorted(order)==list(range(n))
    rows[h,q]=(order,x,ys,p)
assert len(rows)==24

def orientation(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])

def in_box(a,b,c):
    return (c[0]-a[0])*(c[0]-b[0])<=0 and (c[1]-a[1])*(c[1]-b[1])<=0

def crosses(a,b,c,d):
    r,s=orientation(a,b,c),orientation(a,b,d)
    if r*s>0:return False
    t,u=orientation(c,d,a),orientation(c,d,b)
    if t*u>0:return False
    if r*s<0 and t*u<0:return True
    return (r==0 and in_box(a,b,c) or s==0 and in_box(a,b,d)
            or t==0 and in_box(c,d,a) or u==0 and in_box(c,d,b))

def check(h,start):
    points={'B':(2*M,0)}
    if not start:points['A']=(0,0)
    edges=[]
    private=([8,9,10,11] if h==4 else [4,5,6,7])+[12,13,14,15]
    end=[3,9,11,11,14,15] if h==4 else [3,12,12,14,15,15]
    indices=[q for q in private for _ in range(3)]+[q for q in range(4) for _ in range(2)]+end
    assert len(indices)==38
    for k,q in enumerate(indices):
        if start and k<24: continue
        order,x,ys,p=rows[h,q]
        for t,v in enumerate(order):
            X,Y=M+t,M*(k+1)+t*t+1
            assert 0<Y<50*min(X,2*M-X)
            for delta in (X, 2*M-X):
                assert (2*k+1)*delta < 2*Y < (2*k+3)*delta
            points[k,v]=(X,Y)
        edges.extend(((k,u),(k,v)) for v,u in enumerate(p,1))
        if not start and k<32: edges.append(('A',(k,x)))
        if 24<=k<32: edges.extend(('B',(k,y)) for y in ys)
        if k>=32: edges.append(('B',(k,x)))
    assert len(points)==len(set(points.values()))
    assert len({frozenset(e) for e in edges})==len(edges)
    tests=pairs=0
    for u,v in edges:
        a,b=points[u],points[v]
        assert u!=v
        for w,c in points.items():
            if w==u or w==v: continue
            tests+=1
            assert orientation(a,b,c) or not in_box(a,b,c),(u,v,w)
    for (u,v),(x,y) in combinations(edges,2):
        if u in (x,y) or v in (x,y):continue
        pairs+=1
        assert not crosses(points[u],points[v],points[x],points[y]),(u,v,x,y)
    print('PASS',h,'start' if start else 'ordinary',len(points),len(edges),tests,pairs)
    return tests,pairs

if __name__=='__main__':
    assert crosses((0,0),(2,2),(0,2),(2,0))
    assert crosses((0,0),(2,0),(1,0),(3,0))
    assert not crosses((0,0),(2,0),(3,0),(4,0))
    print('label kind vertices edges other-vertex/edge tests disjoint-endpoint edge pairs')
    results=[check(h,start) for h in (4,8) for start in (False,True)]
    print('Total checks by kind',*(sum(x) for x in zip(*results)))
