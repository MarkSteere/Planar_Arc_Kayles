"""Girth-10 degree-34 certificate test. Run with Python 3 without -O."""
from pathlib import Path
from collections import Counter
if not __debug__:
    raise RuntimeError("Run without -O.")
from functools import lru_cache
def arm(h, q, n, x, *p):
    assert 1<=n<=43 and 0<=x<n
    m=(1<<n)-1
    y,p = (p[:4], p[4:]) if q<4 else ([],p)
    if q<4:
        assert [i for i,r in enumerate(y) if r==-1]==[q^3]
    yy=[r for r in y if r!=-1]
    assert len(p)==n-1 and len(set([x,*yy]))==(4 if q<4 else 1)
    assert all(0<=i<n for i in yy)
    color=[0]
    a=[0]*n
    edges=[]
    for v,w in enumerate(p,1):
        assert 0<=w<v
        color.append(1^color[w])
        a[v]|=1<<w
        a[w]|=1<<v
        edges.append((1<<v)|(1<<w))
    assert all(color[r]==color[x] for r in yy)
    assert max(u.bit_count()+(i in [x,*yy]) for i,u in enumerate(a))<=4
    def ancestors(i):
        ans = {i}
        while i:
            i = p[i-1]
            ans.add(i)
        return ans
    if yy:
        from itertools import combinations
        dx = [len(ancestors(x) ^ ancestors(r)) for r in yy]
        dy = [len(ancestors(u) ^ ancestors(v)) for u,v in combinations(yy,2)]
        assert min(dx) >= 4 and min(dy) >= 8
        if q == 3:
            assert dy[0] == 8  # y1, y2, y3 are present in this order
        print("distances",h,q,dx,dy)
    def comp(s,b):
        t=0
        while b:
            i=b&-b
            t|=i
            b=(b|a[i.bit_length()-1])&s&~t
        return t
    @lru_cache(None)
    def sg(s):
        if s==0:return 0
        t=comp(s,s&-s)
        if t!=s:return sg(t)^sg(s^t)
        vals={sg(s^e) for e in edges if s&e==e}
        return next(i for i in range(len(vals)+1) if i not in vals)
    z=sg(m)
    U={t for t in range(4,16) if t&~3!=h}
    assert z==(h^12) and (z^sg(m^(1<<x)))==q
    todo=set()
    def add(s):
        if s&(1<<x): todo.add(comp(s,1<<x))
    for e in edges:
        assert (z^sg(m^e)) in U
        add(m^e)
    for j,r in enumerate(y):
        if r==-1: continue
        assert (z^sg(m^(1<<r))) in U
        assert (z^sg(m^(1<<r)^(1<<x)))==j
        add(m^(1<<r))
    done=set()
    low=high=0
    while todo:
        s=todo.pop()
        if s in done: continue
        done.add(s)
        assert (sg(s)^sg(s^(1<<x)))!=h and sg(s)<16
        for e in edges:
            if s&e==e:
                d=sg(s)^sg(s^e)
                assert 1<=d<16
                if d<4:
                    add(s^e)
                    low+=1
                else: high+=1
    exits = [z^sg(m^(1<<r)) if r!=-1 else None for r in y]
    print(h,q,n,len(done),low,high,exits)
    return set(exits)-{None}, (n-1,len(yy),len(done),low,high)

if __name__ == '__main__':
    needed = {(h,q) for h in (4,8) for q in range(16) if (q&~3)!=h}
    covers = Counter()
    totals = [0]*5
    print("h q n remnants low high exit_offsets")
    for line in Path(__file__).with_name("trees.txt").read_text().splitlines():
        h,q,*rest = map(int,line.split())
        needed.remove((h,q))
        exits, stats = arm(h,q,*rest)
        covers.update((h,t) for t in exits)
        totals = [x+y for x,y in zip(totals,stats)]
    assert not needed
    for h in (4,8):
        paired = {4: (3, 9, 11, 11, 14, 15), 8: (3, 12, 12, 14, 15, 15)}[h]
        assert len(paired)==6 and 3 in paired
        for t in range(4,16):
            if (t&~3)!=h:
                assert covers[h,t]+paired.count(t)>=2
    print("internal edges, marks, remnants, low moves, high moves",totals)
    print("All rows passed. Every high offset survives any single forbidden private copy or shared index.")
