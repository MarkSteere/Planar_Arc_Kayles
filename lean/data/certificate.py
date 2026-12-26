"""Construct candidate values and a lookup index. No generated value is trusted."""
from pathlib import Path
import random,sys

def packing(xs, w):
    assert all(0 <= x < (1<<w) for x in xs)
    return sum(x << (w*i) for i,x in enumerate(xs))

def index(keys):
    rnd=random.Random(211)
    for it in range(10000):
        n=int(len(keys)*1.10)+1+it//30
        a=rnd.randrange(2**32)|1
        b=rnd.randrange(2**32)|1
        bins=[[] for _ in range(len(keys)//2+1)]
        for m in keys:
            bins[((a*m)>>31)%len(bins)].append((m,((b*m)>>33)%n))
        table=[None]*n
        offsets=[0]*len(bins)
        for i,k in sorted(enumerate(bins),key=lambda t:-len(t[1])):
            if len(set(e[1] for e in k))!=len(k): break
            for delta in range(n):
                if all(table[(j+delta)%n] is None for _,j in k):
                    for m,j in k:table[(j+delta)%n]=m
                    offsets[i]=delta
                    break
            else:break
        else:
            return a,b,n,offsets,table
    raise ValueError('hash')

def build(line):
    h,q,n,x,*ps=map(int,line.split())
    ys=[]
    if q<4: ys,ps=ps[:4],ps[4:]
    edges=[]; adj=[0]*n; full=(1<<n)-1
    for i,p in enumerate(ps,1):
        adj[i]|=1<<p;adj[p]|=1<<i
        edges.append((1<<i)|(1<<p))
    def flood(s,b):
        t=0
        while b:
            u=b&-b;t|=u
            b=(b|adj[u.bit_length()-1])&s&~t
        return t
    def parts(s):
        if s&(1<<x):
            t=flood(s,1<<x);s^=t;yield t
        while s:
            t=flood(s,s&-s);s^=t;yield t
    def plan(cut):return list(parts(full^cut))
    val={}
    def sg(s):
        j=0
        for t in parts(s): j^=connected(t)
        return j
    def connected(s):
        if s not in val:
            opts={sg(s^e) for e in edges if s&e==e}
            val[s]=next(i for i in range(16) if i not in opts)
        return val[s]
    def atx(s):
        if s&(1<<x): todo.add(flood(s,1<<x))
    val[0]=0;sg(full);sg(full^(1<<x))
    todo=set();seen=set()
    for e in edges:atx(full^e)
    for y in ys:
        if y>=0:
            atx(full^(1<<y));sg(full^(1<<x)^(1<<y));sg(full^(1<<y))
    while todo:
        s=todo.pop()
        if s in seen:continue
        seen.add(s)
        sg(s^(1<<x))
        for e in edges:
            if s&e==e and sg(s)^sg(s^e)<4:atx(s^e)
    a,b,N,ds,table=index(sorted(val))
    rows=[0 if m==None else (m<<5)|(16 if m in seen else 0)|val[m] for m in table]
    par=[0]*n;d=[0]*n; bfs=[x]
    for i in bfs:
        for j in range(n):
            if adj[i]>>j&1 and j not in bfs:par[j]=i;d[j]=d[i]+1;bfs.append(j)
    def pl(e): return f'⟨{e}, {plan(e)}⟩'
    def ml(y):return 'none' if y<0 else f'some ({pl(1<<y)}, {pl((1<<y)|(1<<x))})'
    params=f'⟨{a}, {b}, {N}, {len(ds)}, {hex(packing(ds,16))}, {hex(packing(rows,48))}⟩'
    cuts='['+', '.join(map(pl,edges))+']'
    marks='['+', '.join(map(ml,ys))+']'
    print(h,q,len(val),len(seen),sum(s.bit_count()-1 for s in seen),N,flush=True)
    return (h,q,n,x,N,params,cuts,pl(1<<x),marks,packing(par,6),packing(d,6))
if __name__=='__main__':
    for line in Path('data/trees.txt').read_text().splitlines():
        build(line)
