"""Generate proposed depth-first ranks. Lean checks the actual geometry."""
from pathlib import Path
import sys
out=Path('PAK/SiteRanks.lean')
lines=['import PAK.Copies','','/- Proposed ranks. No traversal fact is assumed. -/',
       'namespace PAK.Geometry.Site','def ranks : ℕ → ℕ → List ℕ']
for line in Path('data/trees.txt').read_text().splitlines():
    h,q,n,x,*p=map(int,line.split())
    if q<4:p=p[4:]
    adj=[[] for _ in range(n)]
    for v,u in enumerate(p,1):
        adj[u].append(v)
        adj[v].append(u)
    order=[]
    def visit(i,j):
        order.append(i)
        for y in sorted(adj[i]):
            if y!=j:visit(y,i)
    visit(x,None)
    assert len(order)==len(set(order))==n
    lines.append(f"  | {h}, {q} => {[order.index(i) for i in range(n)]}")
lines.extend(['  | _, _ => []','end PAK.Geometry.Site',''])
s='\n'.join(lines)
if '--check' in sys.argv:
    if out.read_text()!=s:raise ValueError('SiteRanks.lean differs')
    print('24 site coordinate rows match SiteRanks.lean')
else:out.write_text(s)
