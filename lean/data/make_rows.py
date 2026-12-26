"""Regenerate PAK/Data.lean from the v2.1.1 parent lists. Run from project root.
Generated coloring bits are hints. The row certificates recheck them in Lean.
"""
from pathlib import Path
import sys

def vector(xs):
    return '[' + ', '.join(str(x) for x in xs) + ']'

def generate():
    yield """import PAK.Exits

/- Generated from data/trees.txt by data/make_rows.py. An entry of parent at
position k gives the parent of vertex k+1. The root is vertex 0. -/
namespace PAK.Data

structure Row where
  parent : List ℕ
  x : ℕ
  ys : List (Option ℕ)
  colors : List Bool

def Row.n (r : Row) := r.parent.length + 1
def Row.color (r : Row) (v : ℕ) := r.colors[v]?.getD false
def Row.mark (r : Row) (v : ℕ) : Prop := v = r.x ∨ some v ∈ r.ys
def Row.link (r : Row) (u v : ℕ) : Prop :=
  0 < v ∧ r.parent[v-1]? = some u

def row : ℕ → ℕ → Row"""
    keys=set()
    for line in Path("data/trees.txt").read_text().splitlines():
        h,q,n,x,*p = map(int,line.split())
        ys=[]
        if q<4:
            ys,p=p[:4],p[4:]
        assert (h,q) not in keys and len(p)+1==n
        keys.add((h,q))
        col=[False]
        for u in p:
            col.append(not col[u])
        y=vector('none' if k<0 else 'some '+str(k) for k in ys)
        c=vector(str(b).lower() for b in col)
        yield f'  | {h}, {q} => ⟨{vector(p)}, {x}, {y},\n      {c}⟩'
    assert keys == {(h,q) for h in (4,8) for q in range(16) if q//4!=h//4}
    yield '  | _, _ => ⟨[], 0, [], [false]⟩\n\nend PAK.Data'
out=Path('PAK/Data.lean')
text='\n'.join(generate())+'\n'
if '--check' in sys.argv:
    if out.read_text()!=text:
        raise SystemExit('Data.lean and the 24 input rows differ')
    print('24 input rows match Data.lean')
else:
    out.write_text(text)
