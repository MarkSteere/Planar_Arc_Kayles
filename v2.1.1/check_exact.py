"""Check page 10 with all starts through order five and start zero at order six."""
from pathlib import Path
from collections import Counter
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from build import prepare, exact_degree, require
from check_selective import sg, check_promises, external_cycles, source_graphs


def audit(n, arcs, s, counts):
    g = sg(n, arcs, s)
    N, edges = prepare(n, arcs, s)
    after, final = exact_degree(N, edges, s)
    counts["inputs"] += 1
    counts["subdivided"] += N > n
    counts["extended"] += after > N
    counts[g] += 1
    inc, out = check_promises(after, final, s)
    require(after <= max(3*n//2, n+2), "sharper site bound")
    require(max(inc) == 2 and inc[s] == 0, "degree")
    require(not external_cycles(after,final), "new external cycle")
    require(sg(after,final,s) == g, "initial value")
    if after != N:
        require(N == n and after == n+2, "size")
        v = final[-3][0]
        require(final[-3:] == [(v,n),(n,n+1),(n+1,n)], "new arcs")
        require(out[v] == 1 and out[n] == out[n+1] == 1, "forced path")
        require(inc[n] == 2, "new head")
        # Omitting the back arc keeps the value but loses the degree witness.
        empty, _ = check_promises(after, final[:-1], s)
        require(max(empty) == 1 and sg(after,final[:-1],s)==g, "back arc control")
    else:
        require(tuple(edges)==tuple(final), "unnecessary change")


def main():
    total = Counter()
    print("order inputs subdivided extended g0 g1 g2")
    for n in range(1,7):
        rows=Counter()
        for arcs in source_graphs(n):
            for s in range(n if n<=5 else 1):
                a=tuple(((u+s)%n,(v+s)%n) for u,v in arcs)
                audit(n,a,s,rows)
        total.update(rows)
        print(n,*(rows[i] for i in ['inputs','subdivided','extended',0,1,2]))
    require(total['inputs']==55890 and total['extended']>0,"source count")
    print("all",*(total[i] for i in ['inputs','subdivided','extended',0,1,2]))
    print("Every final source has an indegree-two vertex and the original Grundy value.")


if __name__=="__main__":
    main()
