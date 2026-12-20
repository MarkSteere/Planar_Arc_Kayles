#!/usr/bin/env python3
"""Selective odd subdivision in previsited-start directed vertex Geography.

Standalone Python 3.9+ test. The external graph has edges B_u A_v for arcs
u -> v. Each vertex of that graph has degree at most two. Any arc on an
external cycle has a head v of indegree two, hence outdegree at most one.
Select one arc from each cycle and replace it by u -> a -> b -> v with
fresh vertices for each replacement.

The value-preservation argument for one such arc has a useful subtlety.
If v was visited before u, attempting the chain to v now loses in two
moves. This extra losing option could change a positive subgame value
at u. However, when v is first visited, v has at most one exit, so its
own value is determined by the winner, which is preserved. If u comes
first, the two forced extra moves act on the value at v, which is zero
or one, and leave it unchanged. The game tree strictly above the first
visit to u or v is unchanged. The same argument applies successively.

The tests compare initial values only. They also check each eligible
single-arc replacement, even outside cycles. Internal site gadgets and
cycles through their trees are outside the scope of this file.
"""
from collections import Counter
from itertools import combinations, product


def require(ok, msg):
    if not ok:
        raise AssertionError(msg)


def source_graphs(n):
    """All labelled connected bipartite sources, start 0, through order 6.

    The class of vertex 0 determines the two color classes uniquely.
    Every pair across the partition gets either no arc, one orientation
    or the two opposite arcs. Parallel copies in one direction are excluded.
    The only nonplanar bipartite simple graph on at most six vertices is
    K_3,3. Indeed K_3,3 minus one edge is planar, as is every K_2,r.
    """
    incoming, outgoing = [0]*n, [0]*n

    def visit(k, arcs, support):
        if k == len(pairs):
            if support < n-1 or support == 9:
                return
            seen = {0}
            while True:
                new = seen | {v for u,v in arcs if u in seen} | {u for u,v in arcs if v in seen}
                if new == seen:
                    break
                seen = new
            if len(seen) == n:
                yield tuple(sorted(arcs))
            return
        if support + len(pairs)-k < n-1:
            return
        a, b = pairs[k]
        yield from visit(k+1, arcs, support)
        free = min(3-incoming[v]-outgoing[v] for v in (a,b))
        if free <= 0:
            return
        for u,v in ((a,b),(b,a)):
            if v == 0 or outgoing[u] >= 2 or incoming[v] >= 2:
                continue
            outgoing[u] += 1
            incoming[v] += 1
            yield from visit(k+1, arcs+((u,v),), support+1)
            outgoing[u] -= 1
            incoming[v] -= 1
        if free >= 2 and a != 0 and b != 0:
            for u in (a,b):
                outgoing[u] += 1
                incoming[u] += 1
            yield from visit(k+1, arcs+((a,b),(b,a)), support+1)
            for u in (a,b):
                outgoing[u] -= 1
                incoming[u] -= 1

    for colors in product((0,1), repeat=n-1):
        palette = (0,)+colors
        pairs = [(a,b) for a,b in combinations(range(n),2) if palette[a] != palette[b]]
        yield from visit(0, (), 0)


def sg(n, arcs, start):
    out = [[] for _ in range(n)]
    for u,v in arcs:
        out[u].append(v)

    def visit(u, marked):
        opt = {visit(v, marked | (1<<v)) for v in out[u] if not marked & (1<<v)}
        ans = 0
        while ans in opt:
            ans += 1
        return ans

    return visit(start, 1<<start)


def external_cycles(n, arcs):
    # Identify B_u with u and A_v with n+v. Including isolated A_s is harmless.
    adj = [[] for _ in range(2*n)]
    for u,v in arcs:
        adj[u].append(n+v)
        adj[n+v].append(u)
    require(max(map(len, adj)) <= 2, "external degree")
    seen, cycles = set(), []
    for root in range(n):
        if root in seen or not adj[root]:
            continue
        component = [root]
        seen.add(root)
        for u in component:
            for v in adj[u]:
                if v not in seen:
                    seen.add(v)
                    component.append(v)
        if all(len(adj[v]) == 2 for v in component):
            cycle = sorted((u,w-n) for u in component if u < n for w in adj[u])
            require(len(cycle) == len(component) >= 4, "bad cycle")
            cycles.append(cycle)
    return cycles


def replace(n, arcs, selected):
    new = []
    for u,v in arcs:
        if (u,v) in selected:
            new.extend(((u,n),(n,n+1),(n+1,v)))
            n += 2
        else:
            new.append((u,v))
    return n, tuple(new)


def check_promises(n, arcs, start):
    """Degree, connectivity and bipartition. Subdivisions preserve planarity."""
    require(len(set(arcs)) == len(arcs), "repeated arc")
    ins, outs = [0]*n, [0]*n
    adj = [[] for _ in range(n)]
    for u,v in arcs:
        ins[v] += 1
        outs[u] += 1
        adj[u].append(v)
        adj[v].append(u)
    require(not ins[start] and max(ins) <= 2 and max(outs) <= 2, "start or semidegree")
    require(max(map(len,adj)) <= 3, "degree")
    colors = {start: 0}
    order = [start]
    for v in order:
        for w in adj[v]:
            if w not in colors:
                colors[w] = colors[v] ^ 1
                order.append(w)
            require(colors[v] != colors[w], "odd cycle")
    require(len(order) == n, "disconnected")
    return ins, outs


def check(n, arcs, start, tally):
    ins, outs = check_promises(n, arcs, start)
    g = sg(n, arcs, start)
    cycles = external_cycles(n, arcs)
    tally["inputs"] += 1
    tally["cyclic"] += bool(cycles)
    tally["c4"] += sum(len(c) == 4 for c in cycles)
    tally["c6"] += sum(len(c) == 6 for c in cycles)
    for cycle in cycles:
        require(all(ins[v] == 2 and outs[v] <= 1 for u,v in cycle), "head bound")
    # Acyclic inputs have one choice, the empty family.
    for choices in product(*cycles):
        size, new = replace(n, arcs, choices)
        require(size == n+2*len(cycles) and len(new) == len(arcs)+2*len(cycles),
                "subdivision count")
        if choices:
            check_promises(size, new, start)
        require(not external_cycles(size, new), "external cycle remains")
        require(sg(size, new, start) == g, (n,arcs,start,choices))
        tally["all"] += 1
        tally["changed"] += bool(choices)
    for arc in arcs:
        if outs[arc[1]] <= 1:
            size, new = replace(n, arcs, (arc,))
            require(sg(size, new, start) == g, (n,arcs,start,arc))
            tally["single"] += 1
    return g, [len(c) for c in cycles]


def main():
    print("All starts through order 5, start 0 at order 6")
    print("n  inputs  cyclic  C4  C6  selection_tests  changed_graph_tests  single_arc_tests")
    total = Counter()
    for n in range(1,7):
        counts = Counter()
        for arcs in source_graphs(n):
            # Translating labels by s is a bijection to instances with start s.
            for s in range(n if n <= 5 else 1):
                labelled = tuple(((u+s)%n, (v+s)%n) for u,v in arcs)
                check(n, labelled, s, counts)
        if n <= 5:
            require(counts["inputs"] == [0,1,2,21,396,8910][n], "input count")
        total.update(counts)
        print(n, *(counts[k] for k in ("inputs","cyclic","c4","c6","all","changed","single")),
              flush=True)
    print("Totals", *(total[k] for k in ("inputs","cyclic","c4","c6","all","changed","single")))
    print("Additional examples with start 0")
    square = ((0,2),(0,3),(1,2),(1,3))
    branch = ((0,1),(0,2),(1,3),(1,4),(2,3),(2,4))
    hexagon = ((0,3),(0,4),(1,4),(1,5),(2,5),(2,3),(4,1),(3,2))
    octagon = tuple((i,4+j) for i in range(4) for j in (i,(i+1)%4))
    octagon += ((5,1),(6,2),(7,3))
    # Join a square to an external 6-cycle by a single directed bridge.
    both = square+((2,4),)+tuple((u+4,v+4) for u,v in hexagon)
    for name, n, arcs, expected in [
            ("K2,2 split start",4,square,[4]),
            ("K2,2 with a preceding branch",5,branch,[4]),
            ("K2,2 with a return arc",4,square+((2,1),),[4]),
            ("reachable external 6-cycle",6,hexagon,[6]),
            ("reachable external 8-cycle",8,octagon,[8]),
            ("external 4-cycle and 6-cycle",10,both,[4,6])]:
        counts = Counter()
        g, lengths = check(n, arcs, 0, counts)
        require(sorted(lengths) == expected, name)
        print(name, "cycles", lengths, "choices", counts["changed"], "Grundy", g)
    print("No Grundy mismatches. The selected subdivisions leave no external cycle.")
    # The head condition makes a difference. Vertex 1 has outdegree two.
    example = ((0,1),(0,2),(1,3),(1,4),(3,2))
    check_promises(5, example, 0)
    before = sg(5, example, 0)
    size, new = replace(5, example, ((0,1),))
    after = sg(size, new, 0)
    require((before,after) == (1,2), "negative control")
    print("Negative control outside the lemma: subdividing 0 -> 1 at a two-exit head")
    print("changes the initial value from 1 to 2 on", example)


if __name__ == "__main__":
    main()
